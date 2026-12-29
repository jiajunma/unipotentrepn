"""Derived performance measures, independent of the private scheduler's live state."""

import collections
import math
from .clients import KMODEL
from .queue import require

# Per 1M tokens. See the dated price sources in GEYSERKEY.md.
PRICES = {KMODEL: {"input": 2, "cached": 0.04, "write": 2, "output": 8}}
ASTRA = "gpt-6.3-astra"


def estimate(row, prices):
    rate = prices.get(row.get("model"))
    n, m = row.get("input_tokens"), row.get("output_tokens")
    if rate is None or n is None or m is None:
        return None
    require(set(rate) == {"input", "cached", "write", "output"} and all(
        type(v) in (int, float) and math.isfinite(v) and v >= 0 for v in rate.values()),
        "Invalid token rates")
    cached, writes = row.get("cached_tokens"), row.get("write_tokens")
    if cached is None and rate["cached"] != rate["input"]:
        return None
    if writes is None and rate["write"] != rate["input"]:
        return None
    cached, writes = cached or 0, writes or 0
    if min(cached, writes, n - cached - writes, m) < 0:
        return None
    return round(((n - cached - writes) * rate["input"] + cached * rate["cached"]
                  + writes * rate["write"] + m * rate["output"]) / 1e6, 9)


def reference(row):
    """List-price baselines. These never substitute for reported subscription charges."""
    n = row.get("input_tokens")
    if n is None or row.get("output_tokens") is None:
        return {}
    model = row.get("model")
    if model == ASTRA:
        short = n <= 272000
        rate = dict(input=8 if short else 16, cached=0.40 if short else 0.80,
                    write=10 if short else 20, output=40 if short else 60)
        currency = "USD"
    elif model == KMODEL:
        rate, currency = PRICES[model], "CNY"
    else:
        return {}
    # All regular input provides a reproducible baseline for older receipts
    # lacking cache counters. Also show a separate estimate with reported
    # reads and all remaining input at regular rates, ignoring write premiums.
    regular = dict(rate, cached=rate["input"], write=rate["input"])
    reads = dict(rate, write=rate["input"])
    return dict(currency=currency, uncached_reference=estimate(row, {model: regular}),
                read_adjusted_reference=estimate(row, {model: reads}),
                list_estimate=estimate(row, {model: rate}))


def interval_peak(rows, begin, duration):
    """Half-open intervals. Report coverage so partial observations stay explicit."""
    events = []
    for row in rows:
        start, seconds = row.get(begin), row.get(duration)
        if start is not None and seconds is not None and seconds > 0:
            events.extend(((start, 1), (start + seconds, -1)))
    peak = live = 0
    for _, change in sorted(events):
        live += change
        peak = max(peak, live)
    return dict(peak=peak if events else None, measured=len(events) // 2, attempts=len(rows))


def compare(rows):
    """Match handoffs to the predecessor on the same proposition."""
    index = {(r["key"], r["run"]): r for r in rows}
    require(len(index) == len(rows) == len({(r["key"], r["attempt"]) for r in rows}),
            "Repeated attempt for a proposition")
    pairs = []
    for row in rows:
        if row["attempt"] == 1:
            require(not row.get("previous") and not row.get("handoff")
                    and row["first_client"] == row["client"], "Invalid initial assignment")
            continue
        prior = index.get((row["key"], row["previous"]))
        require(prior and row["id"] == prior["id"] and prior["first_client"] == row["first_client"]
                and prior["status"] != "verified" and row["attempt"] == prior["attempt"] + 1
                and prior["ended"] <= row["started"], "Invalid repair chain")
        row["same_prompt"] = prior["prompt_sha256"] == row["prompt_sha256"]
        if not row.get("handoff"):
            require(row["client"] == prior["client"], "Unrecorded route change")
            continue
        require(prior["client"] in ("kimi", "codex-kimi") and row["client"] == "codex",
                "Invalid handoff chain")
        pairs.append(dict(id=row["id"], prior=prior["client"], reason=prior["status"],
                          same_prompt=row["same_prompt"], result=row["status"],
                          prior_s=prior.get("generation_s"), codex_s=row.get("generation_s")))
    return pairs


def concurrency(rows):
    return {label: interval_peak(rows, start, duration) for label, start, duration in (
        ("dispatch", "started", "wall_s"), ("clients", "generation_started", "generation_s"),
        ("lean", "check_started", "check_s"))}


def totals_by_currency(rows):
    costs = collections.defaultdict(dict)
    for currency in ("CNY", "USD"):
        matching = [r for r in rows if r.get("currency") == currency]
        if matching:
            costs[currency]["attempts"] = len(matching)
            for key in ("uncached_reference", "read_adjusted_reference", "list_estimate"):
                values = [r[key] for r in matching if r.get(key) is not None]
                costs[currency][key] = dict(known_sum=round(sum(values), 8) if values else None,
                                            measured=len(values))
    return dict(costs)
