"""Compact, cumulative translation measurements. Unknown usage is never a zero cost."""

import collections
import csv
import shutil
import statistics

from .measure import (PRICES, compare, concurrency, estimate, interval_peak, pass_curves,
                      reference, totals_by_currency)
from .references import effective
from .queue import METRICS, RUN, digest, locked, read, require, save

COLUMNS = (
    "run", "mode", "issue", "item", "revision", "id", "family", "key", "client", "model", "version",
    "block", "distribution", "attempt", "first_client", "previous", "handoff", "same_prompt",
    "raw_status", "status",
    "reference_request", "error", "wall_s", "generation_s", "non_generation_s", "check_s", "replay_s",
    "worker_s", "input_tokens", "cached_tokens", "write_tokens", "output_tokens", "estimated_cny",
    "currency", "uncached_reference", "read_adjusted_reference", "list_estimate", "prompt_sha256",
    "generation_job", "model_job", "lean_job", "generation_started", "started", "ended",
    "check_started", "reference_replay_s", "target_matches", "type_sha256", "requested_qos",
    "provider", "transport", "complete", "external_turn_completed", "model_job_verified",
    "model_job_exit", "tool_calls", "first_token_ms", "site_submitted", "model_job_s",
    "translation_policy", "requested_effort", "timeout_s", "reasoning_tokens", "retry_policy",
)


def summarize(rows):
    def totals(field):
        values = [r[field] for r in rows if r.get(field) is not None]
        return {"known_sum": round(sum(values), 8) if values else None, "measured": len(values)}

    def median(field):
        values = [r[field] for r in rows if r.get(field) is not None]
        return round(statistics.median(values), 3) if values else None

    outcomes = collections.Counter(r["status"] for r in rows)
    initial = [r for r in rows if r["attempt"] == 1]
    passed = {r["key"] for r in rows if r["status"] == "verified"}
    transferred = {r["key"] for r in rows if r.get("handoff")}
    first = sum(r["status"] == "verified" for r in initial)
    cost = totals("estimated_cny")
    effort = totals("worker_s")
    return dict(tasks=len(initial), attempts=len(rows), repairs=len(rows) - len(initial) - len(transferred),
                handoffs=len(transferred), handoffs_solved=len(transferred & passed),
                verified=len(passed), first_pass=first,
                first_pass_rate=round(first / len(initial), 4) if initial else None,
                outcomes=dict(outcomes), references_corrected=sum(bool(r.get("reference_request")) for r in rows),
                service_replies=sum(r.get("complete") is True for r in rows),
                median_generation_s=median("generation_s"),
                median_call_s=median("wall_s"), median_non_generation_s=median("non_generation_s"),
                generation_s=totals("generation_s"), check_s=totals("check_s"), replay_s=totals("replay_s"),
                median_check_s=median("check_s"), median_worker_s=median("worker_s"),
                input_tokens=totals("input_tokens"), output_tokens=totals("output_tokens"),
                cached_tokens=totals("cached_tokens"), write_tokens=totals("write_tokens"),
                price_references=totals_by_currency(rows), estimated_cny=cost,
                cny_per_verified=(round(cost["known_sum"] / len(passed), 8)
                                  if passed and cost["measured"] == len(rows) else None),
                worker_s_per_verified=(round(effort["known_sum"] / len(passed), 3)
                                       if passed and effort["measured"] == len(rows) else None))


def batch_summary(records, partial):
    """Measure whole batches once. A task-level block filter can split a batch."""
    timed = [r for r in records if "generation" in r and "verification" in r]
    reused = [r for r in timed if "overlap_s" in r["verification"]]

    def median(items):
        return round(statistics.median(items), 3) if items else None

    def peak(phase):
        spans = [r[phase] for r in timed]
        return interval_peak([dict(start=x["started"], duration=x["ended"] - x["started"])
                              for x in spans], "start", "duration")["peak"]

    return dict(whole=len(records), partial_skipped=partial, timed=len(timed),
                single_task=sum(len(r["rows"]) == 1 for r in records),
                peak_generation_jobs=peak("generation"), peak_verification_jobs=peak("verification"),
                median_latency_s=median([r["verification"]["ended"] - r["generation"]["submitted"]
                                         for r in timed]),
                median_preparation_s=median([r["timing"]["stage"] + r["timing"]["dependencies"]
                                             for r in timed]),
                median_checks_s=median([r["timing"]["parallel_checks"] for r in timed]),
                overlap_requested=sum("prepare" in r for r in records), preparation_reused=len(reused),
                median_overlap_s=median([r["verification"]["overlap_s"] for r in reused]),
                median_wait_for_review_s=median([r["timing"]["wait_for_review"] for r in reused]))


def finish(run, gen, allocation, checked, clean):
    request = read(run / "request.json")
    record = dict(run=run.name, mode=request["mode"], issue=request["issue"],
                  revision=request["revision"], generation_job=allocation, admission=gen["admission"])
    if "submitted" in gen:
        record["generation"] = {k: gen[k] for k in ("submitted", "started", "ended", "route")}
    if "prepare" in gen:
        record["prepare"] = gen["prepare"]
    if any("source" in r for r in gen["rows"]):
        audited, job = checked(run, "verify")
        order = read(run / "verify.order")
        require(order["generation"] == digest(gen), "Different generation")
        record.update(lean_job=job, timing=audited["timing"], pin=audited["pin"],
                      source=audited["source"], parallel=audited["parallel"])
        if "submitted" in gen and "submitted" in audited:
            record["verification"] = {k: audited[k] for k in ("submitted", "started", "ended", "build_cache")}
            if "prepare" in order:
                require(gen["prepare"]["job"] == job["job"] and audited["reviewed_at"] == order["reviewed_at"],
                        "Wrong preparation or approval")
                # Intersect observed intervals. Queue delays and idle time are not build work.
                start, ready = audited["started"], audited["ready"]
                record["verification"].update(
                    reviewed_at=order["reviewed_at"], ready=ready,
                    overlap_s=max(0, min(ready, gen["ended"]) - max(start, gen["started"])))
        if "project_build" in order:
            require(audited["project_build"] in (None, order["project_build"]), "Wrong build seed")
            record["project_build"] = audited["project_build"]
        if "verify_revision" in order:
            require(audited["revision"] == order["verify_revision"], "Wrong verification revision")
            record["verification_revision"] = audited["revision"]
            record["failed_verifications"] = order["failures"]
        rows = audited["rows"]
    else:
        rows = gen["rows"]
    require({r["id"]: r["key"] for r in rows} == {r["id"]: r["key"] for r in gen["rows"]}
            and len(rows) == len(gen["rows"]), "Missing results")
    metrics = []
    for row in rows:
        record_row = dict(row, mode=request["mode"], issue=request["issue"],
                          revision=request["revision"])
        record_row["worker_s"] = sum(row.get(k, 0) for k in ("wall_s", "check_s", "replay_s"))
        record_row["estimated_cny"] = estimate(row, PRICES)
        metrics.append(record_row)
    record.update(rows=metrics, accepted_proofs=0)
    with locked(run):
        archive = METRICS / (run.name + ".json")
        if archive.exists():
            prior = read(archive)
            for field in ("generation", "verification"):
                if field not in prior:
                    record.pop(field, None)
            require(digest(prior) == digest(record), "Metrics already archived differently")
        else:
            save(archive, record)
        save(run / "record.json", record)
        if clean:
            # The result retains IDs, fingerprints and scoped evidence. No
            # shared queues, installed tools, user inputs or other runs are touched.
            for folder in ("generate-driver", "prepare-driver", "verify-driver",
                           "attempts", "candidates", "diagnostics"):
                target = run / folder
                if target.is_dir() and not target.is_symlink():
                    shutil.rmtree(target)
            for failure in record.get("failed_verifications", []):
                parent = run / "failed-verifications" / failure["allocation"]["job"]
                for folder in ("verify-driver", "diagnostics"):
                    target = parent / folder
                    if target.is_dir() and not target.is_symlink():
                        shutil.rmtree(target)
            for row in gen["rows"]:
                if row["client"] == "codex":
                    (run / (row["id"] + ".codex.json")).unlink(missing_ok=True)
                    empty = run / ("empty-" + row["id"])
                    if empty.is_dir() and not empty.is_symlink() and not any(empty.iterdir()):
                        empty.rmdir()
            for name in ("batch.json", "issues.json", "schedule.json", "admission.json"):
                (run / name).unlink(missing_ok=True)
    return record


def archived_runs(path):
    require(path.is_file() and not path.is_symlink(), "Expected a regular run list")
    ids = [s.strip() for s in path.read_text(encoding="utf8").splitlines() if s.strip()]
    require(ids and len(set(ids)) == len(ids)
            and all(RUN.fullmatch(run) for run in ids), "Expected distinct archived run IDs")
    paths = [METRICS / (run + ".json") for run in ids]
    require(all(p.is_file() and not p.is_symlink() for p in paths), "Missing archived run")
    return paths


def history(state, args):
    selection = getattr(args, "run_list", None)
    runs = [] if selection else sorted(
        p for p in state.glob("*") if RUN.fullmatch(p.name) and not p.is_symlink())
    if args.action == "list":
        return [dict(run=p.name, mode=read(p / "request.json")["mode"],
                     issue=read(p / "request.json")["issue"], recorded=(p / "record.json").exists(),
                     created=(p / "request.json").stat().st_mtime)
                for p in runs if (p / "request.json").exists()]
    prices = dict(PRICES)
    low, high = getattr(args, "from_block", 1), getattr(args, "through_block", None)
    require(low >= 1 and (high is None or high >= low), "Invalid inclusive block interval")
    if args.prices:
        prices.update(read(args.prices))
    rows, unfinished, batches = [], [], []
    partial = 0
    paths = archived_runs(selection) if selection else sorted(METRICS.glob("*.json"))
    for path in paths:
        if RUN.fullmatch(path.stem):
            record = read(path)
            if selection:
                require(record["mode"] == args.mode, "Selected run has a different mode")
                require(record["rows"] and all(r["run"] == path.stem for r in record["rows"]),
                        "Selected run has inconsistent rows")
            local = state / path.stem / "record.json"
            require(record["run"] == path.stem and
                    (not local.is_file() or digest(read(local)) == digest(record)),
                    "Metrics disagree with the local receipt")
            if record["mode"] == args.mode:
                before = len(rows)
                for row in record["rows"]:
                    if row["block"] < low or (high is not None and row["block"] > high):
                        continue
                    measured = effective(record, row)
                    measured.setdefault("distribution", "2:1:1")
                    if row.get("generation_s") is not None:
                        measured["non_generation_s"] = row["wall_s"] - row["generation_s"]
                    rows.append(dict(measured, estimated_cny=estimate(row, prices),
                                     generation_job=record["generation_job"]["job"],
                                     lean_job=record.get("lean_job", {}).get("job"), **reference(row)))
                if len(rows) > before:
                    if len(rows) - before == len(record["rows"]):
                        batches.append(record)
                    else:
                        partial += 1
    for p in runs:
        if not (p / "request.json").exists() or read(p / "request.json")["mode"] != args.mode:
            continue
        if not (METRICS / (p.name + ".json")).exists():
            unfinished.append(p.name)
    rows.sort(key=lambda r: (r["started"], r["run"], r["id"]))
    pairs = compare(rows)
    if args.csv:
        with args.csv.open("x", encoding="utf8", newline="") as f:
            writer = csv.DictWriter(f, fieldnames=COLUMNS, extrasaction="ignore")
            writer.writeheader()
            writer.writerows(rows)
    groups = collections.defaultdict(list)
    for row in rows:
        groups[f"{row['client']}/{row.get('model', 'unknown')}"].append(row)
    initial = [r for r in rows if r["attempt"] == 1]
    return dict(mode=args.mode, unfinished=unfinished, total=summarize(rows), directory=str(METRICS),
                from_block=low, through_block=high, selected_runs=len(paths) if selection else None,
                by_translation=pass_curves(rows), by_call=pass_curves(rows, count_calls=True),
                parallelism=concurrency(rows), batches=batch_summary(batches, partial), handoffs=pairs,
                first_attempts={client: summarize([r for r in initial if r["client"] == client])
                                for client in sorted({r["client"] for r in initial})},
                by_assignment={client: summarize([r for r in rows if r["first_client"] == client])
                               for client in sorted({r["first_client"] for r in initial})},
                clients={k: summarize(v) for k, v in sorted(groups.items())},
                by_family={k: {family: summarize([r for r in v if r["family"] == family])
                               for family in sorted({r["family"] for r in v})}
                           for k, v in sorted(groups.items())})
