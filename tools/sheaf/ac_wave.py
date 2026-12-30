"""Run one finite SHEAF dispatch pass for a private XMU library workspace.

Loaded by the XMU branch of SHEAF's dispatch.py. All model and Slurm
operations are performed by SHEAF. Only the coordinator can release an
inspected payload. No daemon, timers, local workers or automatic acceptance.
"""
from __future__ import annotations

import argparse
from collections import Counter
from contextlib import redirect_stdout
import io
import json
import re
from pathlib import Path
import subprocess


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def states(rows, group):
    """Use the last event of each attempt, preserving the ledger order."""
    return {r["attempt"]: r for r in rows if r.get("group") == group}


def select(pairs, current, room):
    """Keep the coordinator's order, and leave overflow plans unchanged."""
    require(len(pairs) == len(set(pairs)), "duplicate release")
    limit = max(0, min(room["total"], room["kimi"]))
    selected, deferred, seen = [], [], set()
    keys = set()
    for pair in pairs:
        require(re.fullmatch(r"[a-f0-9]{24}:[a-f0-9]{64}", pair), "bad release digest")
        key = pair.split(":")[0]
        require(key in current, "unknown or foreign attempt")
        require(key not in keys, "repeated attempt")
        keys.add(key)
        row = current[key]
        require(row["provider"] == "kimi", "wrong provider")
        if row["event"] != "planned":
            continue
        require(row["node"] not in seen, "multiple plans for one node")
        seen.add(row["node"])
        (selected if len(selected) < limit else deferred).append(pair)
    return selected, deferred


def capture(fn, *args):
    buf = io.StringIO()
    with redirect_stdout(buf):
        fn(*args)
    return [json.loads(line) for line in buf.getvalue().splitlines() if line]


def declaration_only(head):
    """Screen an already isolated theorem signature before the Lean lexer runs.

    A local definition can have a primed name and put its value on the next
    indented line. Only remove assignments in those declarations or in named
    arguments. A second assignment introducing a theorem body must survive.
    """
    head = re.sub(r":[ \t]+(?=letI?\b)", ":\n", head)
    value = r"(?=[ \t]*(?:\S|\n[ \t]+\S))"
    binding = (r"(?m)^([ \t]*letI?(?:[ \t]+[\w₀-₉][\w₀-₉']*)?"
               r"(?:[ \t]*:[ \t]*[^=\n]+)?[ \t]*):=")
    scrub = re.sub(binding + value, r"\1 ", head)
    scrub = re.sub(r"(\([ \t]*[\w₀-₉][\w₀-₉']*[ \t]*):=" + value, r"\1 ", scrub)
    return ":=" not in scrub and not re.search(r"(?m)^\s*(?:where\b|\|)", scrub)


def collect_after(ready, current):
    """Request a single collection pass after this release's CPU jobs exit."""
    if not ready:
        return None
    jobs = set()
    for item in ready:
        key, _ = item.split(":")
        row = current[key]
        job = str(row.get("job"))
        require(row["event"] == "submitted" and re.fullmatch(r"[1-9][0-9]*", job),
                "missing submitted job for " + key)
        jobs.add(job)
    command = ["sbatch", "--parsable", "--dependency=afterany:" + ":".join(sorted(jobs)),
               "tools/sheaf.sbatch", "project-cpu-exempt", "ac-wave"]
    out = subprocess.run(command, cwd=Path(__file__).resolve().parent.parent,
                         check=True, capture_output=True, text=True, timeout=30)
    collector = out.stdout.strip().split(";", 1)[0]
    require(re.fullmatch(r"[1-9][0-9]*", collector), "unconfirmed collection job")
    return collector


def check_delimiters(header, lex):
    """Catch a mismatched binder before dispatching a proof of that signature."""
    brackets = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⦃": "⦄"}
    stack = []
    for kind, start, end in lex(header):
        code = header[start:end]
        if kind != "code" or code.startswith("«"):
            continue
        for ch in code:
            if ch in brackets:
                stack.append(brackets[ch])
            elif ch in brackets.values():
                require(stack and ch == stack.pop(), "mismatched signature delimiter")
    require(not stack, "unclosed signature delimiter")


def missing_import(original, expected, dependencies, digest):
    """Recognize exactly one added import of an existing direct dependency."""
    for node in dependencies:
        require(re.fullmatch(r"[A-Z][A-Za-z0-9]+", node), "invalid dependency")
        prefix = ("import CombUnipotent.LeviExtension." + node + "\n").encode()
        if prefix not in original and digest(prefix + original) == expected:
            return prefix.decode().strip()
    return None


def collect(lib, current):
    """Use SHEAF's accounting, per-rank receipt and frozen-interface checks."""
    results = []
    for key, row in current.items():
        if row["event"] not in ("submitting", "submitted"):
            continue
        _, req = lib.jobs.lookup(key)
        if req.get("library_fragment"):
            results.extend(capture(lib.collect, key))
    return results


def prepare(lib, nodes, rows):
    """Reuse an exact plan or ask SHEAF to route the next attempt."""
    require(len(nodes) == len(set(nodes)), "duplicate plan node")
    current = states(rows, lib.GROUP)
    by_node = {r["node"]: r for r in current.values() if r["event"] == "planned"}
    ordered, pending = {}, []
    frozen = None
    for node in nodes:
        spec = lib.req_for(node)
        if spec.get("role") == "proof":
            check_delimiters(spec["header"], lib.li.lex)
        prev = by_node.get(node)
        if prev:
            _, req = lib.jobs.lookup(prev["attempt"])
            fresh = lib.next_request(node, rows)
            if frozen is None:
                frozen = dict(driver=lib.jobs.driver(), pin=lib.jobs.lean.pin())
            if (all(req.get(k) == v for k, v in frozen.items())
                    and all(req.get(k) == v for k, v in fresh.items())):
                lib.validate(req, rows)
                ordered[node] = dict(node=node, request=prev["attempt"],
                                     prompt_sha=req["prompt_sha"], role=req["role"],
                                     kimi_attempt=req["kimi_attempt"], reused=True)
                continue
        pending.append(node)
    if pending:
        for rec in capture(lib.plan, pending):
            if "node" in rec:
                ordered[rec["node"]] = rec
    return [ordered[k] for k in nodes]


def run(lib, args):
    """Perform a bounded pass while holding SHEAF's regular dispatch lock."""
    lib.coordinator()
    with lib.lock("dispatch"):
        lib.pg.control("library-wave")
        history = lib.pg.history()
        results = collect(lib, states(history, lib.GROUP))
        for rec in results:
            lib.x.out(**{k: rec[k] for k in ("node", "state", "key", "candidate",
                                             "draft_sha", "design_sha") if k in rec})
        for key in args.rescreen:
            lib.collect(key, rescreen=True)
        for op, values in ((lib.reviewed_design, args.reviewed_design),
                           (lib.fail, args.failed), (lib.reject, args.reject),
                           (lib.landed, args.landed)):
            for value in values:
                op(*value.split(":"))
        history = lib.pg.history()
        capacity = lib.x.room(history)
        active = states(history, lib.GROUP)
        ready, deferred = select(args.release, active, capacity)
        if ready:
            require(args.site_proxy, "explicit site proxy approval required")
            lib.submit(["--site-proxy", *ready])
            if args.collect_after:
                submitted = states(lib.pg.history(), lib.GROUP)
                lib.x.out(collector=collect_after(ready, submitted))
        plans = prepare(lib, args.plan, lib.pg.history()) if args.plan else []
        for rec in plans:
            lib.x.out(**rec)
        history = lib.pg.history()
        current = states(history, lib.GROUP)
        latest = {(r["node"], r["role"]): r for r in current.values()}
        lib.x.out(wave=dict(collected=dict(Counter(x["state"] for x in results)),
                            released=len(ready), deferred=[v.split(":")[0] for v in deferred],
                            planned=len(plans), room=lib.x.room(history),
                            states=dict(Counter(r["event"] for r in latest.values()))))


def main(argv):
    import xmu_library
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--site-proxy", action="store_true")
    parser.add_argument("--collect-after", action="store_true")
    for flag in ("plan", "release", "rescreen", "reviewed-design", "failed", "reject", "landed"):
        parser.add_argument("--" + flag, nargs="+", default=[])
    run(xmu_library, parser.parse_args(argv))
