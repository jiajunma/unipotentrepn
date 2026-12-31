"""One-time projection of historical XMU snapshots into public SHEAF records.

Read tar members as data. Never extract or publish a raw job, prompt, receipt,
provider request, driver setting, search snippet or host path.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import tarfile

from records import (NODE, PAPERS, decode, encode, order, require, rows, sha,
                     unique, write_lines)

FAILED = {"needs_codex", "kimi_unsolved", "invalid_candidate", "compile_failed", "rejected"}
HELD = {"candidate", "design_draft", "statement_draft", "submitted", "submitting", "checking"}
COMPLETE = {"landed", "design_reviewed", "diagnosed"}
INACTIVE = {"service_failed", "released", "superseded", "planned"}
MATH = ("kind", "id", "source", "statement", "stmt_deps", "proof_deps", "proof")
PRIVATE = re.compile(
    r"/(?:public/home|Users|home|tmp)/|(?:https?|socks5?)://[^/\s]+@|"
    r"(?i:authorization:|bearer\s+|api[_-]?key|proxy\.env|BEGIN .*PRIVATE KEY)|"
    r"(?:gh[pousr]_|github_pat_|sk-)[A-Za-z0-9_-]{16,}")


def snapshot(path):
    """Accept regular files and reject ambiguous member identities."""
    result = {}
    with tarfile.open(path) as arc:
        for member in arc:
            key = member.name
            if not (key.startswith(("dag/nodes/", "coord/library/")) and key.endswith(".json")
                    or key == "coord/xmu-progress.jsonl"):
                continue
            require(key not in result and member.isfile(), f"Unsafe member {key}")
            data = arc.extractfile(member).read()
            if key.endswith(".jsonl"):
                result[key] = [decode(line) for line in data.splitlines() if line.strip()]
            else:
                result[key] = decode(data)
    return result


def public_searches(searches):
    if isinstance(searches, list):
        require(all(isinstance(q, str) for q in searches), "Unrecognised historical search")
        return {"queries": searches}
    data = {k: searches[k] for k in ("tool", "date", "revision")}
    data["result"] = [{k: hit[k] for k in ("query", "count") if k in hit}
                      for hit in searches["result"]]
    return data


def summarize(events):
    """Count a request once. A cancelled submission still needs reconciliation."""
    run = {}
    for e in events:
        key = e["attempt"]
        fields = (e["node"], e["role"], e["goal"], e["provider"])
        require(key not in run or run[key][:4] == fields, "Attempt changed identity")
        require(e["event"] in FAILED | HELD | COMPLETE | INACTIVE, "Unknown event")
        run[key] = (*fields, e["event"])
    grouped = defaultdict(Counter)
    for name, role, goal, provider, event in run.values():
        require(NODE.fullmatch(name) and re.fullmatch("[0-9a-f]{64}", goal), "Bad goal")
        require(role in {"informal", "review", "statement", "proof", "diagnosis", "definition"},
                "Unknown historical role")
        require(provider in {"kimi", "codex"}, "Unknown provider")
        grouped[name, role, goal, provider][event] += 1
    return [dict(id=k, role=r, goal=g, provider=p, outcomes=dict(v))
            for (k, r, g, p), v in sorted(grouped.items())]


def project(name, archive, published):
    events = archive["coord/xmu-progress.jsonl"]
    history = summarize(events)
    landed = {e["node"] for e in events if e["event"] == "landed"}
    output = {}
    for path, raw in sorted(archive.items()):
        if not path.startswith("dag/nodes/"):
            continue
        key = raw["id"]
        require(NODE.fullmatch(key) and Path(path).stem == key and key not in output,
                f"Ambiguous ID {key}")
        d = {k: raw[k] for k in MATH}
        d["proof_origin"] = raw.get("proof_origin", "Historical SHEAF working notes")
        d["mathlib_searches"] = public_searches(raw["mathlib_searches"])
        meta = dict(workspace=name, target=raw.get("target", False))
        if "design" in raw:
            meta["verbatim_design"] = raw["design"]["verbatim"]
            if raw["design"].get("edit"):
                meta["design_edit"] = raw["design"]["edit"]
        if raw.get("import_review"):
            meta["import_review"] = raw["import_review"]
        if raw.get("internal_milestone"):
            meta["internal_milestone"] = True
        if "lean" in raw:
            mod, decl = raw["module"], raw["declaration"]
            require((mod, decl) == (raw["lean"]["module"], raw["lean"]["declaration"]),
                    f"Contradictory owner for {key}")
            batches = published.get((mod, decl), [])
            meta["local_batch"] = raw["evidence"]["batch"]
            meta["module"] = mod
            meta["declaration"] = decl
            meta["batches"] = batches
            if batches:
                d["lean"] = {k: raw["lean"][k]
                             for k in ("module", "declaration", "statement", "imports")}
            else:
                meta["pending_publication"] = True
        else:
            # The axis workspace stored its module separately. Associate only
            # a landed reply, a matching module and an unambiguous short name.
            task = archive.get(f"coord/library/{key}.json")
            if task:
                mod = task["module"]
                meta["proposed_module"] = mod
                names = re.findall(r"^theorem\s+(\S+)", task.get("header", ""), re.M)
                short = task.get("name") or (names[0] if len(names) == 1 else None)
                matches = [(m, n) for m, n in published if m == mod and
                           n.split(".")[-1] == short]
                if key in landed and len(matches) == 1:
                    m, n = matches[0]
                    meta.update(module=m, declaration=n, batches=published[m, n])
                    d["lean"] = dict(module=m, declaration=n)
        d["historical"] = meta
        require(not PRIVATE.search(encode(d)), f"Review private material in {key}")
        output[key] = d
    return output, history, len(events)


def migrate(snapshots, output):
    published = defaultdict(list)
    for r in rows(PAPERS / "replays.tsv"):
        published[r["module"], r["declaration"]].append(r["batch"])
    nodes, attempts, stats = {}, [], {}
    for name, path in snapshots:
        records, history, events = project(name, snapshot(path), published)
        overlap = nodes.keys() & records.keys()
        require(not overlap, f"Review conflicting IDs {sorted(overlap)}")
        nodes.update(records)
        attempts.extend(dict(h, workspace=name) for h in history)
        stats[name] = dict(nodes=len(records), events=events, goals=len(history),
                           attempts=sum(sum(r["outcomes"].values()) for r in history),
                           linked=sum("lean" in d for d in records.values()),
                           pending=sum(bool(d["historical"].get("pending_publication"))
                                       for d in records.values()))
    unique(((x.lower(), x) for x in nodes), "case-insensitive node")
    order({k: d["stmt_deps"] + d["proof_deps"] +
           [x for s in d["proof"] for x in s["uses"]] for k, d in nodes.items()})
    output.mkdir(parents=True, exist_ok=True)
    write_lines(output / "imported.jsonl", (nodes[k] for k in sorted(nodes)))
    write_lines(output / "prior.jsonl", attempts)
    stats["sha256"] = {p: sha((output / p).read_bytes())
                       for p in ("imported.jsonl", "prior.jsonl")}
    (output / "sources.json").write_text(json.dumps(stats, indent=2, sort_keys=True) + "\n")
    return stats


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("induction", type=Path)
    ap.add_argument("axes", type=Path)
    ap.add_argument("new_directory", type=Path)
    args = ap.parse_args()
    print(migrate([("induction", args.induction), ("axes", args.axes)], args.new_directory))
