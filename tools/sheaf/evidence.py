"""Compare replay inputs against a working tree, without carrying proofs across revisions."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import subprocess

import module_graph
from library import Library, PINS, replay_rows
from records import ROOT, encode, require, write_lines


def git(repo, args, data=None):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(repo), *args],
                                   input=data, text=True)


def objects(repo, queries, kind):
    """An abbreviated object ID must resolve uniquely. Missing history stays unknown."""
    answers = git(repo, ["cat-file", "--buffer", "--batch-check=%(objectname) %(objecttype)"],
                  "".join(x + "\n" for x in queries)).splitlines()
    require(len(queries) == len(answers), "Incomplete Git history query")
    return [parts[0] if len(parts) == 2 and parts[1] == kind else None
            for parts in map(str.split, answers)]


def paths(graph):
    return {**{key: "lean/" + key for key in PINS},
            **{m: "lean/" + m.replace(".", "/") + ".lean" for m in graph}}


def worktree(repo, graph):
    """Hash disk contents, including all uncommitted edits and untracked Lean sources."""
    files = paths(graph)
    require(not (repo / "lean/lakefile.lean").exists(), "Review alternative build settings")
    for key, rel in files.items():
        f = repo / rel
        require(f.resolve() == f and f.is_file(), f"Review path {key}")
    data = "".join(f + "\n" for f in files.values())
    ids = git(repo, ["hash-object", "--no-filters", "--stdin-paths"], data).splitlines()
    require(len(ids) == len(files), "Incomplete local file comparison")
    return dict(zip(files, ids))


def differences(repo, revision, modules, actual):
    """Return the sources whose Git blobs the checked revision cannot reproduce."""
    require(re.fullmatch(r"[a-f0-9]{7,64}", revision), f"Bad revision {revision!r}")
    commit, = objects(repo, [revision + "^{commit}"], "commit")
    if not commit:
        return None, None
    # A different toolchain or manifest invalidates every owner together.
    # Reading every historical import in that case would be redundant.
    settings = {**paths(()), "lakefile.lean": "lean/lakefile.lean"}
    expected = objects(repo, [commit + ":" + f for f in settings.values()], "blob")
    changes = {k for k, oid in zip(settings, expected) if actual.get(k) != oid}
    if changes:
        return commit, sorted(changes)
    files = {m: "lean/" + m.replace(".", "/") + ".lean" for m in sorted(modules)}
    expected = objects(repo, [commit + ":" + f for f in files.values()], "blob")
    changes = {k for k, oid in zip(files, expected) if actual[k] != oid}
    return commit, sorted(changes)


def owners(row):
    modules = {row["module"]}
    if row["statement_module"] != "-":
        modules.add(row["statement_module"])
    return modules


def classify(graph, changed, rows):
    if changed is None:
        return ["history unavailable"] * len(rows)
    if set(changed) & {*PINS, "lakefile.lean"}:
        return ["changed build settings"] * len(rows)
    affected = module_graph.closure(module_graph.users(graph), changed) if changed else set()
    return ["changed source or import" if owners(r) & affected else "matching inputs" for r in rows]


def review(lib, ledger, repo=ROOT, *, history=None):
    """Review candidates per revision. The caller must also check options and intended scope."""
    groups = defaultdict(list)
    result = []
    fingerprints = defaultdict(set)
    for row in ledger:
        status = lib.status(row)
        item = dict(row, comparison=status)
        if status == "same identity":
            groups[row["revision"]].append(item)
        result.append(item)
    actual = worktree(repo, lib.imports)
    for rev, items in sorted(groups.items()):
        requested = set().union(*(owners(row) for row in items))
        scope = module_graph.closure(lib.imports, requested)
        require(scope <= lib.imports.keys(), f"Missing sources for {rev}")
        commit, changed = differences(history or repo, rev, scope, actual)
        for item, status in zip(items, classify(lib.imports, changed, items)):
            item.update(commit=commit, comparison=status)
            if status == "matching inputs":
                fingerprints[item["declaration"]].add(item["type_sha256"])
    for row in result:
        if row["comparison"] == "matching inputs" and len(fingerprints[row["declaration"]]) > 1:
            row["comparison"] = "conflicting type hashes"
    require(actual == worktree(repo, lib.imports), "Input changed during history check")
    return result


def summary(lib, results):
    matched = {r["declaration"] for r in results if r["comparison"] == "matching inputs"}
    history = {r["declaration"] for r in results}
    return dict(rows=dict(sorted(Counter(r["comparison"] for r in results).items())),
                candidates=len(matched), current_with_history=len(lib.current.keys() & history),
                current_without_history=len(lib.current.keys() - history))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--batch", action="append", help="Limit rows to this batch (repeatable)")
    cli.add_argument("--name", action="append", help="Limit rows to this exact name (repeatable)")
    cli.add_argument("--history", type=Path, help="Use a separate Git repository for historical blobs")
    cli.add_argument("--out", type=Path, help="New file for the per-row comparison")
    args = cli.parse_args()
    index = Library(fresh=True)
    ledger = [r for r in replay_rows() if (not args.batch or r["batch"] in args.batch)
              and (not args.name or r["declaration"] in args.name)]
    results = review(index, ledger, history=args.history)
    for key, wanted in (("batch", args.batch), ("declaration", args.name)):
        missing = set(wanted or []) - {row[key] for row in results}
        if missing:
            print("No records in selection", encode(sorted(missing)))
    if args.out:
        write_lines(args.out, results)
    stats = summary(index, results)
    if args.batch or args.name:
        # A filtered selection cannot establish the absence of other historical checks.
        stats = dict(selection_rows=stats["rows"], selected_candidates=stats["candidates"])
    print(json.dumps(stats, sort_keys=True, indent=2))
