"""Inspect the written argument and Lean implementation, or build a bounded SHEAF draft."""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path

import graph
import implementation
import library
import proofs
import runtime
from records import encode, require


def resolve(nodes, catalog, queries):
    result = []
    for q in queries:
        if q in nodes:
            result.append(q)
        elif q in catalog.ids:
            result.append(catalog.ids[q])
        else:
            result.extend(catalog.ids_for([q]))
    return proofs.distinct(result)


def report(nodes, catalog):
    """Count the different units independently. No conversion from evidence to paper status."""
    named = {d["lean"]["declaration"] for d in nodes.values() if "lean" in d and
             "labels" in d["bmsz"]}
    require(named == catalog.bindings.keys(), "Missing or extra declaration")
    require(all(nodes[k]["target"] for k in nodes if k in catalog.paper and
                catalog.paper[k]["result"]), "Missing numbered target")
    return dict(nodes=len(nodes),
                modes=Counter(d["bmsz"]["mode"] for d in nodes.values()),
                written_groups=len(catalog.labels),
                written_proofs=sum(bool(p["written_proof"]) for p in catalog.labels.values()),
                registered_declarations=len(catalog.bindings),
                mathlib=sorted(catalog.external),
                key_targets=len(catalog.roots),
                numbered=Counter(r["state"] for r in catalog.paper.values()),
                numbered_with_evidence=sum(bool(ns) for ns in catalog.papers.values()),
                numbered_without_evidence=[k for k, ns in catalog.papers.items() if not ns],
                shared_arguments=sum("argument" in d for d in nodes.values()),
                written_routes=Counter(nodes[i]["formal"]["level"] for i in proofs.links()))


def check(nodes, catalog):
    """Reconcile every generated node, its label group, owner, kind, source span and batch."""
    lib = library.Library(fresh=True)
    linked = implementation.check(lib, catalog.commands, catalog.ids)
    for key, node in nodes.items():
        f = node.get("formal")
        if f:
            require(f["nodes"] == catalog.ids_for(f["references"]), f"Changed members of {key}")
    return dict(report(nodes, catalog), implementation=linked)


def trace(nodes, catalog, queries, *, limit=None, code=False):
    """Include all available formal components without inferring completion of a goal."""
    lib = library.Library(fresh=True)
    seeds, origins = [], {}
    for q in queries:
        if q in lib.current:
            names = [q]
        else:
            names = []
            for i in resolve(nodes, catalog, [q]):
                d = nodes[i]
                members = d.get("formal", {}).get("nodes", [i])
                names.extend(nodes[k]["lean"]["declaration"] for k in members if "lean" in nodes[k])
        require(names, f"No direct project evidence for {q}. Inspect its written route with show.")
        seeds.extend(names)
        for n in proofs.distinct(names):
            origins.setdefault(n, []).append(q)
    depths = dict(implementation.walk(lib.current, seeds, limit))
    for r in implementation.records(lib, catalog.commands, catalog.ids, depths, code=code):
        n = r["declaration"]
        yield dict(r, depth=depths[n], selected_by=origins.get(n, []), labels=catalog.groups.get(n, []))


def show(nodes, catalog, queries, full):
    """Keep evidence and argument edges separate. Output one JSON object per requested node."""
    for key in resolve(nodes, catalog, queries):
        d = nodes[key]
        record = dict(node=d)
        if key in catalog.paper:
            record["paper"] = catalog.paper[key]
        if "formal" in d:
            record["declarations"] = [nodes[i] for i in d["formal"]["nodes"]]
        if "labels" in d["bmsz"]:
            record["groups"] = [catalog.labels[k] for k in d["bmsz"]["labels"]]
        if full:
            record["closure"] = {i: nodes[i] for i in graph.closure(nodes, [key]) if i != key}
        print(encode(record))


def export_keys(directory):
    """Write into a new directory. Review the diff before installing public target records."""
    c = proofs.Catalog()
    keys = c.key_records(c.declarations())
    directory.mkdir(mode=0o700)
    for k, d in sorted(keys.items()):
        with (directory / (k + ".json")).open("x", encoding="utf-8") as f:
            print(json.dumps(d, indent=2, ensure_ascii=False, sort_keys=True), file=f)
    return {"keys": len(keys)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    subs = p.add_subparsers(dest="action", required=True)
    subs.add_parser("check")
    k = subs.add_parser("keys", help="regenerate the selected public JSON records")
    k.add_argument("directory", type=Path)
    s = subs.add_parser("show", help="print a paper ID, node ID, label, selector or Lean name")
    s.add_argument("items", nargs="+")
    s.add_argument("--full", action="store_true", help="include the transitive closure")
    t = subs.add_parser("trace", help="trace actual project constants in Lean types and bodies")
    t.add_argument("items", nargs="+")
    t.add_argument("--depth", type=int, help="edge bound, zero selects just the immediate bindings")
    t.add_argument("--code", action="store_true", help="include the Lean command where available")
    q = subs.add_parser("draft", help="sync an isolated native draft without dispatching")
    q.add_argument("directory", type=Path)
    q.add_argument("items", nargs="+")
    q.add_argument("--template", type=Path, default=runtime.DEFAULT_TEMPLATE)
    args = p.parse_args()
    if args.action == "keys":
        print(encode(export_keys(args.directory)))
        return
    c = proofs.Catalog()
    nodes = graph.load(catalog=c)
    if args.action == "check":
        print(encode(check(nodes, c)))
    elif args.action == "trace":
        for row in trace(nodes, c, args.items, limit=args.depth, code=args.code):
            print(encode(row))
    elif args.action == "show":
        show(nodes, c, args.items, args.full)
    else:
        ids = resolve(nodes, c, args.items)
        result = runtime.prepare(args.directory, nodes, ids, template=args.template)
        print(encode(dict(sync=result["sync"], library_files=result["source_count"],
                          reused=len(result["bindings"]["read"]),
                          writers=len(result["bindings"]["write"]))))


if __name__ == "__main__":
    main()
