"""Direct Lean imports. Each module, even a re-export, contributes to its users."""
from __future__ import annotations

from collections import defaultdict
import gzip
import json
from pathlib import Path

from records import MODULE, ROOT, encode, lines, order, require, sha, unique

ROOT_MODULE = "CombUnipotent"
FILE = "imports.jsonl.gz"


def closure(graph, seeds):
    result = set()
    stack = list(seeds)
    while stack:
        name = stack.pop()
        if name not in result:
            result.add(name)
            stack.extend(graph.get(name, ()))
    return result


def users(graph):
    reverse = defaultdict(set)
    for module, deps in graph.items():
        for dep in deps:
            reverse[dep].add(module)
    return reverse


def check(graph, sources=None):
    require(ROOT_MODULE in graph, "Root import missing from inventory")
    for name, deps in graph.items():
        require(name == ROOT_MODULE or MODULE.fullmatch(name), f"Invalid module {name}")
        require(all(isinstance(v, str) for v in deps), f"Invalid imports for {name}")
    order(graph)
    found = closure(graph, [ROOT_MODULE])
    require(len(graph) == len(found), f"Outside root import {sorted(graph.keys() - found)}")
    if sources is not None:
        diff = graph.keys() ^ sources
        require(not diff, f"Module inventory differs from Lean sources {sorted(diff)}")


def source_modules():
    base = ROOT / "lean"
    return {ROOT_MODULE} | {
        ".".join(f.relative_to(base).with_suffix("").parts)
        for f in (base / ROOT_MODULE).rglob("*.lean")
    }


def pack(raw, directory):
    graph = unique(((d["module"], d["imports"]) for d in lines(Path(str(raw) + ".imports"))),
                   "module imports")
    check(graph, source_modules())
    path = directory / FILE
    with path.open("xb") as f, gzip.GzipFile(fileobj=f, filename="", mode="wb", mtime=0) as out:
        for name, deps in sorted(graph.items()):
            out.write((encode([name, deps]) + "\n").encode())
    return dict(modules=len(graph), imports=sum(map(len, graph.values())),
                sha256=sha(path.read_bytes()))


def load(directory, meta, fresh):
    path = directory / FILE
    require(meta["sha256"] == sha(path.read_bytes()), "Damaged import index")
    with gzip.open(path, "rt", encoding="utf-8") as f:
        graph = unique((json.loads(line) for line in f), "module imports")
    require(len(graph) == meta["modules"] and sum(map(len, graph.values())) == meta["imports"],
            "Wrong module or import count")
    check(graph, source_modules() if fresh else None)
    return graph
