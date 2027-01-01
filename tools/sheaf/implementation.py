"""Follow the project constants that occur in the elaborated types and bodies.

Lean can generate cyclic references. This relation describes implementation
dependencies, independently of the acyclic written argument sent to SHEAF.
"""
from __future__ import annotations

from collections import deque
import gzip

import library
import passages
import spans
from records import encode, require, sha, write_lines


def walk(current, roots, limit=None):
    """Yield each declaration once, at the shortest distance from a selected root."""
    require(limit is None or limit >= 0, "Depth must be nonnegative")
    queue = deque((name, 0) for name in roots)
    seen = set()
    while queue:
        n, depth = queue.popleft()
        if n in seen:
            continue
        seen.add(n)
        d = current[n]
        yield n, depth
        if limit is None or depth < limit:
            queue.extend((key, depth + 1) for key in d.type + d.value if key not in seen)


def records(lib, commands, ids, keys, *, code=False):
    """Use exact source ranges when available, or the resolved owner for generated names."""
    last = None
    for n in keys:
        d, b = lib.current[n], commands.get(n)
        row = dict(declaration=n, module=d.module, kind=d.kind, instance=d.instance,
                   projection_of=d.projection, source=d.link(), type_refs=d.type,
                   value_refs=d.value, node=ids.get(n))
        if b:
            require(b.module == d.module and b.kind == d.kind and b.span[4] == d.line,
                    f"Wrong Lean range for {n}")
            row.update(span=b.span, sha256=b.digest, batch=b.batch)
            if code:
                if last != b.module:
                    text = spans.read_module(b.path())
                    last = b.module
                row.update(code=b.extract(text))
        else:
            require(not d.line, f"Missing Lean range for {n}")
        yield row


def check(lib, commands, ids):
    """Check all positioned declarations, including unregistered helpers."""
    require(commands.keys() <= lib.current.keys(), "Unknown Lean range")
    checked = {n: b.batch for n, b in commands.items() if b.batch}
    matches = {r["declaration"] for r in library.replay_rows()
               if checked.get(r["declaration"]) == r["batch"] and lib.status(r) == "same identity"}
    require(matches == checked.keys(), "Missing or stale replay for a positioned declaration")
    keys = sorted(lib.current, key=lambda n: (lib.current[n].module, n))
    for _ in records(lib, commands, ids, keys, code=True):
        pass
    return dict(project_names=len(keys), source_ranges=len(commands),
                replay_bindings=len(checked), owner_only=len(keys) - len(commands))


def snapshot(draft, nodes):
    """Preserve the entire library and written argument as searchable, read-only data.

    These are not scheduler tasks. A bounded projection can have a much smaller
    set of native nodes, including only the selected theorem and its prerequisites.
    """
    if not any("code" in d.get("lean", {}) for d in nodes.values()):
        return {}
    lib = library.Library(fresh=True)
    commands, _ = spans.load()
    ids = {d["lean"]["declaration"]: i for i, d in nodes.items() if "code" in d.get("lean", {})}
    labels = passages.blueprint()
    output = draft / "dag"
    data = output / "implementation.jsonl.gz"
    with data.open("xb") as f, gzip.GzipFile(fileobj=f, filename="", mode="wb", mtime=0) as z:
        for row in records(lib, commands, ids, sorted(lib.current)):
            z.write((encode(row) + "\n").encode())
    groups = output / "blueprint.jsonl"
    write_lines(groups, (labels[k] for k in sorted(labels)))
    notes = output / "statements.jsonl"
    write_lines(notes, (nodes[k] for k in sorted(nodes) if "description" in nodes[k]["bmsz"]))
    routes = output / "routes.jsonl"
    write_lines(routes, (nodes[k] for k in sorted(nodes)
                         if nodes[k]["bmsz"]["mode"] not in {"reuse", "source", "mathlib"}))
    return {p.relative_to(draft).as_posix(): sha(p.read_bytes()) for p in (data, groups, routes, notes)}
