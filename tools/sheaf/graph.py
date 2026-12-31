"""Validate reviewed, bounded SHEAF DAGs before materializing an XMU draft."""
from __future__ import annotations

from datetime import date
import re

from records import (DATA, MODULE, NODE, ROOT, encode, order, read, require,
                     safe_child, sha)

DAG = DATA / "dag/nodes"
HEX = re.compile(r"[0-9a-f]{64}")
NAME = re.compile(r"[^\s./\\:]+(?:\.[^\s./\\:]+)*")
FIELDS = {"id", "kind", "source", "statement", "stmt_deps", "proof_deps", "proof",
          "proof_origin", "mathlib_searches", "mathlib_match", "lean", "bmsz"}
META = {"scope", "issue", "mode", "hypotheses", "corrections", "sources",
        "route", "origin_id", "context", "evidence", "review"}


def text(value):
    return isinstance(value, str) and value.strip() and "\x00" not in value


def texts(value):
    return isinstance(value, list) and all(map(text, value)) and len(set(value)) == len(value)


def pin(root=ROOT):
    p = read(root / "lean/lake-manifest.json")
    matches = [x["rev"] for x in p["packages"] if x["name"] == "mathlib"]
    require(len(matches) == 1, "Expected one Mathlib revision")
    return matches[0]


def module_file(module, root=ROOT):
    require(isinstance(module, str) and MODULE.fullmatch(module), f"Invalid module {module!r}")
    return safe_child(root, "lean/" + module.replace(".", "/") + ".lean")


def source_hashes(node, root=ROOT):
    """Pin all reviewed local source documents, including corrections and Lean."""
    meta = node["bmsz"]
    paths = {v.split("#")[0] for k in ("sources", "corrections") for v in meta[k]}
    if "lean" in node:
        paths.add(str(module_file(node["lean"]["module"], root).relative_to(root)))
    out = {}
    for rel in sorted(paths):
        path = safe_child(root, rel)
        require(path.is_file(), f"Missing source {rel}")
        out[rel] = sha(path.read_bytes())
    return out


def check_search(record, rev):
    require(isinstance(record, dict) and record.get("revision") == rev
            and text(record.get("tool")) and text(record.get("date")),
            "Missing or stale Mathlib search")
    date.fromisoformat(record["date"])
    results = record.get("result")
    require(isinstance(results, list) and results, "Missing Mathlib queries")
    for result in results:
        require(isinstance(result, dict) and text(result.get("query")) and
                ((type(result.get("count")) is int and result["count"] >= 0)
                 or text(result.get("result"))), "Missing Mathlib query or outcome")


def check_node(d, rev):
    require(isinstance(d, dict) and not set(d) - FIELDS, "Unknown field in executable node")
    i = d.get("id")
    require(isinstance(i, str) and NODE.fullmatch(i), "Invalid node id")
    require(d.get("kind") in ("definition", "statement") and text(d.get("source"))
            and text(d.get("statement")), f"{i} needs a statement and source")
    m = d.get("bmsz")
    require(isinstance(m, dict) and not set(m) - META and text(m.get("scope"))
            and type(m.get("issue")) is int and m["issue"] > 0 and m["issue"] != 40,
            f"{i} needs a scope and current issue")
    for field in ("hypotheses", "corrections", "sources"):
        require(texts(m.get(field)), f"{i} needs explicit {field}")
    require(m["sources"], f"{i} missing source locations")
    for field in ("stmt_deps", "proof_deps"):
        require(texts(d.get(field)) and all(map(NODE.fullmatch, d[field])),
                f"{i} invalid {field}")
    pf, binding = d.get("proof", []), d.get("lean")
    mode = m.get("mode")
    require(mode in ("seed", "split", "mathlib", "reuse"), f"{i} invalid mode")
    require(isinstance(pf, list), f"{i} proof must be a list")
    require(("mathlib_match" in d) == (mode == "mathlib"), f"{i} ambiguous Mathlib leaf")
    require(("lean" in d) == (mode == "reuse"), f"{i} unexpected Lean binding")
    if mode == "reuse":
        require(isinstance(binding, dict) and set(binding) == {"module", "declaration", "statement"}
                and all(text(x) for x in binding.values()) and MODULE.fullmatch(binding["module"])
                and NAME.fullmatch(binding["declaration"]) and text(m.get("evidence"))
                and text(m.get("review")), f"{i} needs a reviewed library binding")
    if mode in ("split", "mathlib") or "mathlib_searches" in d:
        check_search(d.get("mathlib_searches"), rev)
    if mode == "mathlib":
        match = d["mathlib_match"]
        require(isinstance(match, dict) and text(match.get("declaration"))
                and NAME.fullmatch(match["declaration"]) and text(match.get("comparison"))
                and not d["stmt_deps"], f"{i} incomplete Mathlib comparison")
    if mode in ("seed", "mathlib") or d["kind"] == "definition":
        require(not pf and not d["proof_deps"], f"{i} unexpected proof")
        if d["kind"] == "definition":
            require(mode not in ("seed", "split") or
                    bool(d["stmt_deps"]) == (mode == "split"),
                    f"{i} definition needs its notions before stage 2")
        return
    if mode == "reuse" and not pf:
        require(not d["proof_deps"], f"{i} library boundary has no proof steps")
        return
    require(pf and text(d.get("proof_origin")), f"{i} missing written proof or origin")
    uses = set()
    for step in pf:
        require(isinstance(step, dict) and set(step) <= {"text", "uses", "elementary"}
                and text(step.get("text")) and texts(step.get("uses"))
                and type(step.get("elementary")) is bool, f"{i} invalid proof step")
        require(bool(step["uses"]) != step["elementary"],
                f"{i} name uses or explain the elementary step")
        uses.update(step["uses"])
    require(uses == set(d["proof_deps"]), f"{i} proof steps disagree with proof_deps")


def validate(nodes, rev=None):
    rev = rev or pin()
    bindings, edges = {}, {}
    for i, node in nodes.items():
        check_node(node, rev)
        require(i == node["id"], f"Wrong id {i}")
        if node.get("lean"):
            name = node["lean"]["declaration"]
            require(name not in bindings, f"Duplicate library identity {name}")
            bindings[name] = i
        edges[i] = node["stmt_deps"] + node["proof_deps"]
    return order(edges)


def load(directory=DAG):
    items = {}
    for path in sorted(directory.glob("*.json")):
        require(not path.is_symlink(), f"Unexpected symlink {path}")
        items[path.stem] = read(path)
    validate(items)
    return items


def closure(nodes, targets, statement_only=False):
    """Compute only the requested mathematical closure. Do not follow issue links."""
    todo, seen = list(targets), set()
    require(todo and texts(todo), "Supply distinct target IDs")
    while todo:
        i = todo.pop()
        require(i in nodes, f"Missing node {i}")
        if i in seen:
            continue
        seen.add(i)
        todo.extend(nodes[i]["stmt_deps"])
        if not statement_only:
            todo.extend(nodes[i]["proof_deps"])
    return sorted(seen)


def project(nodes, targets, root=ROOT):
    """Create native SHEAF records. Select targets independently for each draft."""
    validate(nodes, pin(root))
    keys = closure(nodes, targets)
    for i in targets:
        require(nodes[i]["kind"] == "statement" and nodes[i]["bmsz"]["mode"] != "mathlib",
                f"{i} is not a project theorem")
    projected, sources = {}, {}
    for i in keys:
        node = nodes[i]
        projected[i] = dict(node, target=i in targets)
        sources.update(source_hashes(node, root))
    return projected, sources


def write_dag(path, projected):
    """Write once, without merging stale files or following a link."""
    require(not path.is_symlink() and (not path.exists() or
            (path.is_dir() and not any(path.iterdir()))), "Expected an empty node directory")
    path.mkdir(parents=True, exist_ok=True)
    for i, d in sorted(projected.items()):
        require(NODE.fullmatch(i) and i == d["id"], f"Invalid node filename {i}")
        with (path / (i + ".json")).open("x", encoding="utf-8") as f:
            print(encode(d), file=f)
