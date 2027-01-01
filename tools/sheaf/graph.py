"""Validate reviewed, bounded SHEAF DAGs before materializing an XMU draft."""
from __future__ import annotations

from datetime import date
import re

from records import (DATA, MODULE, NODE, ROOT, encode, order, read, require,
                     safe_child, sha)

DAG = DATA / "dag/nodes"
HEX = re.compile(r"[0-9a-f]{64}")
NAME = re.compile(r"[^\s./\\:]+(?:\.[^\s./\\:]+)*")
FIELDS = {"id", "kind", "target", "source", "statement", "stmt_deps", "proof_deps", "proof",
          "formal", "argument", "proof_origin", "mathlib_searches", "mathlib_match", "lean", "bmsz"}
META = {"scope", "issue", "mode", "hypotheses", "corrections", "sources",
        "labels", "description", "route", "origin_id", "context", "evidence", "review"}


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


def source_hashes(node, root=ROOT, *, known=None):
    """Pin all reviewed local source documents, including corrections and Lean."""
    meta = node["bmsz"]
    paths = {v.split("#")[0] for k in ("sources", "corrections") for v in meta[k]}
    if "argument" in node:
        paths.update(p.split("#")[0] for p in node["argument"]["sources"])
    if "lean" in node:
        paths.add(str(module_file(node["lean"]["module"], root).relative_to(root)))
    out = {}
    for rel in sorted(paths):
        if known is not None and rel in known:
            continue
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
    require(type(d.get("target", False)) is bool, f"{i} has a non-boolean target flag")
    if d.get("target"):
        require(d["kind"] == "statement" and mode not in {"mathlib", "source"},
                f"{i} is not a project theorem")
    require(mode in ("seed", "split", "mathlib", "reuse", "route", "source"), f"{i} invalid mode")
    require(isinstance(pf, list), f"{i} proof must be a list")
    require(("mathlib_match" in d) == (mode == "mathlib"), f"{i} ambiguous Mathlib leaf")
    require(("lean" in d) == (mode in {"reuse", "source"}), f"{i} unexpected Lean binding")
    if "labels" in m:
        require(mode in {"reuse", "mathlib"} and texts(m["labels"]) and m["labels"],
                f"{i} invalid blueprint labels")
    if mode == "source":
        require("description" in m and not d.get("target"), f"{i} is inspection-only")
    if "description" in m:
        info = m["description"]
        require(mode in {"reuse", "source"} and not pf and not d["proof_deps"]
                and not d["stmt_deps"] and d["kind"] == "statement"
                and isinstance(info, dict) and set(info) ==
                {"scope", "input", "formula", "translation", "review"}
                and text(info["formula"]) and isinstance(binding, dict)
                and "code" in binding and "labels" not in m,
                f"{i} needs one supplementary statement without a written proof")
        require(info["scope"] in {"public", "private", "instance", "generated"}
                and (mode == "source" or info["scope"] == "public")
                and binding.get("declaration", "").startswith("_private.") == (info["scope"] == "private"),
                f"{i} violates declaration visibility")
    if mode in {"reuse", "source"}:
        fields = {"module", "declaration", "statement"}
        require(isinstance(binding, dict) and set(binding) in (fields, fields | {"code", "kind", "span"})
                and all(text(binding[k]) for k in fields) and MODULE.fullmatch(binding["module"])
                and NAME.fullmatch(binding["declaration"])
                and (mode == "source" or text(m.get("evidence")))
                and text(m.get("review")), f"{i} needs a reviewed library binding")
        if "code" in binding:
            require(text(binding["code"]) and binding["statement"] in binding["code"]
                    and binding["kind"] in {"theorem", "definition", "constructor", "inductive", "opaque"}
                    and (binding["kind"] == "theorem") == (d["kind"] == "statement")
                    and isinstance(binding["span"], list) and len(binding["span"]) == 8
                    and all(type(n) == int and n >= 0 for n in binding["span"]),
                    f"{i} inconsistent Lean source")
    if "argument" in d:
        a = d["argument"]
        require(mode == "split" and isinstance(a, dict) and
                set(a) == {"owner", "review", "sources"} and text(a["owner"]) and
                NODE.fullmatch(a["owner"]) and text(a["review"]) and texts(a["sources"])
                and a["sources"], f"{i} invalid written argument")
    if "formal" in d:
        f = d["formal"]
        require(mode in {"seed", "split", "route"} and isinstance(f, dict)
                and set(f) == {"level", "references", "review", "nodes"}
                and f["level"] in {"complete", "component", "reference"} and text(f["review"])
                and texts(f["nodes"]) and f["nodes"] and texts(f["references"]) and f["references"],
                f"{i} invalid formal route")
    if mode in ("split", "mathlib") or "mathlib_searches" in d:
        check_search(d.get("mathlib_searches"), rev)
    if mode == "mathlib":
        match = d["mathlib_match"]
        require(isinstance(match, dict) and text(match.get("declaration"))
                and NAME.fullmatch(match["declaration"]) and text(match.get("comparison"))
                and not d["stmt_deps"], f"{i} incomplete Mathlib comparison")
    if mode == "route":
        require(d.get("formal", {}).get("level") == "complete" and not pf and not d["proof_deps"],
                f"{i} needs a complete reviewed route")
        return
    if mode in ("seed", "mathlib") or d["kind"] == "definition":
        require(not pf and not d["proof_deps"], f"{i} unexpected proof")
        if d["kind"] == "definition":
            require(mode not in ("seed", "split") or
                    bool(d["stmt_deps"]) == (mode == "split"),
                    f"{i} definition needs its notions before stage 2")
        return
    if mode in {"reuse", "source"} and not pf:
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


def claim_digest(node):
    """Identity being compared with a numbered statement, independent of proof revisions."""
    return sha(encode([node[k] for k in ("id", "kind", "statement", "stmt_deps")] +
                      [node["bmsz"][k] for k in ("scope", "hypotheses")]).encode())


def written_body(node):
    """Compare the entire proof as well as its hypotheses and source data."""
    return {k: v for k, v in node.items() if k not in ("id", "target", "formal", "argument")}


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
        if "argument" in node:
            j = node["argument"]["owner"]
            require(j in nodes and "argument" not in nodes[j] and
                    all(n.get("formal", {}).get("level") != "complete" for n in (node, nodes[j]))
                    and written_body(node) == written_body(nodes[j]),
                    f"{i} must share the exact written argument of {j}")
        links = node.get("formal", {}).get("nodes", [])
        require(all(j in nodes and nodes[j]["bmsz"]["mode"] in {"reuse", "mathlib"}
                    for j in links), f"{i} links to an unknown or unproved declaration")
        if node.get("formal", {}).get("level") == "complete" and node["kind"] == "statement":
            require(any(nodes[j]["kind"] == "statement" for j in links),
                    f"{i} needs a theorem in its formal route")
        edges[i] = node["stmt_deps"] + node["proof_deps"] + links
    return order(edges)


def load(directory=DAG, *, linked=True, catalog=None):
    items = {}
    for path in sorted(directory.glob("*.json")):
        require(not path.is_symlink(), f"Unexpected symlink {path}")
        d = read(path)
        if linked or not (d.get("bmsz", {}).get("mode") == "reuse" and "labels" in d["bmsz"]):
            items[path.stem] = d
    if linked and directory.resolve() == DAG.resolve():
        import proofs
        (catalog or proofs.Catalog()).connect(items)
    validate(items)
    return items


def closure(nodes, targets, statement_only=False, *, evidence=True):
    """Follow the written argument and optionally include separate formal evidence."""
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
            if evidence:
                todo.extend(nodes[i].get("formal", {}).get("nodes", []))
    return sorted(seen)


def endpoints(nodes, i):
    """Only a complete reviewed route can replace a task. References never can."""
    f = nodes[i].get("formal")
    return f["nodes"] if f and f["level"] == "complete" else [i]


def native_ids(nodes, i):
    """Share one task for two names of an identical argument. This supplies no Lean proof."""
    a = nodes[i].get("argument")
    return [a["owner"]] if a else endpoints(nodes, i)


def project(nodes, targets, root=ROOT):
    """Lower complete routes to native statements, leaving conditional goals live."""
    validate(nodes, pin(root))
    require(targets and texts(list(targets)), "Supply distinct targets")
    for i in targets:
        require(i in nodes and nodes[i]["kind"] == "statement"
                and nodes[i]["bmsz"]["mode"] not in {"mathlib", "source"}, f"{i} is not a project theorem")

    def expand(ids):
        return list(dict.fromkeys(j for i in ids for j in native_ids(nodes, i)))

    todo = expand(targets)
    native = {i for i in todo if nodes[i]["kind"] == "statement"}
    require(native, "Empty formal statement selection")
    projected, sources = {}, {}
    while todo:
        i = todo.pop()
        if i in projected:
            continue
        original = nodes[i]
        require(original["bmsz"]["mode"] != "source", f"{i} is inspection-only")
        node = dict(original, target=i in native)
        # A component or reading reference does not add premises to a proof.
        node.pop("formal", None)
        for k in ("stmt_deps", "proof_deps"):
            node[k] = expand(node[k])
            todo.extend(node[k])
        if node.get("proof"):
            node["proof"] = [dict(step, uses=expand(step["uses"])) for step in node["proof"]]
        projected[i] = node
        sources.update(source_hashes(node, root, known=sources))
    for i in closure(nodes, targets, evidence=False):
        if i not in projected:
            sources.update(source_hashes(nodes[i], root, known=sources))
    validate(projected, pin(root))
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
