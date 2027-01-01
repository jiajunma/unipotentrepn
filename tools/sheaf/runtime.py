"""Materialize a bounded BMSZ project with the pinned native SHEAF XMU tools."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import graph
from records import (DATA, ROOT, decode, encode, read, require, rows, safe_child, sha, write_lines)

PROFILE = DATA / "runtime.json"
DEFAULT_TEMPLATE = Path.home() / "codex/mycode/SHEAF/template"
PINS = ("lakefile.toml", "lake-manifest.json", "lean-toolchain")
OPERATIONS = {"init", "sync", "ready", "doctor", "status", "stats", "history"}
QUALIFIED = re.compile(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*")


def change(text, original, replacement):
    require(text.count(original) == 1, f"Unexpected SHEAF interface {original!r}")
    return text.replace(original, replacement)


def adapt(rel, data):
    """Apply the two compatibility edits only to the earlier pinned release."""
    if rel == "tools/tasks.py" and b"def rendered_interface(" in data:
        return data
    if rel == "tools/dag_queue.py" and b"def reused(" in data:
        return data
    if rel == "tools/dag_queue.py":
        text = data.decode()
        text = change(text, "    if is_def(d):\n        return has_decl(d)",
                      '    if d.get("bmsz", {}).get("mode") == "reuse" and has_decl(d):\n'
                      '        return True\n'
                      '    if is_def(d):\n        return has_decl(d)')
        return text.encode()
    if rel == "tools/tasks.py":
        # A chapter often cites many declarations from the same file. Cache
        # only the pure renderer, keyed by the entire source in this process.
        # Still read every module on each use and hash every node separately.
        text = data.decode()
        marker = "def statement_hash(g: Dag, t: str) -> str:"
        text = change(text, marker, """from functools import lru_cache


@lru_cache(maxsize=4096)
def rendered_interface(source):
    itf = li.interface(source)
    itf.pop("#imports", None)
    itf.pop("#public", None)
    return json.dumps(itf, sort_keys=True).encode()


""" + marker)
        text = change(text, r"""            itf = li.interface(li.file_of(m).read_text(errors="ignore"))
            itf.pop("#imports", None); itf.pop("#public", None)
            h.update(i.encode() + b"\0" + json.dumps(itf, sort_keys=True).encode())""",
                      r"""            source = li.file_of(m).read_text(errors="ignore")
            h.update(i.encode() + b"\0" + rendered_interface(source))""")
        return text.encode()
    return data


def install(template, draft):
    """Copy only reviewed source files. Never import credentials or coordination state."""
    profile = read(PROFILE)
    current = profile["files"]
    accepted = [current]
    for version in (profile["previous"], *profile.get("legacy", [])):
        release = dict(current, **version["files"])
        accepted.append({p: h for p, h in release.items() if h is not None})
    files = {}
    for rel in current:
        path = safe_child(template, rel)
        if path.exists():
            files[rel] = path.read_bytes()
    actual = {rel: sha(data) for rel, data in files.items()}
    require(actual in accepted, "Unknown or mixed SHEAF release. Check sheaf/runtime.json")
    installed = {}
    for rel, data in files.items():
        dest = safe_child(draft, rel)
        dest.parent.mkdir(parents=True, exist_ok=True)
        result = data if actual == current else adapt(rel, data)
        with dest.open("xb") as f:
            f.write(result)
        dest.chmod(0o700 if dest.suffix in (".sh", ".py", ".sbatch") else 0o600)
        installed[rel] = sha(result)
    if "tools/xmu_pipeline.py" in installed:
        rel = "tools/kimi_guidance.py"
        data = Path(__file__).with_name("kimi_guidance.py").read_bytes()
        with safe_child(draft, rel).open("xb") as f:
            f.write(data)
        installed[rel] = sha(data)
    return installed


def native(draft, action, *args):
    require(action in OPERATIONS, f"Restricted SHEAF action {action}")
    info = read(draft / "coord/bmsz.json")
    require(info["draft"] == str(draft.resolve()), "Draft root changed")
    for rel, digest in info["tools"].items():
        require(sha(safe_child(draft, rel).read_bytes()) == digest, f"Changed tool {rel}")
    env = dict(os.environ, SHEAF_SITE="xmu")
    for var in list(env):
        if var.lower().endswith("_proxy") or var in ("SHEAF_CONTROL_RATE", "SHEAF_TREE"):
            del env[var]
    proc = subprocess.run([sys.executable, "-I", "-B", "tools/xmu.py", action, *args],
                          cwd=draft, env=env, capture_output=True, text=True)
    require(proc.returncode == 0, f"SHEAF {action} failed: {proc.stderr[:1000]}")
    return [decode(s) for s in proc.stdout.splitlines() if s.strip()]


def check_context(c, root):
    require(isinstance(c, dict) and set(c) == {"module", "namespace", "declaration",
            "imports", "objects"}, "Supply the module, namespace, name, imports and objects")
    space, name = c["namespace"], c["declaration"]
    require(isinstance(space, str) and QUALIFIED.fullmatch(space) and
            isinstance(name, str) and graph.NAME.fullmatch(name) and
            name.rpartition(".")[0] == space and graph.text(c["objects"]),
            "Invalid namespace, declaration or mathematical context")
    require(not graph.module_file(c["module"], root).exists(), f"Module already exists {c['module']}")
    require(graph.texts(c["imports"]), "List distinct required imports")
    for m in c["imports"]:
        if m == "Mathlib" or (m.startswith("Mathlib.") and QUALIFIED.fullmatch(m)):
            continue
        require(graph.module_file(m, root).is_file(), f"Missing project import {m}")


def owners(nodes, root=ROOT):
    """Several read-only declarations can share an owner. Writers may never do so."""
    bindings, writers, names = {}, {}, {}
    commands = None
    if any("code" in d.get("lean", {}) for d in nodes.values()):
        import library
        import spans
        commands, _ = spans.load()
        require(library.fingerprint() == read(spans.BASE / spans.INDEX)["fingerprint"],
                "The Lean library, pins or export tool have changed")
    for i, node in nodes.items():
        if "lean" in node:
            b = node["lean"]
            require("context" not in node["bmsz"], f"{i} cannot edit an existing declaration")
            path = graph.module_file(b["module"], root)
            if "code" in b:
                item = commands.get(b["declaration"])
                require(item and item.module == b["module"] and item.kind == b["kind"]
                        and item.batch == node["bmsz"]["evidence"] and item.span == b["span"]
                        and sha(b["code"].encode()) == item.digest,
                        f"{i} stale Lean command")
            else:
                require(b["statement"].strip() in path.read_text(), f"{i} stale Lean signature")
            bindings[i] = (b["module"], b["declaration"])
        elif "context" in node["bmsz"]:
            b = node["bmsz"]["context"]
            check_context(b, root)
            require(b["module"] not in writers, f"Competing writers for {b['module']}")
            writers[b["module"]] = i
        else:
            continue
        require(b["declaration"] not in names, f"Duplicate declaration {b['declaration']}")
        names[b["declaration"]] = i
    if bindings:
        unresolved = {(*pair, nodes[i]["bmsz"]["evidence"]) for i, pair in bindings.items()}
        for r in rows(root / "lean/blueprint/papers/replays.tsv"):
            unresolved.discard((r["module"], r["declaration"], r["batch"]))
        require(not unresolved, f"No matching replay identity {sorted(unresolved)[:1]}")
    return {"read": bindings, "write": writers}


def copy_library(root, draft):
    """Copy only project sources. No symlink, shared build tree, private draft or cache."""
    base = root / "lean"
    files = sorted((base / "CombUnipotent").rglob("*.lean"))
    files += [base / p for p in (*PINS, "CombUnipotent.lean")]
    hashes = {}
    for path in files:
        rel = path.relative_to(root).as_posix()
        data = safe_child(root, rel).read_bytes()
        hashes[rel] = sha(data)
        dest = draft / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as f:
            f.write(data)
    return hashes


def prepare(draft, nodes, targets, *, template=DEFAULT_TEMPLATE, root=ROOT, keys=()):
    """Run on a CPU node. Failed preparations remain isolated for diagnosis."""
    os.umask(0o077)
    root, draft = root.resolve(), draft.absolute()
    require(draft.resolve() == draft and not draft.exists() and root not in draft.parents,
            "Choose a new private draft outside the source checkout")
    require(template.resolve() not in draft.parents, "Keep the template unchanged")
    projected, sources = graph.project(nodes, targets, root)
    native_targets = sorted(k for k, d in projected.items() if d["target"])
    mapping = owners(projected, root)
    require(graph.texts(list(keys)) and all(i in projected and i not in native_targets
            and projected[i]["kind"] == "statement" and "lean" not in projected[i]
            for i in keys), "Choose reachable new non-target key statements explicitly")
    draft.mkdir(mode=0o700)
    tools = install(template, draft)
    config = draft / "coord/dispatch.json"
    settings = dict(read(config), key_theorems=sorted(keys))
    if tools["tools/xmu_jobs.py"] == read(PROFILE)["files"]["tools/xmu_jobs.py"]:
        settings.update(slots=68, kimi_slots=64, kimi_per_job=64, starts_per_min=64)
    config.write_text(encode(settings) + "\n")
    tools["coord/dispatch.json"] = sha(config.read_bytes())
    library = copy_library(root, draft)
    require(all(library[p] == v for p, v in sources.items() if p in library),
            "Source changed during preparation")
    # Keep the uncontracted written argument alongside its native realization.
    # Only dag/nodes is scanned by the scheduler.
    arguments = draft / "dag/written.jsonl"
    arguments.parent.mkdir(parents=True, exist_ok=True)
    write_lines(arguments, (nodes[i] for i in graph.closure(nodes, targets, evidence=False)
                            if nodes[i]["bmsz"]["mode"] != "reuse"))
    import implementation
    manifest = dict(written=sha(arguments.read_bytes()), catalog=implementation.snapshot(draft, nodes),
                    draft=str(draft), tools=tools, sources=sources, targets=native_targets,
                    requested={i: graph.native_ids(nodes, i) for i in targets},
                    keys=sorted(keys), owners=mapping, nodes=sha(encode(projected).encode()),
                    library=library, profile=sha(PROFILE.read_bytes()))
    with (draft / "coord/bmsz.json").open("x") as f:
        print(encode(manifest), file=f)
    native(draft, "init", "CombUnipotent", "--draft")
    graph.write_dag(draft / "dag/nodes", projected)
    result, = native(draft, "sync")
    require(result["targets"] == native_targets and not result["confirmed"],
            "Unexpected SHEAF targets or existing approval")
    return {"sync": result, "ready": native(draft, "ready"), "bindings": mapping,
            "source_count": len(library)}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("draft", type=Path)
    p.add_argument("targets", nargs="+")
    p.add_argument("--nodes", type=Path, default=graph.DAG)
    p.add_argument("--template", type=Path, default=DEFAULT_TEMPLATE)
    p.add_argument("--key", action="append", default=[])
    args = p.parse_args()
    print(json.dumps(prepare(args.draft, graph.load(args.nodes), args.targets,
                             template=args.template, keys=args.key), indent=2))
