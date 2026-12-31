"""Join the elaborated project library to the reader, replay and contribution ledgers."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import gzip
import json
from pathlib import Path
import re
from typing import NamedTuple

import module_graph
from inventory import source_files
from records import (DATA, MODULE, PAPERS, ROOT, encode, lines, read, require,
                     rows, sha, split, unique)

INDEX = DATA / "library"
REPLAYS = PAPERS / "replays.tsv"
LEDGER = PAPERS / "VERIFICATION.md"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
KINDS = {"constructor", "definition", "inductive", "recursor", "theorem", "opaque"}
PINS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")


class Decl(NamedTuple):
    name: str
    module: str
    kind: str
    instance: bool
    line: int | None
    type: tuple
    value: tuple
    owner: str
    projection: str | None = None

    def path(self):
        return "lean/" + self.module.replace(".", "/") + ".lean"

    def link(self):
        return self.path() + (f"#L{self.line}" if self.line and self.module == self.owner else "")


def fingerprint():
    lean = ROOT / "lean"
    sources = sorted((lean / "CombUnipotent").rglob("*.lean")) + [lean / "CombUnipotent.lean"]
    return dict(library=source_files(sources), pins=source_files(lean / p for p in PINS),
                exporter=sha((ROOT / "tools/sheaf/Inventory.lean").read_bytes()))


def pack(raw, reader, directory):
    """Store every (module, name) occurrence. Integers are file-local name offsets."""
    data = sorted(lines(raw), key=lambda r: (r["name"], r["module"]))
    names = sorted({r["name"] for r in data})
    ids = {name: i for i, name in enumerate(names)}
    expected = read(reader)
    require(expected["generated_by"] == "lean/blueprint/Reader.lean" and
            expected["count"] == len(expected["decls"]), "Unexpected reader data")
    external = {s: r for s, r in expected["decls"].items() if s not in ids}
    require(all(r["file"].startswith("lean/.lake/packages/mathlib/") for r in external.values()),
            "Missing project declarations referenced by Reader")
    directory.mkdir()
    graph = module_graph.pack(raw, directory)
    path = directory / "declarations.jsonl.gz"
    seen = set()
    with path.open("xb") as f, gzip.GzipFile(fileobj=f, filename="", mode="wb", mtime=0) as out:
        for r in data:
            d = Decl(**r)
            check(d)
            if d.name in expected["decls"] and d.module == d.owner:
                item = expected["decls"][d.name]
                require(item["file"] == d.path() and item["line"] == d.line,
                        f"Reader mismatch {d.name}")
                seen.add(d.name)
            compact = d._replace(type=[ids[k] for k in d.type], value=[ids[k] for k in d.value],
                                 owner=d.owner if d.module != d.owner else "")
            out.write((encode(compact) + "\n").encode())
    require(len(seen) + len(external) == expected["count"], "Not all Reader names resolved")
    meta = dict(graph=graph, fingerprint=fingerprint(), sha256=sha(path.read_bytes()), occurrences=len(data),
                names=len(ids), reader_names=len(seen), mathlib=external)
    (directory / "index.json").write_text(json.dumps(meta, ensure_ascii=False, sort_keys=True,
                                                     indent=2) + "\n")
    return meta


def check(d):
    require(MODULE.fullmatch(d.module) and d.owner and d.name and d.kind in KINDS
            and type(d.instance) is bool and (d.line is None or type(d.line) is int and d.line > 0),
            f"Malformed declaration {d.name} in {d.module}")


class Library:
    def __init__(self, directory=INDEX, *, fresh=False):
        self.meta = read(directory / "index.json")
        if fresh:
            require(fingerprint() == self.meta["fingerprint"],
                    "Source, exporter or dependency change requires a new library index")
        path = directory / "declarations.jsonl.gz"
        require(sha(path.read_bytes()) == self.meta["sha256"], "Damaged declaration index")
        with gzip.open(path, "rt", encoding="utf-8") as f:
            data = [Decl(*json.loads(line)) for line in f]
        names = sorted({d.name for d in data})
        require(len(data) == self.meta["occurrences"] and len(names) == self.meta["names"],
                "Wrong occurrence or declaration count")

        def resolve(index):
            require(type(index) is int and 0 <= index < len(names), f"Bad name offset {index}")
            return names[index]

        def unpack(d):
            item = d._replace(type=tuple(map(resolve, d.type)), value=tuple(map(resolve, d.value)),
                              owner=d.owner or d.module)
            check(item)
            return item

        self.all = unique((((d.module, d.name), unpack(d)) for d in data), "library declaration")
        self.current = unique(((d.name, d) for d in self.all.values() if d.owner == d.module),
                              "resolved declaration")
        self.external = {d.name: d.owner for d in self.all.values() if d.owner.startswith("Mathlib.")}
        owners = {n: d.module for n, d in self.current.items()}
        require(not owners.keys() & self.external.keys(), "Incompatible Lean owners")
        owners.update(self.external)
        require(all(owners.get(d.name) == d.owner for d in self.all.values()),
                "Unresolved or ambiguous Lean owner")
        require(all(n in self.current for d in self.all.values() for n in d.type + d.value),
                "Project edge to an unresolved owner")
        counts = Counter(d.name for d in self.all.values())
        self.shared = {n for n, count in counts.items() if count > 1}
        self.reader = self.meta["mathlib"]
        self.imports = module_graph.load(directory, self.meta["graph"], fresh)
        require(all(m in self.imports for m, _ in self.all), "Unknown owner module")

    def status(self, row):
        name = row["declaration"]
        if name in getattr(self, "external", {}):
            return "Mathlib owner"
        if name not in self.current:
            return "retired"
        if name in self.shared:
            return "multiple owners"
        decl = self.current[name]
        if decl.module != row["module"]:
            return "moved"
        if row.get("kind", decl.kind) != decl.kind:
            return "changed kind"
        if row.get("requested") == "instance" and not decl.instance:
            return "changed instance"
        if "statement_module" in row and row.get("statement", "-") != "-":
            spec = self.current.get(row["statement"])
            if not spec or spec.module != row["statement_module"]:
                return "changed specification owner"
        if row.get("projection_of", "-") != "-":
            if row["projection_of"] not in self.current:
                return "retired projection source"
            if row["projection_of"] != decl.projection:
                return "changed projection"
        return "same identity"


def reader_changes(lib, labels=None):
    """Follow a former reader name to reviewed passages without redirecting a proof."""
    path = DATA / "migration/reader-changes.tsv"
    changes = unique(((r["declaration"], r) for r in rows(path)), "former reader name")
    for old, rec in changes.items():
        current, passages = split(rec["current"]), split(rec["labels"])
        require(MODULE.fullmatch(rec["module"]) and rec["action"] and passages,
                f"Incomplete former reader location {old}")
        require(all(n in lib.current for n in current), f"Unresolved reading for {old}")
        if labels is not None:
            require(all(k in labels for k in passages), f"Missing reader passage for {old}")
            require(all(old not in labels[k]["declarations"] for k in passages),
                    f"Review reintroduced reader name {old}")
        rec.update(current=current, labels=passages)
    return changes


def revisions():
    text = LEDGER.read_text()
    items = re.findall(r"^\|\s*([\w-]+)\s*\|\s*([a-f0-9]{7,40})\s*\|", text, re.M)
    items += re.findall(r", (D82M?) at\n\x60([a-f0-9]{7,40})\x60", text)
    return unique(items, "batch revision")


def contributions():
    for f in sorted(PAPERS.glob("*_authors.tsv")):
        for line, row in enumerate(rows(f), 2):
            yield dict(row, source=f"{f.name}#L{line}")


def replay_rows():
    seen, versions = set(), revisions()
    for ln, row in enumerate(rows(REPLAYS), 2):
        key = (row["batch"], row["module"], row["declaration"])
        require(key not in seen and row["batch"] in versions, f"Duplicate or unversioned batch {key}")
        seen.add(key)
        require(re.fullmatch(r"[a-f0-9]{64}", row["type_sha256"])
                and set(split(row["axioms"])) <= AXIOMS and
                (row["statement"] == "-") == (row["statement_module"] == "-"),
                f"Malformed replay record {ln}")
        yield dict(row, revision=versions[row["batch"]], source=f"replays.tsv#L{ln}")


def reconcile(lib):
    """An identity match is not permission to reuse verification evidence."""
    groups = defaultdict(list)
    for r in replay_rows():
        groups[r["module"], r["declaration"]].append(r)
    mismatches, statuses, identities = [], Counter(), Counter()
    batches, specs, projections, changed = set(), 0, 0, 0
    for (module, name), history in sorted(groups.items()):
        states = {lib.status(r) for r in history}
        changed += len({r["type_sha256"] for r in history}) > 1
        for r in history:
            statuses[lib.status(r)] += 1
            batches.add(r["batch"])
            specs += r["statement"] != "-"
            projections += r["projection_of"] != "-"
        identities[", ".join(sorted(states))] += 1
        if states != {"same identity"}:
            current = lib.current.get(name)
            mismatches.append(dict(module=module, declaration=name,
                                   owner=current.module if current else None,
                                   states=sorted(states), batches=[r["batch"] for r in history]))
    authors = Counter(lib.status(r) for r in contributions())
    result = dict(declarations=len(lib.current), occurrences=len(lib.all),
                  reader_changes=dict(Counter(r["action"] for r in reader_changes(lib).values())),
                  names=len(lib.current) + len(lib.external), mathlib_owners=len(lib.external),
                  modules=len(lib.imports), direct_imports=lib.meta["graph"]["imports"],
                  modules_with_declarations=len({m for m, n in lib.all}),
                  generated_names_in_multiple_modules=len(lib.shared),
                  kinds=dict(Counter(d.kind for d in lib.all.values())),
                  instances=sum(d.instance for d in lib.all.values()),
                  type_edges=sum(len(d.type) for d in lib.all.values()),
                  value_edges=sum(len(d.value) for d in lib.all.values()),
                  replay_rows=dict(statuses), replay_identities=dict(identities),
                  batches=len(batches), identities_with_multiple_type_hashes=changed,
                  specification_rows=specs, projection_rows=projections, authors=dict(authors))
    return result, mismatches


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--pack", nargs=2, type=Path, metavar=("INVENTORY", "READER"))
    cli.add_argument("--index", type=Path, default=INDEX)
    cli.add_argument("--exceptions", type=Path)
    args = cli.parse_args()
    if args.pack:
        pack(*args.pack, args.index)
    stats, mismatches = reconcile(Library(args.index, fresh=True))
    print(json.dumps(stats, sort_keys=True, indent=2))
    if args.exceptions:
        with args.exceptions.open("x") as f:
            for item in mismatches:
                print(encode(item), file=f)
