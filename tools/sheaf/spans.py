"""Resolve the project names to exact Lean source and replay evidence."""
from __future__ import annotations

import argparse
import gzip
import json
from pathlib import Path
from typing import NamedTuple

import evidence
import library
import passages
from records import DATA, MODULE, ROOT, encode, lines, read, require, safe_child, sha, unique

BASE = DATA / "dag"
FILE = "bindings.jsonl.gz"
INDEX = "bindings.json"


class Binding(NamedTuple):
    module: str
    name: str
    kind: str
    batch: str | None
    span: list
    digest: str

    def path(self):
        return "lean/" + self.module.replace(".", "/") + ".lean"

    def link(self):
        return f"{self.path()}#L{self.span[4]}"

    def extract(self, text):
        """Full originating command or field, as delimited by Lean, including the proof."""
        a, x, b, y, i, u, j, v = self.span
        require(1 <= a <= b <= len(text) and (a, x) < (b, y)
                and 0 <= x <= len(text[a - 1]) and 0 <= y <= len(text[b - 1])
                and 1 <= i <= j <= len(text) and (i, u) <= (j, v)
                and 0 <= u <= len(text[i - 1]) and 0 <= v <= len(text[j - 1]),
                f"Invalid Lean range for {self.name}")
        result = excerpt(text, self.span)
        require(result.strip() and sha(result.encode()) == self.digest, f"Stale code for {self.name}")
        return result


def excerpt(text, span):
    a, x, b, y = span[:4]
    if a == b:
        return text[a - 1][x:y]
    return "\n".join([text[a - 1][x:], *text[a:b - 1], text[b - 1][:y]])


def read_module(path, root=ROOT):
    return safe_child(root, path).read_text(encoding="utf-8").split("\n")


def reviewed(lib, names, history):
    """Check the latest identity for each name against the complete import closure."""
    latest = {}
    for row in library.replay_rows():
        if row["declaration"] in names and lib.status(row) == "same identity":
            latest[row["declaration"]] = row
    missing = names - latest.keys()
    require(not missing, f"{len(missing)} missing replay identities, including {sorted(missing)[:3]}")
    result = evidence.review(lib, latest.values(), history=history)
    failures = [(r["declaration"], r["batch"], r["comparison"])
                for r in result if r["comparison"] != "matching inputs"]
    require(not failures, f"{len(failures)} stale replays, including {failures[:3]}")
    return {r["declaration"]: r["batch"] for r in result}


def source_spans(raw, lib, batches):
    table = unique(((n, (m, p)) for m, n, p in lines(raw)), "Lean range")
    missing = batches.keys() - table.keys()
    require(not missing, f"Missing Lean positions {sorted(missing)[:3]}")
    owner = None
    for n in sorted(table, key=lambda key: (table[key][0], key)):
        m, p = table[n]
        d = lib.current[n]
        require(m == d.owner == d.module and d.line == p[4],
                f"Ambiguous or inconsistent source for {n}")
        if m != owner:
            text = read_module(d.path())
            owner = m
        # A field selection alone can contain just its name. For projections and
        # constructors use the enclosing command, retaining the member selection.
        parent = d.projection or (n.rpartition(".")[0] if d.kind == "constructor" else None)
        if parent in table and table[parent][0] == m:
            enclosing = table[parent][1]
            if enclosing[:2] <= p[4:6] and p[6:8] <= enclosing[2:4]:
                p = enclosing[:4] + p[4:]
        code = excerpt(text, p)
        item = Binding(m, n, d.kind, batches.get(n), p, sha(code.encode()))
        require(item.extract(text) == code, f"Unexpected source for {n}")
        yield item


def pack(raw, directory, history):
    """Write a deterministic sidecar. Source code stays in the pinned Lean library."""
    lib = library.Library(fresh=True)
    names = {n for p in passages.blueprint().values() for n in p["declarations"]}
    require(lib.reader.keys() <= names and len(names) == lib.meta["reader_names"] + len(lib.reader),
            "Reader coverage has changed")
    checked = {r["declaration"] for r in library.replay_rows()
               if lib.status(r) == "same identity"}
    require(names - lib.reader.keys() <= checked, "Reader declaration without replay")
    batches = reviewed(lib, checked, history)
    count = 0
    directory.mkdir(exist_ok=True, parents=True)
    output = directory / FILE
    with output.open("xb") as f, gzip.GzipFile(fileobj=f, filename="", mode="wb", mtime=0) as z:
        for item in source_spans(raw, lib, batches):
            count += 1
            z.write((encode(item) + "\n").encode())
    meta = dict(ranges=count, declarations=len(batches), batches=sorted(set(batches.values())),
                sha256=sha(output.read_bytes()), inventory=lib.meta["sha256"],
                fingerprint=lib.meta["fingerprint"], exporter=sha(Path(__file__).with_name(
                    "Ranges.lean").read_bytes()))
    with (directory / INDEX).open("x", encoding="utf-8") as f:
        print(json.dumps(meta, ensure_ascii=False, sort_keys=True, indent=2), file=f)
    return meta


def load(directory=BASE):
    meta = read(directory / INDEX)
    path = directory / FILE
    lib = read(library.INDEX / "index.json")
    require(meta["inventory"] == lib["sha256"] and meta["fingerprint"] == lib["fingerprint"]
            and meta["exporter"] == sha(Path(__file__).with_name("Ranges.lean").read_bytes())
            and meta["sha256"] == sha(path.read_bytes()), "Stale SHEAF binding index")
    with gzip.open(path, "rt", encoding="utf-8") as f:
        records = (Binding(*json.loads(s)) for s in f)
        bindings = unique(((d.name, d) for d in records), "SHEAF binding")
    require(len(bindings) == meta["ranges"]
            and sum(bool(b.batch) for b in bindings.values()) == meta["declarations"] >= lib["reader_names"]
            and all(MODULE.fullmatch(b.module) and b.kind in library.KINDS for b in bindings.values())
            and sorted({b.batch for b in bindings.values() if b.batch}) == meta["batches"],
            "Incomplete SHEAF binding index")
    return bindings, lib["mathlib"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ranges", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--history", type=Path, default=ROOT)
    args = parser.parse_args()
    print(encode(pack(args.ranges, args.directory, args.history)))
