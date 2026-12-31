"""Common checks for SHEAF data and the BMSZ concordances (Python 3.9+)."""
from __future__ import annotations

import csv
import hashlib
import json
from pathlib import Path
import re
from typing import Iterable

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "sheaf"
PAPERS = ROOT / "lean/blueprint/papers"
NODE = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]{0,99}")
MODULE = re.compile(r"CombUnipotent(?:\.[A-Za-z_][A-Za-z_0-9]*)+")


def require(test, message):
    if not test:
        raise ValueError(message)


def unique(items, what="key"):
    out = {}
    for key, value in items:
        require(key not in out, f"Duplicate {what} {key!r}")
        out[key] = value
    return out


def decode(s):
    return json.loads(s, object_pairs_hook=unique)


def read(path):
    return decode(path.read_text(encoding="utf-8"))


def lines(path):
    with path.open(encoding="utf-8") as f:
        for i, line in enumerate(f, 1):
            try:
                yield decode(line)
            except ValueError as e:
                raise ValueError(f"{path}:{i}: {e}") from e


def rows(path):
    with path.open(encoding="utf-8", newline="") as f:
        tab = csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE)
        require(tab.fieldnames and len(tab.fieldnames) == len(set(tab.fieldnames)),
                f"Invalid columns in {path}")
        for row in tab:
            require(None not in row and None not in row.values(),
                    f"Wrong field count at {path}:{tab.line_num}")
            yield row


def table(name, key="id"):
    return unique(((r[key], r) for r in rows(PAPERS / f"{name}.tsv")), name)


def split(value):
    return [] if value == "-" else value.split(",")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(obj):
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"),
                      allow_nan=False)


def digest_rows(values: Iterable[str]):
    h = hashlib.sha256()
    for value in values:
        h.update(value.encode("utf-8") + b"\n")
    return h.hexdigest()


def write_lines(path, values):
    with path.open("x", encoding="utf-8") as f:
        for item in values:
            print(encode(item), file=f)


def safe_child(base, rel):
    p = Path(rel)
    require(not p.is_absolute() and ".." not in p.parts and bool(p.parts),
            f"Invalid relative path {rel!r}")
    result = base.resolve() / p
    require(result.resolve() == result, f"Symlink in {rel}")
    return result


def order(edges):
    """Dependencies before uses. Report missing and cyclic edges separately."""
    done, stack = {}, []
    def visit(key):
        if key in done:
            return
        if key not in edges:
            raise ValueError(f"Missing dependency {key} of {stack[-1]}")
        if key in stack:
            raise ValueError("Cycle " + " -> ".join(stack[stack.index(key):] + [key]))
        stack.append(key)
        for dep in edges[key]:
            visit(dep)
        stack.pop()
        done[key] = None
    for key in edges:
        visit(key)
    return list(done)
