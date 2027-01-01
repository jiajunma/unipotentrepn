"""Supplementary English statements for declarations outside Reader.

Each text describes a particular Lean command in its original context.
It supplies neither a written proof nor a new comparison with a paper.
"""
from __future__ import annotations

from collections import Counter
import re

import spans
from records import DATA, ROOT, encode, lines, read, require, sha


BASE = DATA / "statements"
HASH = re.compile("[0-9a-f]{64}")
SCOPES = {"public", "private", "instance", "generated"}


def fingerprint(name, digest, formula):
    """Identify the input independently of the author and the proposed wording."""
    return sha(encode([name, digest, formula]).encode())


def visibility(name, code):
    """Respect the source command even when an instance is local to its file."""
    if name.startswith("_private."):
        return "private"
    text = re.sub(r"^/--.*?-/", "", code, count=1, flags=re.S).lstrip()
    text = re.sub(r"^(?:@\[[^\]]*\]\s*)+", "", text)
    token = re.match(r"(?:(?:protected|private|noncomputable|nonrec|local|public|unsafe)\s+)*"
                     r"(theorem|lemma|instance)\b", text)
    if not token:
        return "generated"
    return "instance" if token[1] == "instance" else "public"


def eligible(commands, groups, current):
    """Select positioned theorem declarations outside Reader, excluding projections."""
    return {n for n in commands if n not in groups and current[n].kind == "theorem"
            and not current[n].projection}


def coverage(commands, groups, notes, current):
    """Distinguish separate theorems from named projections and compiler products."""
    expected = eligible(commands, groups, current)
    missing = sorted(expected - notes.keys())
    require(notes.keys() <= expected, "Unexpected supplementary statements")
    return dict(eligible=len(expected), missing=len(missing), first_missing=missing[:10])


def compare_types(notes, commands, path):
    """Compare a fresh Lean export by exact name, module and rendered proposition."""
    seen = set()
    for owner, n, header, _ in lines(path):
        require(n in notes and n not in seen, f"Unexpected or duplicate header for {n}")
        require(owner == commands[n].module and notes[n]["formula"] == header["formula"],
                f"Changed Lean proposition for {n}")
        seen.add(n)
    require(seen == notes.keys(), f"Missing {len(notes) - len(seen)} Lean propositions")
    return len(seen)


def validate(row, command, group):
    n = row["name"]
    require(command and command.name == n and command.kind == "theorem"
            and command.module.split(".")[1] == group, f"Unexpected owner for {n}")
    require(set(row) == {"name", "formula", "statement", "scope", "input", "translation",
                         "review"}, f"Unexpected description fields for {n}")
    require(row["scope"] in SCOPES and
            (row["scope"] == "private") == n.startswith("_private."), f"Invalid scope for {n}")
    require(isinstance(row["formula"], str) and row["formula"].strip()
            and row["input"] == fingerprint(n, command.digest, row["formula"]),
            f"Stale statement for {n}")
    require(isinstance(row["statement"], str) and row["statement"] == row["statement"].strip()
            and len(row["statement"]) >= 18 and len(re.findall(r"\b[a-zA-Z]+\b", row["statement"])) >= 3
            and "\n" not in row["statement"] and ":= by" not in row["statement"],
            f"Expected English text for {n}")
    for role in ("translation", "review"):
        trace = row[role]
        require(set(trace) == {"provider", "attempt", "digest"} and trace["provider"] == "kimi"
                and type(trace["attempt"]) is int and 1 <= trace["attempt"] <= 4
                and HASH.fullmatch(trace["digest"]), f"Invalid {role} record for {n}")
    require(row["translation"]["digest"] != row["review"]["digest"],
            f"Expected independent review of {n}")


def load(commands, groups, directory=BASE):
    manifest = read(directory / "index.json")
    files = {p.name: p for p in directory.glob("*.jsonl")}
    require(set(files) == set(manifest["files"]), "Missing or extra statement files")
    records = {}
    for name, p in sorted(files.items()):
        require(not p.is_symlink() and p.parent == directory and
                sha(p.read_bytes()) == manifest["files"][name], f"Damaged descriptions in {p}")
        for number, row in enumerate(lines(p), start=1):
            n = row["name"]
            require(n not in groups and n not in records, f"Duplicate written statement for {n}")
            validate(row, commands.get(n), p.stem)
            records[n] = dict(row, source=f"{p.relative_to(ROOT)}#L{number}")
    require(Counter(r["scope"] for r in records.values()) == manifest["counts"],
            "Unexpected statement counts")
    return records


def declarations(records, commands, ids, header):
    """Give each helper a stable address while respecting private and generated names."""
    last = None
    for n, b in commands.items():
        if n not in records:
            continue
        r = records[n]
        if last != b.module:
            text = spans.read_module(b.path())
            last = b.module
        code = b.extract(text)
        scope = r["scope"]
        require(scope == visibility(n, code), f"Changed visibility for {n}")
        reusable = scope == "public" and bool(b.batch)
        meta = dict(mode="reuse" if reusable else "source", issue=845, sources=[r["source"], b.link()],
                    scope=f"Statement of the {scope} declaration {n} in {b.module}.",
                    hypotheses=[], corrections=[], description=dict(
                        scope=scope, input=r["input"], formula=r["formula"],
                        translation=r["translation"], review=r["review"]),
                    review="Use the original Lean command with every section parameter. "
                           "This note describes the statement only. No separate written proof.")
        if b.batch:
            meta["evidence"] = b.batch
        i = ids[n]
        yield i, dict(id=i, kind="statement", statement=r["statement"], source=r["source"],
            stmt_deps=[], proof_deps=[], bmsz=meta, lean=dict(module=b.module, declaration=n,
                statement=header(code, b.kind), code=code, kind=b.kind, span=b.span))
