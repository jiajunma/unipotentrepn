"""Read the natural-language statements, proofs and citations at their original locations."""
from __future__ import annotations

import re

from records import PAPERS, ROOT, order, require


SRC = PAPERS.parent / "src"
CHAPTER = SRC / "chapters"
ENV = re.compile(r"\\begin\{(definition|theorem|lemma|corollary|proposition)\}(.*?)\\end\{\1\}", re.S)
PROOF = re.compile(r"\s*\\begin\{proof\}(.*?)\\end\{proof\}", re.S)
MACHINE = re.compile(r"(?m)^[ \t]*\\(?:(?:lean|uses|label)\{[^}]*\}|leanok)[ \t]*$")


def fields(body, command):
    entries = (n.strip() for block in re.findall(r"\\" + command + r"\{([^}]+)\}", body)
               for n in block.split(",") if n.strip())
    return list(dict.fromkeys(entries))


def prosetext(body):
    return re.sub(r"\n(?:[ \t]*\n)+", "\n\n", MACHINE.sub("", body)).strip()


def blueprint():
    """Keep statement dependencies and proof uses separate, including overlap."""
    records = {}
    chapters = re.findall(r"^\\input\{chapters/([^}]+)\}", (SRC / "content.tex").read_text(), re.M)
    require(sorted(chapters) == sorted(p.stem for p in CHAPTER.glob("*.tex")),
            "Chapter list and files differ")
    for name in chapters:
        path = CHAPTER / (name + ".tex")
        chapter = re.sub(r"(?<!\\)%[^\n]*", "", path.read_text())
        for m in ENV.finditer(chapter):
            kind, stmt = m.groups()
            labels = fields(stmt, "label")
            candidates = [k for k in labels if k.startswith(("def:", "lem:", "prop:", "thm:", "cor:"))]
            require(len(candidates or labels) == 1, f"Ambiguous labels {name} {labels}")
            key = (candidates or labels)[0]
            require(key not in records, f"Duplicate label {key}")
            proof = ""
            if kind != "definition":
                match = PROOF.match(chapter, m.end())
                require(match and re.search(r"(?m)^\s*\\leanok\s*$", match[1]),
                        f"Missing checked proof after {key}")
                proof = match[1]
            line = chapter.count("\n", 0, m.start()) + 1
            declarations = fields(stmt, "lean")
            require(declarations and re.search(r"(?m)^\s*\\leanok\s*$", stmt),
                    f"Missing checked statement for {key}")
            records[key] = dict(id=key, kind=kind, name=name, line=line,
                                source=f"{path.relative_to(ROOT)}#L{line}",
                                statement=prosetext(stmt), written_proof=prosetext(proof),
                                stmt_deps=fields(stmt, "uses"), proof_deps=fields(proof, "uses"),
                                declarations=declarations)
    order({k: d["stmt_deps"] + d["proof_deps"] for k, d in records.items()})
    return records


def select(record, ref):
    """A selector chooses a unique suffix. A bare label retains the entire group."""
    key, at, selector = ref.partition("@")
    require(key == record["id"], f"Wrong label for {ref}")
    if not at:
        return record["declarations"]
    matches = [v for v in record["declarations"] if v == selector or v.endswith("." + selector)]
    require(len(matches) == 1, f"Unresolved or ambiguous {ref}: {matches}")
    return matches
