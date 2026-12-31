#!/usr/bin/env python3
"""Check the selected written proof of JAMS Theorem 2.1 and export a reading copy.

The two prerequisite graphs index different objects. A reachability check
cannot prove that a statement is true or that it has no unstated premises.
Run from a checkout with python3 tools/jams21.py [--output /path/to/new-dir].
"""

import argparse
import json
import re
import shutil
from pathlib import Path

import ac_index
import written_proofs

SRC = ac_index.PAPERS.parent / "src"
ATLAS = "https://bmsz-proof-atlas-95.hoxide.chatgpt.site/"
KEY = "A-2.1"

# Order for the reader. Keep the original printed chapter and section numbers.
# Check the final numbered formula as well as the boundaries of each extract.
ROUTE = {
    "unitarity": "U1",
    "finitepair": "JP7",
    "hilbert": "UH4",
    "rankclosure": "NR9",
    "linearform": "LF5",
    "unitarylift": "UT12",
    "unitarycount": "UC10",
    "tailtests": "PT6",
    "polyhowe": "JH4",
    "spherical": "XI9",
    "paintednorm": "PI10",
    "scalarimage": "RI11",
    "rallisbound": "RB16",
    "paintedcycle": "DC5",
    "goodcount": "GE5",
    "planes": "P6",
    "mixedbound": "MF8",
    "separation": "S6",
    "mixedspan": "MS5",
    "givenform": "UF9",
}
END = {
    "unitarity": r"\paragraph{Separate application.}",
    "hilbert": r"\section{Evaluating a Hilbert intertwiner on a flag}",
    "planes": "By FO4 and FL5 each datum recovers at most one pair simple.",
    "separation": r"\section{When the class basis is the simple basis}",
}
# These numbers also occur in prose references throughout the argument.
NUMBERS = (8, 43, 28, 41, 34, 35, 36, 40, 29, 44, 31, 42, 39, 32, 33, 3, 37, 6, 38, 30)
START = {"separation": r"\section{Traces on a separated real axis}"}
CITE = re.compile(r"\\href\{" + re.escape(ATLAS) + r"\\#([^}]+)\}")
TAG = re.compile(r"\\tag\{([^}]+)\}")


def split_once(text, marker):
    if text.count(marker) != 1:
        raise ValueError(f"Expected one excerpt boundary {marker!r}")
    return text.split(marker)


def extract(name, raw):
    prefix, start = "", 1
    if name in END:
        raw = split_once(raw, END[name])[0]
    if name in START:
        before, after = split_once(raw, START[name])
        start = before.count("\n") + 1
        header = re.match(r"\\chapter\{[^}]+\}\s*\\label\{[^}]+\}", before)
        if not header:
            raise ValueError(f"Missing chapter title or label in {name}")
        previous = before.count(r"\section{")
        prefix = header[0] + "\n" + rf"\setcounter{{section}}{{{previous}}}" + "\n"
        raw = START[name] + after
    body = raw.rstrip() + "\n"
    tags = TAG.findall(body)
    if not tags or tags[-1] != ROUTE[name]:
        raise ValueError(f"Check the last equation of {name}, expected {ROUTE[name]}")
    return prefix + body, start, start + body.count("\n") - 1


def collect_chapters():
    ordered = re.findall(r"^\\input\{chapters/written_(\w+)\}", (SRC / "content.tex").read_text(), re.M)
    found, tagged = {}, set()
    for number, name in enumerate(ordered, 1):
        raw = (SRC / "chapters" / f"written_{name}.tex").read_text()
        if KEY in re.search("^% Paper entries: (.+)$", raw, re.M)[1].split():
            tagged.add(name)
        if name in ROUTE:
            body, first, last = extract(name, raw)
            if name in found:
                raise ValueError(f"Duplicate chapter {name}")
            links = list(dict.fromkeys(CITE.findall(body)))
            if body.count(ATLAS) != len(CITE.findall(body)):
                raise ValueError(f"Unrecognized proof link in {name}")
            found[name] = dict(
                number=number, title=re.search(r"\\chapter\{([^}]+)\}", body)[1],
                first=first, last=last, links=links, tags=TAG.findall(body), tex=body,
            )
    # The relative two-plane calculation has a separate tag for the reduction.
    if tagged | {"planes"} != set(ROUTE):
        raise ValueError(f"Review the route for {sorted((tagged | {'planes'}) ^ set(ROUTE))}")
    if tuple(found[name]["number"] for name in ROUTE) != NUMBERS:
        raise ValueError("Chapter numbering changed, check references in the written proof")
    return {name: found[name] for name in ROUTE}


def ancestors(index, roots):
    pending, used = list(roots), set()
    while pending:
        k = pending.pop()
        if k in used:
            continue
        used.add(k)
        if k not in index:
            raise ValueError(f"Missing proof reference {k}")
        pending.extend(ac_index.needs(index[k]))
    return {k: entry for k, entry in index.items() if k in used}


def audit(chapters, steps, labels):
    cited = {key for chapter in chapters.values() for key in chapter["links"]}
    unknown = cited - steps.keys() - labels.keys()
    if unknown:
        raise ValueError(f"Unresolved reader links {sorted(unknown)}")
    companion = ancestors(steps, cited & steps.keys())
    tagged = {row["step"] for row in ac_index.select(steps, [KEY], "all")}
    if companion.keys() != tagged:
        raise ValueError(
            f"Compare the {KEY} tag and the chapter links. "
            f"Only tagged {sorted(tagged - companion.keys())}. "
            f"Only linked {sorted(companion.keys() - tagged)}."
        )
    # In particular, do not silently add a smooth classification or a
    # comparison of arbitrary globalizations. Check the pair route itself.
    excluded = set("AS1 AS2 AS3 AS4 AS5 AS6 HC3 HC4 OS3 LR2 RL2 RL3 UJ3 UB1 UB3 FS3 OD3".split())
    if excluded & companion.keys():
        raise ValueError(f"Review use of smooth classes in {sorted(excluded & companion.keys())}")
    local = ancestors(labels, cited & labels.keys())
    print(f"{len(chapters)} chapters or extracts, {len(cited)} distinct reader links")
    for title, graph in (("Companion", companion), ("Local blueprint", local)):
        edges = sum(len(ac_index.needs(row)) for row in graph.values())
        print(f"{title} has {len(cited & graph.keys())} directly linked, "
              f"{len(graph)} with prerequisites, {edges} declared edges")
    print(f"{len({row['proof'] for row in companion.values()})} companion sections")
    return companion, local


def label_declarations(local, required):
    """Resolve the names in each directly cited statement, without its proof."""
    by_file = {}
    for key in required:
        row = local[key]
        by_file.setdefault(row["name"], {})[row["line"]] = key
    names = {}
    statement = re.compile(
        r"\\begin\{(definition|theorem|lemma|corollary|proposition)\}(.*?)\\end\{\1\}", re.S
    )
    for name, lines in by_file.items():
        text = (SRC / "chapters" / (name + ".tex")).read_text(encoding="utf-8")
        text = re.sub(r"(?<!\\)%[^\n]*", "", text)
        for match in statement.finditer(text):
            key = lines.get(text.count("\n", 0, match.start()) + 1)
            if key is None:
                continue
            if key not in re.findall(r"\\label\{([^}]+)\}", match[2]):
                raise ValueError(f"Stale statement location for {key}")
            names[key] = {
                token.strip() for block in re.findall(r"\\lean\{([^}]+)\}", match[2])
                for token in block.split(",") if token.strip()
            }
    if names.keys() != required:
        raise ValueError(f"Missing Lean references in {sorted(required - names.keys())}")
    return names


def check_calls(chapters, local, rows):
    """One selection for each (written chapter, directly linked local label)."""
    required = set()
    places = {}
    for record in chapters.values():
        n = str(record["number"])
        body = record["tex"]
        offset = re.search(r"\\setcounter\{section\}\{(\d+)\}", body)
        first = 1 + (int(offset[1]) if offset else 0)
        places[n] = set(record["tags"])
        places[n].update(f"{n}.{i}" for i in range(first, first + body.count(r"\section{")))
        required.update((n, key) for key in record["links"] if key in local)
    names = label_declarations(local, {key for _, key in required})
    calls = {}
    selected = set()
    for line, row in enumerate(rows, 2):
        if set(row) != {"chapter", "place", "label", "declarations", "use"} or not all(
            v and v.strip() for v in row.values()
        ):
            raise ValueError(f"Malformed row in jams21-calls.tsv at line {line}")
        n, label = row["chapter"], row["label"]
        key = n, label
        if key not in required:
            raise ValueError(f"Unexpected or repeated selection for {key}")
        if row["place"] not in places[n]:
            raise ValueError(f"Missing application {row['place']} in chapter {n}")
        picked = row["declarations"].split()
        missing = set(picked) - names[label]
        if missing or len(set(picked)) != len(picked):
            raise ValueError(f"Check the declaration selection for {key}, unknown {sorted(missing)}")
        calls.setdefault(n, []).append(dict(row, declarations=picked))
        selected.update(picked)
        required.remove(key)
    if required:
        raise ValueError(f"Missing selections for {sorted(required)}")
    print(f"Lean references in {sum(map(len, calls.values()))} chapter and label pairs, "
          f"{len(selected)} distinct declarations")
    return calls


def lean_index(chapters, local):
    """The replay ledger locates historical evidence. It is not a fresh check."""
    calls = check_calls(chapters, local, ac_index.rows(ac_index.PAPERS / "jams21-calls.tsv"))
    history = {name: [] for rows in calls.values() for row in rows for name in row["declarations"]}
    for rec in ac_index.rows(ac_index.PAPERS / "replays.tsv"):
        name = rec["declaration"]
        if name in history:
            history[name].append(dict(batch=rec["batch"], module=rec["module"], kind=rec["kind"]))
    print(f"Historical replay records for {sum(map(bool, history.values()))} selected names")
    return dict(calls=calls, history=history)


def export(folder, chapters, companion, local, lean=None):
    folder.mkdir(parents=True, exist_ok=False)
    shutil.copytree(SRC / "macros", folder / "macros")
    header = (SRC / "print.tex").read_text().split(r"\title{", 1)[0]
    title = r"""
\hypersetup{colorlinks=true,linkcolor=blue,urlcolor=blue,
  pdftitle={Unitarity in Table 2.1},pdfauthor={BMSZ proof project}}
\title{Unitarity in Table 2.1\\[6pt]\large A written proof for JAMS Theorem 2.1}
\author{Blueprint for Construction and unitarity\\[5pt]
\small Following the paper of Barbasch, Ma, Sun and Zhu}
\date{Working text for mathematical review}
\begin{document}
\hypersetup{pageanchor=false}
\maketitle
\hypersetup{pageanchor=true}
\section*{Reading this proof}
Chapter 8 states the result and gives the argument for each group.
Chapter 43 extracts a simple pair quotient from the given action
and gives the exact smaller ranges left by the Lean reductions.
Chapter 28 constructs the unitary action used throughout.
For a general linear group turn to chapter 34. For either unitary
group read chapters 35 and 36. The remaining six groups use the
calculation at good parity followed by the mixed bound and the
positive span. Chapter 30 proves the assertion on the original
space in (2.2).

The chapters retain their numbers from the full written blueprint.
Only the parts of chapters 3, 6, 8 and 28 needed here are included.
Links in the text lead to the local arguments. The
\href{ATLASjams21.html}{proof reader} separates these from the
formal status of \href{ATLAS\#A-2.1}{Theorem 2.1}.
The \href{https://doi.org/10.1090/jams/1082}{published article}
fixes the numbering. We use its
\href{https://github.com/jiajunma/unipotentrepn/blob/main/papers/BMSZ_JAMS_correction.tex}{corrections}.
\tableofcontents
""".replace("ATLAS", ATLAS)
    parts = [header, title]
    for record in chapters.values():
        parts.append(r"\setcounter{chapter}{" + str(record["number"] - 1) + "}\n")
        parts.append(record["tex"].replace(ATLAS + r"\#", ATLAS + r"jams21.html\#"))
    parts.append("\\end{document}\n")
    (folder / "jams21.tex").write_text("".join(parts))
    payload = dict(chapters=chapters, companion=companion, labels=local, lean=lean)
    (folder / "jams21.json").write_text(json.dumps(payload, ensure_ascii=False))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Create a new directory for TeX and the route index")
    args = parser.parse_args()
    chapters = collect_chapters()
    companion, local = audit(chapters, ac_index.load(), written_proofs.labels())
    lean = lean_index(chapters, local)
    if args.output is not None:
        export(args.output, chapters, companion, local, lean)


if __name__ == "__main__":
    main()
