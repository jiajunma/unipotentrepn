#!/usr/bin/env python3
"""Build or check the one-to-one index of unfinished paper results."""

import argparse
import csv
from pathlib import Path

PAPERS = Path(__file__).resolve().parents[1] / "lean/blueprint/papers"
OUTPUT = PAPERS / "proof-tasks.md"
RESULTS = {"Theorem", "Proposition", "Lemma", "Corollary"}
FINISHED = {"P", "E"}
# Two applications were already tracked as individual proof tasks.
REUSE = {"A-8.2": "ACV", "A-10.6": "DB"}


def table(name, key):
    with (PAPERS / (name + ".tsv")).open(encoding="utf8") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    index = {row[key]: row for row in rows}
    if len(index) != len(rows):
        raise ValueError(f"Duplicate {key} in {name}")
    return index


def proof_code(identifier):
    return REUSE.get(identifier, "RP" + identifier.replace("-", "").replace(".", "N"))


def render():
    headings = table("headings", "id")
    entries = table("entries", "id")
    work = table("work", "work")
    if list(headings) != list(entries):
        raise ValueError("The concordance and the two source tables disagree")
    groups = {"Counting v4": [], "JAMS": [], "Additional Counting comparisons": []}
    used = {}
    totals = {"A": 0, "C": 0}
    for line, (key, entry) in enumerate(entries.items(), 2):
        paper = key[0]
        heading = headings[key]
        status = entry["state"]
        if heading["kind"] in RESULTS:
            totals[paper] += 1
            if status in FINISHED:
                continue
            group = "Counting v4" if paper == "C" else "JAMS"
        elif paper == "C" and status not in FINISHED | {"D", "R"}:
            group = "Additional Counting comparisons"
        else:
            continue
        code = proof_code(key)
        if code not in work:
            raise ValueError(f"Missing individual task for {key}")
        row = work[code]
        number = int(row["issue"])
        if number in used:
            raise ValueError(f"{key} and {used[number]} share issue {number}")
        used[number] = key
        if code.startswith("RP") and key != "A-9.5":
            title = "Counting v4" if paper == "C" else "JAMS"
            expected = f"{title} {heading['kind']} {key[2:]} — {entry['title']}"
            if row["title"] != expected:
                raise ValueError(f"Check the source title and the task for {key}")
        if entry["work"] not in work:
            raise ValueError(f"Missing parent row for {key}")
        link = f"[#{number}](https://github.com/jiajunma/unipotentrepn/issues/{number})"
        source = f"[{key}](entries.tsv#L{line})"
        groups[group].append(
            f"| {source} | {heading['kind']} | {entry['title']} | {status} | {entry['revision']} | {link} |"
        )
    lines = [
        "# Individual proof tasks",
        "",
        "Each row links the paper statement to its entry in the [concordance](entries.tsv) "
        "and to the issue for its full corrected range. The [work table](work.tsv) "
        "lists direct prerequisites. The paper-level checklists remain in place.",
        "",
        f"Counting has **{len(groups['Counting v4'])} of {totals['C']} results** outstanding. "
        f"JAMS has **{len(groups['JAMS'])} of {totals['A']}**. "
        "These totals follow the [scope and status codes](README.md#reading-the-evidence). "
        "A result leaves this list only at P or E in its recorded scope. "
        "Read the evidence and inspect hypotheses before applying it.",
        "",
        "The final table covers additional unresolved comparisons in remarks, definitions, "
        "an example and an explicit hypothesis. C-4.22 concerns the existence needed in "
        "C-4.24. C-4.23 itself assumes weak duality. The unrestricted conjecture C-4.14 "
        "is outside this count.",
        "",
        "See the [corrections](README.md#correction-index) and the "
        "[direct proof of JAMS 9.5](ac/induction-proof.md). "
        "Counting 9.5 concerns irreducibility and packet membership. "
        "The distributional assertion in C-7.5 has its own proof obligation.",
    ]
    for label, rows in groups.items():
        lines.extend([
            "",
            "## " + label,
            "",
            "| Source | Kind | Statement | Status | Correction | Issue |",
            "|---|---|---|---|---|---|",
            *rows,
        ])
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the Markdown index")
    args = parser.parse_args()
    body = render()
    if args.write:
        OUTPUT.write_text(body, encoding="utf8")
    elif OUTPUT.read_text(encoding="utf8") != body:
        raise SystemExit("Stale proof tasks. Review the changed rows and rerun with --write.")
    print(f"Checked {body.count('](entries.tsv#L')} distinct issues.")


if __name__ == "__main__":
    main()
