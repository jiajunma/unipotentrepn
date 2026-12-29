#!/usr/bin/env python3
"""Check and query the *mathematical* index of the associated-cycle companion.

This reads local Markdown and TSV only. Paper status and Lean dependencies have
their own indices in lean/blueprint/papers. See ac/guide.md for the conventions.
"""

import argparse
import csv
import re
from collections import Counter
from pathlib import Path

PAPERS = Path(__file__).resolve().parents[1] / "lean" / "blueprint" / "papers"
KINDS = {"proof", "definition", "check", "alternate", "reduction", "induction"}
COLUMNS = ["step", "proof", "needs", "issues", "paper", "kind", "output"]


def rows(path):
    with path.open(encoding="utf-8", newline="") as source:
        yield from csv.DictReader(source, delimiter="\t", quoting=csv.QUOTE_NONE)


def headings(ac):
    result = {}
    for path in sorted(ac.glob("*.md")):
        for title in re.findall(r"^## +(.+)$", path.read_text(encoding="utf-8"), re.M):
            match = re.match(r"([A-Z]+[1-9][0-9]*)\. ", title)
            if match:
                key = match[1]
                if key in result:
                    raise ValueError(f"Duplicate section {key} in {path}")
                anchor = re.sub(r"[^\w -]", "", title.lower()).replace(" ", "-")
                result[key] = f"{path.name}#{anchor}"
    return result


def needs(row):
    return [] if row["needs"] == "-" else row["needs"].split(",")


def order(index):
    """List dependencies before uses. Report an actual cycle if one is found."""
    visiting, complete = [], {}

    def visit(step):
        if step in complete:
            return
        if step in visiting:
            cycle = visiting[visiting.index(step):] + [step]
            raise ValueError("Circular dependency " + " -> ".join(cycle))
        if step not in index:
            raise ValueError(f"Unknown prerequisite {step} of {visiting[-1]}")
        visiting.append(step)
        for requirement in needs(index[step]):
            visit(requirement)
        visiting.pop()
        complete[step] = index[step]

    for step in index:
        visit(step)
    return complete


def load(papers=PAPERS):
    ac = papers / "ac"
    links = headings(ac)
    registry = {
        "paper": {row["id"] for row in rows(papers / "entries.tsv")},
        "issues": {row["issue"] for row in rows(papers / "work.tsv")},
    }
    index = {}
    for number, row in enumerate(rows(ac / "nodes.tsv"), 2):
        if list(row) != COLUMNS or not all(row.values()):
            raise ValueError(f"Malformed nodes.tsv record on line {number}")
        step = row["step"]
        base = step.rstrip("abcdefghijklmnopqrstuvwxyz")
        if step in index or row["kind"] not in KINDS:
            raise ValueError(f"Duplicate step or unknown kind on line {number}")
        if links.get(base) != row["proof"]:
            raise ValueError(f"Check the section link for {step}. Expected {links.get(base)}")
        for field in ("needs", "issues", "paper"):
            values = row[field].split(",")
            if len(values) != len(set(values)):
                raise ValueError(f"Repeated {field} for {step}")
            if field in registry:
                unknown = set(values) - registry[field]
                if unknown:
                    raise ValueError(f"Unknown {field} for {step} {sorted(unknown)}")
        index[step] = row
    missing = set(links) - set(index)
    if missing:
        raise ValueError(f"Unindexed sections {sorted(missing)}")
    return order(index)


def select(index, targets, mode):
    roots = set()
    for key in targets:
        if key in index:
            roots.add(key)
            continue
        field = "issues" if key.isdigit() else "paper"
        matches = {step for step, row in index.items() if key in row[field].split(",")}
        if not matches:
            raise ValueError(f"No step, paper tag or issue matches {key}")
        roots.update(matches)
    keep = roots.copy()
    if mode == "uses":
        for step, row in index.items():
            if keep.intersection(needs(row)):
                keep.add(step)
    elif mode == "direct":
        for step in roots:
            keep.update(needs(index[step]))
    elif mode == "all":
        for step in reversed(index):
            if step in keep:
                keep.update(needs(index[step]))
    return [row for step, row in index.items() if step in keep]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("keys", nargs="*", help="steps, paper tags or issue numbers")
    group = parser.add_mutually_exclusive_group()
    for flag, description in (
        ("direct", "include only immediate requirements"),
        ("uses", "include downstream uses instead of requirements"),
        ("only", "show only the matching steps"),
    ):
        group.add_argument("--" + flag, action="store_const", const=flag,
                           dest="mode", help=description)
    parser.add_argument("--ids", action="store_true", help="print just the step names")
    args = parser.parse_args()
    try:
        index = load()
        if not args.keys:
            sections = len({row["proof"] for row in index.values()})
            edges = sum(len(needs(row)) for row in index.values())
            print(f"Checked {len(index)} steps, {sections} sections and {edges} edges.")
            print(dict(Counter(row["kind"] for row in index.values())))
            return
        result = select(index, args.keys, args.mode or "all")
    except (OSError, ValueError) as error:
        parser.error(str(error))
    if args.ids:
        print(" ".join(row["step"] for row in result))
        return
    for row in result:
        print("{step}  {output}\n    {proof}  <- {needs}  [#{issues}]".format(**row))


if __name__ == "__main__":
    main()
