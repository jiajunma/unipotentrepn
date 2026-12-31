"""SHEAF source graph for the companion and graded comparisons."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import re

from records import (DATA, PAPERS, encode, lines, order, read, require, rows, safe_child,
                     sha, split, table, unique)

SOURCE = DATA / "sources/cycles.jsonl"
COMPANION = PAPERS / "ac/nodes.tsv"
COMPARISONS = PAPERS / "ac_steps.tsv"
KINDS = {"proof", "definition", "check", "alternate", "reduction", "induction"}


def convert(row):
    """Preserve the location and incoming edges. Their statement/proof split needs review."""
    comparison = "requires" in row
    obj = dict(id=row["step"], route="comparison" if comparison else row["kind"],
               source=row["proof"] if comparison else "ac/" + row["proof"],
               needs=split(row["requires"] if comparison else row["needs"]),
               papers=split(row["paper"]), issues=list(map(int, split(row["issues"]))),
               scope=row["scope"] if comparison else row["output"])
    if comparison:
        obj.update(status=row["status"], declarations=split(row["lean"]))
    return obj


def render(items):
    """Generate both compatibility tables in original source order."""
    a = ["step\tproof\tneeds\tissues\tpaper\tkind\toutput"]
    b = ["step\tpaper\trequires\tissues\tstatus\tlean\tproof\tscope"]

    def join(values):
        return ",".join(map(str, values)) or "-"

    for k, d in items.items():
        needs, issues, paper = map(join, (d["needs"], d["issues"], d["papers"]))
        if d["route"] == "comparison":
            b.append("\t".join([k, paper, needs, issues, d["status"], join(d["declarations"]),
                                d["source"], d["scope"]]))
        else:
            require(d["source"].startswith("ac/"), f"Wrong companion source {k}")
            a.append("\t".join([k, d["source"][3:], needs, issues, paper, d["route"], d["scope"]]))
    return {COMPANION: "\n".join(a) + "\n", COMPARISONS: "\n".join(b) + "\n"}


def sections(items):
    """Read each actual Markdown section once, including the full proof and subheadings."""
    result = {}
    for rel in sorted({r["source"].split("#")[0] for r in items.values()}):
        path = safe_child(PAPERS, rel)
        chapter = path.read_text()
        marker = "###" if rel == "AC.md" else "##"
        headers = list(re.finditer(r"^#{1," + str(len(marker)) + r"} +(.+)$", chapter, re.M))
        for j, match in enumerate(headers):
            if not match[0].startswith(marker + " "):
                continue
            end = headers[j+1].start() if j+1 < len(headers) else len(chapter)
            anchor = re.sub(r"[^\w -]", "", match[1].lower()).replace(" ", "-")
            key = rel + "#" + anchor
            require(key not in result, f"Ambiguous source {key}")
            body = chapter[match.start():end]
            result[key] = dict(path="lean/blueprint/papers/" + key,
                               line=chapter.count("\n", 0, match.start()) + 1,
                               text=body, sha256=sha(body.encode()))
    return result


def load(*, write=False):
    items = unique(((d["id"], d) for d in lines(SOURCE)), "cycle step")
    tags = set(table("headings"))
    tasks = {int(r["issue"]) for r in rows(PAPERS / "work.tsv")}
    docs = sections(items)
    for i, d in items.items():
        require(d["route"] in KINDS | {"comparison"} and d["source"] in docs and
                d["scope"].strip() and "\n" not in d["scope"] and "\t" not in d["scope"],
                f"Missing scope or section for {i}")
        require(d["papers"] and set(d["papers"]) <= tags and d["issues"]
                and set(d["issues"]) <= tasks, f"Unknown work or paper for {i}")
        for key in ("needs", "issues", "papers"):
            require(len(d[key]) == len(set(d[key])), f"Duplicate {key} at {i}")
    order({k: d["needs"] for k, d in items.items()})
    for path, expected in render(items).items():
        if write:
            path.write_text(expected)
        require(path.read_text() == expected, f"Regenerate {path.name} with cycles.py --write")
        for row in rows(path):
            require(convert(row) == items[row["step"]], f"Lossy export for {row['step']}")
    return items, docs


def origin(record, items):
    """C-9.4 (I1) and the insertion step I1 occur in different documents."""
    src, name = record["source"], record["id"]
    if "C-9.4" in src:
        require("written_induction.tex" in src, f"Ambiguous Counting source for {name}")
        return ["C-9.4"]
    if name in items:
        return [name]
    links = {m for m in re.findall(r"\b[A-Z]+[0-9]+[a-z]*\b", src) if m in items}
    require(links, f"Unmapped historical ID {name}")
    return sorted(links)


def history(items):
    readers = defaultdict(list)
    archived = unique(((r["id"], r) for r in lines(DATA / "migration/imported.jsonl")),
                      "historical ID")
    for name, record in archived.items():
        for i in origin(record, items):
            readers[i].append(name)
    return archived, readers


def readings(items):
    """Exact source citations only. Leave composite or informal citations for review."""
    cited = defaultdict(list)
    other = []
    for path in sorted((DATA / "dag/nodes").glob("*.json")):
        d = read(path)
        source = d["source"]
        if not source.startswith("AC companion "):
            continue
        info = source.removeprefix("AC companion ")
        section, sep, step = info.rpartition(", ")
        if info in items:
            cited[info].append(d["id"])
        elif sep and step in items and section == items[step]["source"].removeprefix("ac/"):
            cited[step].append(d["id"])
        else:
            other.append(d["id"])
    return cited, other


def gaps(record):
    """Surface missing detail without adding empty elementary justifications."""
    needs = []
    if record["kind"] == "statement" and not record.get("proof"):
        needs.append("written proof")
    for j, step in enumerate(record.get("proof", []), 1):
        if not step.get("text", "").strip() or bool(step.get("uses")) == bool(step.get("elementary")):
            needs.append(f"step {j}")
    if not record.get("lean"):
        needs.append("published declaration")
    return needs


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true", help="Regenerate the two TSV views")
    p.add_argument("id", nargs="?")
    args = p.parse_args()
    graph, docs = load(write=args.write)
    old, reader = history(graph)
    cited, other = readings(graph)
    if args.id:
        d = graph[args.id]
        print(encode(d))
        print(encode(dict(section=docs[d["source"]]["path"],
                          sha256=docs[d["source"]]["sha256"],
                          cited_by=cited[args.id])))
        print(docs[d["source"]]["text"])
        for name in reader[args.id]:
            print(encode(dict(id=name, review=gaps(old[name]))))
    else:
        print("Exact companion citations", sum(map(len, cited.values())))
        print("Other companion references to review", encode(other))
        print("Routes", dict(Counter(d["route"] for d in graph.values())))
        print(len(old), "historical nodes linked to", len(reader), "source IDs")
        categories = Counter()
        for d in old.values():
            categories.update({"step" if s.startswith("step ") else s for s in gaps(d)})
        print("Historical records needing review", dict(categories))
