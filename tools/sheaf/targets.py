"""Register corrected paper scopes without inferring a proof from a title or link."""
from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path
import re
import sys

from records import (PAPERS, ROOT, order, require, rows, split, table, unique,
                     write_lines)

sys.path.insert(0, str(ROOT / "tools"))
import paper_tasks

EDITIONS = {"A": "JAMS 10.1090/jams/1082", "C": "arXiv 2205.05266v4"}
INPUTS = set("HC HOWE DPS CW OSC PAR CLIFF CELL PRIM FILT BUNDLE SV AG MODEL TYPEA RF ABV ROOT".split())
STATES = {"P": "proved in scope", "E": "cited and proved in scope", "H": "conditional",
          "F": "partial", "S": "statement", "N": "unmatched", "Y": "partial citation",
          "T": "cited statement", "X": "missing cited statement", "D": "definition",
          "R": "reading reference"}
BASE = "https://github.com/jiajunma/unipotentrepn/issues/"


def issues():
    work = table("work", "work")
    index = (PAPERS / "issues.md").read_text()
    ids = set()
    for code, row in work.items():
        n = int(row["issue"])
        require(n > 0 and n != 40 and n not in ids, f"Retired or duplicate issue {n}")
        ids.add(n)
        require(f"[#{n}]({BASE}{n})" in index, f"Unindexed work {code}")
        row["issue"] = n
        row["prerequisites"] = split(row["prerequisites"])
    order({k: w["prerequisites"] for k, w in work.items()})
    return work


def corrections():
    guide = (PAPERS / "README.md").read_text()
    return unique(((k, value) for k, value in re.findall(r"^\|([AC]\d{2})\|(.+)\|$", guide, re.M)),
                  "correction")


def links():
    index = paper_tasks.render()
    require(index == (PAPERS / "proof-tasks.md").read_text(), "Stale proof issue index")
    return unique(((k, int(n)) for k, n in
                   re.findall(r"^\| \[([^]]+)\].*?issues/(\d+)", index, re.M)), "proof issue")


def register():
    heads, entries, work = table("headings"), table("entries"), issues()
    require(list(heads) == list(entries), "Concordance and paper headings disagree")
    guide, tasks = corrections(), links()
    result = {}
    for ln, (key, head) in enumerate(heads.items(), 2):
        row = entries[key]
        paper, state = key[0], row["state"]
        theorem = head["kind"] in paper_tasks.RESULTS
        require(state in STATES and row["scope"].strip() not in {"", "-"}, f"Missing scope {key}")
        require(row["work"] == "-" or row["work"] in work, f"Untracked work {key}")
        tags = split(row["inputs"])
        require(set(tags) <= INPUTS | set(work), f"Unknown inputs {key}")
        rev = split(row["revision"])
        require(all(c in guide for c in rev), f"Invalid correction {key}")
        refs = [] if row["evidence"] == "-" else row["evidence"].split()
        require(state not in paper_tasks.FINISHED or refs, f"Missing evidence {key}")
        if theorem:
            require((key in tasks) == (state not in paper_tasks.FINISHED), f"Unowned scope {key}")
        job = None
        if key in tasks:
            code = paper_tasks.proof_code(key)
            w = work[code]
            require(w["issue"] == tasks[key], f"Mismatched issue {key}")
            job = dict(code=code, issue=tasks[key], priority=w["priority"],
                       prerequisites=[work[p]["issue"] for p in w["prerequisites"]],
                       acceptance=w["acceptance"])
        result[key] = dict(
            id=key, kind=head["kind"], title=row["title"], result=theorem, state=state,
            status=STATES[state], source=f"{EDITIONS[paper]}, {head['kind']} {key[2:]}, p. {head['page']}",
            scope=row["scope"], concordance=f"lean/blueprint/papers/entries.tsv#L{ln}",
            route=f"lean/blueprint/papers/routes/{key.split('.')[0]}.md#{key.lower().replace('.', '')}",
            corrections={c: guide[c] for c in rev}, references=refs, inputs=tags,
            parent=work[row["work"]]["issue"] if row["work"] != "-" else None, task=job)
    require(set(tasks) <= set(result), "Issue without a paper entry")
    return result


def check_live(targets, path):
    """Accept a private, API-derived TSV containing issue, state and priority."""
    live = unique(((int(r["issue"]), r) for r in rows(path)), "live issue")
    for key, item in targets.items():
        job = item["task"]
        if job:
            n = job["issue"]
            require(n in live and live[n]["state"] == "open", f"Check #{n} for {key}")
            require(live[n]["priority"] == job["priority"], f"Review priority on #{n} for {key}")
            require(set(job["prerequisites"]) <= live.keys(), f"Unknown prerequisite for {key}")
    return live


def summary(items):
    print(len(items), "numbered entries")
    for paper in EDITIONS:
        entries = [x for k, x in items.items() if k[0] == paper and x["result"]]
        print(paper, len(entries), "results", sum(bool(x["task"]) for x in entries),
              "outstanding", dict(sorted(Counter(x["state"] for x in entries).items())))
    print(sum(bool(x["task"]) and not x["result"] for x in items.values()),
          "additional comparisons")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--live", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    items = register()
    if args.live:
        check_live(items, args.live)
    if args.out:
        write_lines(args.out, items.values())
    summary(items)
