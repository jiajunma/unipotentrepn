"""Inventory a clean BMSZ worktree. The frozen totals are a comparison point."""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import sys

from records import PAPERS, ROOT, digest_rows, encode, require, rows, sha, table

sys.path.insert(0, str(ROOT / "tools"))
import ac_index
import paper_tasks
import written_proofs


def series(values):
    items = sorted(values)
    return {"count": len(items), "sha256": digest_rows(items)}


def source_files(files):
    return series(f"{p.relative_to(ROOT)} {sha(p.read_bytes())}" for p in files)


def inventory():
    headings, entries = table("headings"), table("entries")
    require(list(headings) == list(entries), "Paper IDs or source order changed")
    claims = {k: r for k, r in entries.items() if headings[k]["kind"] in paper_tasks.RESULTS}
    tasks = paper_tasks.render()
    require(tasks == (PAPERS / "proof-tasks.md").read_text(), "Refresh the paper task index")
    companion = ac_index.load()
    steps, labels = written_proofs.steps(), written_proofs.labels()
    chapters = PAPERS.parent / "src/chapters"
    written_proofs.written_chapters(headings, steps, labels)
    replays = list(rows(PAPERS / "replays.tsv"))
    files = sorted((ROOT / "lean/CombUnipotent").rglob("*.lean")) + [
        ROOT / "lean/CombUnipotent.lean"]
    auth = sorted(PAPERS.glob("*_authors.tsv"))
    contents = {
        "paper_entries": series(entries),
        "result_ids": series(claims),
        "paper_states": {p: dict(Counter(v["state"] for k, v in claims.items()
                                         if k.startswith(p + "-"))) for p in "AC"},
        "remaining_results": series(k for k, r in claims.items()
                                    if r["state"] not in paper_tasks.FINISHED),
        "editions_and_corrections": source_files([ROOT / "papers/README.md", PAPERS / "README.md",
                                                 PAPERS / "entries.tsv", PAPERS / "headings.tsv"]),
        "companion_ids": series(companion),
        "companion_sections": series(set(row["proof"] for row in companion.values())),
        "companion_edges": series(f"{k} {x}" for k, d in companion.items()
                                  for x in ac_index.needs(d)),
        "companion_and_comparison": series(steps),
        "companion_sources": source_files((PAPERS / "ac").glob("*.md")),
        "written_material": source_files(PAPERS.glob("*.md")),
        "written_chapters": source_files(chapters.glob("written_*.tex")),
        "chapter_sources": source_files(chapters.glob("*.tex")),
        "blueprint_labels": series(labels),
        "blueprint_edges": series(f"{k} {x}" for k, d in labels.items()
                                  for x in ac_index.needs(d)),
        "jams21_calls": series(encode(r) for r in rows(PAPERS / "jams21-calls.tsv")),
        "lean_source_files_including_root": source_files(files),
        "lean_pins": source_files(ROOT / "lean" / file for file in
                                 ["lean-toolchain", "lake-manifest.json", "lakefile.toml"]),
        "drafts": source_files((ROOT / "lean/Drafts").rglob("*.lean")),
        "replay_rows": series(encode(r) for r in replays),
        "replay_identities": series({r["module"] + " " + r["declaration"] for r in replays}),
        "contributions": series(f"{p.name} {encode(r)}" for p in auth for r in rows(p)),
    }
    return contents


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    data = json.dumps(inventory(), ensure_ascii=False, indent=2, sort_keys=True)
    if args.out:
        with args.out.open("x", encoding="utf-8") as f:
            print(data, file=f)
    else:
        print(data)
