# Frozen source and SHEAF records

[Migration #811](https://github.com/jiajunma/unipotentrepn/issues/811) · [Recovery](../MIGRATION.md)

The private Git bundle contains a ref for every original worktree, including
detached heads. The recovery test reconstructed the index and compared the
working files of all changed checkouts. One historical checkout had an absent
index and no indexed files. The test reproduced that empty index. There were
196 worktrees, 19 with changes and 261 untracked files. The primary checkout,
the 33 local commits on the induction branch and the mixed staged and unstaged
Theorem 2.1 edits were preserved. Seven jobs were cancelled. The six design
requests still marked submitted are held for review.

## Frozen corpus

[baseline.json](baseline.json) inventories [ac9ba392d](https://github.com/jiajunma/unipotentrepn/tree/ac9ba392d).
Run [inventory.py](../../tools/sheaf/inventory.py) with the current tool files in a
copy of that revision to reproduce the baseline. For ordinary updates run
`python3 -B tools/sheaf/inventory.py --out NEW_FILE` from a clean checkout.
Hashes cover sorted identities, edge lists, TSV rows or file paths with content
digests. Changes after migration require a comparison to the frozen scope.
Keep this snapshot unchanged when a subsequent proof changes a status.

| Source | Count |
|---|---:|
| Numbered entries / results / outstanding results | 285 / 203 / 94 |
| Blueprint chapters / statement and definition labels / declared edges | 721 / 6,656 / 14,131 |
| Companion steps / comparison steps / companion dependencies | 576 / 21 / 1,351 |
| Lean modules including the root / separate draft files | 15,256 / 1 |
| Replay rows / distinct module and declaration pairs | 48,612 / 29,739 |
| Historical author rows | 3,343 |

## Recovered mathematical data

[imported.jsonl](imported.jsonl) is an immutable collection of mathematical records.
Each line is one node. Historical target flags are kept under `historical` so
an internal milestone cannot change the current set of paper goals. The
induction workspace also contained 120 records sourced from C-9.4. The second
workspace records the two axes and central ranks. The IDs of the two imports
are disjoint.

| Workspace | Nodes | Links to public replay names | Attempts |
|---|---:|---:|---:|
| Induction | 2,133 | 1,663 | 4,996 |
| Axes | 47 | 28 | 92 |

Links identify the public owner and declaration. For the axes, matching
requires a landed response and an unambiguous name in the indicated module.
The induction workspace used local batch names. Keep the local ID alongside
each matching public batch. The 24 private matches awaiting publication have
no executable Lean binding. Check all current source versions, assumptions
and proof scope before using any archived result. Several historical proof
steps have no listed uses or elementary justification. Keep them for review.

[prior.jsonl](prior.jsonl) contains the final outcome counts per original goal,
role and provider. Repeated reports of the same request count once. Prior
design credit is retained with the mathematical node. The private archives
preserve full attempts, reviewed edits, search excerpts, provenance and raw
checks. [sources.json](sources.json) pins the two public data files.

The one-time [importer](../../tools/sheaf/migrate.py) accepts the two trusted
private snapshots and a new output directory. Run it only on the frozen
concordance and review the resulting diff. A later ledger may include new
batches for the same names. Never use imported history to dispatch unfinished
work without reconciling any outstanding attempts.
