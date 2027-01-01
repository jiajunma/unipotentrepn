# SHEAF proof production

[Inspect the written argument and Lean code for a target](PROOFS.md)

The [paper index](../lean/blueprint/papers/entries.tsv) records the scope of
each application. The [verification ledger](../lean/blueprint/papers/VERIFICATION.md)
identifies the source revision and fresh workers. Each row of the
[proof table](../lean/blueprint/papers/sheaf_authors.tsv) identifies the proof
translator, the published proof body and its revision. The
[role table](roles.tsv) separates statements and proofs.

## Reading a role record

Use the batch, owner module, full declaration, role and goal digest together.
One role can have several digests across workspaces. A superseded digest
still counts toward the limit for an unchanged mathematical goal. Each
counted attempt represents a delivered translation. A rejected statement,
an invalid reply or a failed proof counts once. Service failures, dry runs,
missing dependencies and repeated compilation consume no attempts. The
service column records outages separately. A Codex interface selected for
a key theorem has no Kimi statement request and therefore no digest.
Definitions and registrations are tracked by the library and replay tables.
Keep the private receipts, intermediate candidates and client prompts on XMU.

The role table consolidates earlier attempts for the proofs it covers.
Avoid adding the same requests again from the [historical inventory](migration/README.md).
Review each failure before a retry. A successful body ends translation
for that role. After a fourth failure the next step is a review of the
statement and all four translations.

## K841A through K841D

[Proof batch #841](https://github.com/jiajunma/unipotentrepn/issues/841)
landed in `55ccd27695bda5ad1decf0670e69bfb0297b5d19`. It preserves the
24 previously checked lattice modules. The four batches cover 364
theorems in 375 owner modules. Codex supplied the definitions and 70
key interfaces. Kimi supplied 294 ordinary statements and all 364 proofs.

| Role | First attempt | Second attempt | Third attempt | Fourth attempt | Counted translations |
|---|---:|---:|---:|---:|---:|
| Statement | 285 | 9 | 0 | 0 | 303 |
| Proof | 302 | 52 | 8 | 2 | 438 |

The attempt columns count accepted translations by their position.
The nine statement service failures are excluded from the totals.
Integration made the ambient spaces explicit and used the named restriction
map in five wall calculations. Their modules are `WallByCells`,
`WallCutCriterion`, `WallExact`, `WallUpper` and `WallWeighted`. The
recorded hashes cover the published proofs, including these elaboration
adjustments. The proof bodies contain 3,165 counted lines under the
[project counting rule](../tools/formal_geyser/authors.py).

The [packet bound](../lean/blueprint/src/chapters/packet_descent_bound.tex)
requires the construction and descent data.
The [wall calculation](../lean/blueprint/src/chapters/wall_cutoff.tex)
requires the application to the continuation system.
The [signed lattice](../lean/blueprint/src/chapters/signed_lattice.tex)
and [central summands](../lean/blueprint/src/chapters/central_rank_parts.tex)
retain the geometric rank comparisons.
The [detection](../lean/blueprint/src/chapters/symbol_detection.tex) and
[radical quotient](../lean/blueprint/src/chapters/positive_howe_quotient.tex)
arguments give the conditional simplicity and positivity deduction.
Occurrence, rank equality, the invariant pairing and integration to a
unitary representation must be checked for the specified group.
