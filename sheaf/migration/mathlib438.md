# Lean 4.38 and Mathlib verification

[Issue #840](https://github.com/jiajunma/unipotentrepn/issues/840) · [Checked source](https://github.com/jiajunma/unipotentrepn/commit/98e3124a5fa7dae42418ee20f98d6c86c72425f8) · [Replay ledger](../../lean/blueprint/papers/VERIFICATION.md#completed-kernel-replays)

## Source and scope

The upstream Mathlib revision at selection on 31 December 2026 was
[b5d6a12f76ab981adb878bb0dd9067d254ee5ece](https://github.com/leanprover-community/mathlib4/commit/b5d6a12f76ab981adb878bb0dd9067d254ee5ece).
Its toolchain is Lean 4.38.0-rc2. The project pins the commit in the
[Lake file](../../lean/lakefile.toml), the transitive dependencies in
[the manifest](../../lean/lake-manifest.json) and the matching Lean version
in [lean-toolchain](../../lean/lean-toolchain). The previous release pair was
4.37.1. Treat a pin change as affecting the entire import closure.

Job 4927833 on the XMU CPU partition ran offline with all nine locked
dependencies checked. The frozen build tree was
`7700a924c9280e9de84778cfcc24d2bbe7dec1c1`. Its library sources,
root, build options, pins, blueprint sources, audit and reader match the
checked source above. Subsequent integration added the generated index and
reader and incorporated concurrent paper and DAG changes. Job 4928888
checked the integrated tree `75d030768cb78148b69bc0288f6f9a85bc0615c7`
with the 35 SHEAF tests and both written-proof indexes.

| Check | Result |
|---|---|
| Strict coverage and full build | All 15,250 library modules reachable. Lake completed 38,851 jobs. |
| [Audit](../../lean/blueprint/Audit.lean) | 160,445 declarations, including 117,803 theorems. The root test passed. |
| [Reader](../../lean/blueprint/Reader.lean) | 63,598 distinct references and 7,399 tags in 708 chapters, with 6,659 statements. |
| Fresh replay | M438A through M438H cover 89,448 named targets in 15,239 owner modules. Every replay missed the replay cache. |

The audit and reader use Lean's batched axiom traversal with the imported
private proofs. Each caller checks the cardinality of the reply before using
it. The axiom policy allows only `propext`, `Classical.choice` and `Quot.sound`.
The full audit includes generated declarations that have no independent
source-level goal.

Job 4927936 planned the fresh checks by owner. It also checked the owners,
kinds and axioms of 71 linked declarations separately, including 67 names
containing `?` and four constructors. These names fall outside the portable
target syntax or supported kinds. Together with the 63,525 references
selected for direct replay and two Mathlib names, they account for all
63,598 reader references. The root and ten import-only modules have no
separate named replay targets. Job 4927996 prepared the eight frozen
projects. The initial workers 4928066 and 4928073 hit a system file-table
limit on the same node. Their incomplete inspections were discarded.
Workers 4928165 and 4928182 ran the two affected requests on separate nodes.
The [ledger](../../lean/blueprint/papers/replays.tsv) gives the accepted
declarations and type hashes. The evidence covers these exact revisions
and statements. It leaves hypotheses and paper comparisons visible.

## Compatibility work

The port adjusted 87 library files, preserving the mathematical targets.
The higher heartbeat limit in [ActualIntegrals](../../lean/CombUnipotent/Theory/ActualIntegrals.lean)
applies locally. The following two proof fragments were translated by Kimi
on CPU nodes and reviewed during integration. Each replaces a group
normalization step with an explicit associativity and inverse calculation.

| Declaration | Model job | Check | SHA-256 of integrated module |
|---|---:|---:|---|
| [BMSZ.Analysis.Sharp.axis_factor](../../lean/CombUnipotent/Analysis/SharpFactor.lean) | 4926614 | 4926622 | `0068decfc09c0366859c8fe694950cfb64cac17110938dcf5808658123afb513` |
| [BMSZ.Counting.Matching.move](../../lean/CombUnipotent/Specht/PairingAction.lean) | 4926726 | 4926737 | `3067d3267af83e1083625e107e714f972989ae90720000309d736817dbf43b5a` |

## Comparison with the frozen corpus

[Inventory at the checked commit](mathlib438.json) records the state before
appending M438A through M438H. Run
`python3 -B tools/sheaf/inventory.py --out snapshot.json` at that commit
and compare the output with [the original inventory](baseline.json).
The paper IDs, the 203 result IDs, the 576 companion steps and the 21
comparison steps agree. The following deltas include intervening work,
in particular the [retirement of the aggregate input class](inputs.tsv).

| Count | Frozen | Checked source |
|---|---:|---:|
| Lean sources including the root | 15,256 | 15,250 |
| Blueprint labels | 6,656 | 6,659 |
| Blueprint dependency references | 14,131 | 14,143 |
| Contribution records | 3,343 | 3,348 |
| Replay records before this batch | 48,612 | 73,967 |
| Distinct replay identities before this batch | 29,739 | 42,440 |

The inventory scans all 721 chapter files. The reader count refers to its
compiled chapters. The paper IDs count numbered entries. Additional claims
and corrected subclaims have their own scope under
[#839](https://github.com/jiajunma/unipotentrepn/issues/839).
