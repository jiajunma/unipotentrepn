# Classical dominance covers

This directory ports the needed proofs from [sun123zxy, *Formalization of Dominance-Order Covers for Admissible Partitions of Classical Types*](https://github.com/sun123zxy/nilpotent-orbit-classical-formalization) at [`e67911d33af1f99cc17c6c583ff34a138d13c262`](https://github.com/sun123zxy/nilpotent-orbit-classical-formalization/tree/e67911d33af1f99cc17c6c583ff34a138d13c262/NilpotentOrbitClassicalFormalization/Dominance). The port is included with the author's permission. The upstream revision has no separate license file. This attribution makes no new license grant.

| Input from upstream | Use here |
|---|---|
| [Basic](Basic.lean), [BoxDrop](BoxDrop.lean), [CoverA](CoverA.lean), [Move](Move.lean) | Row lengths, dominance, one-box drops and covers in type A |
| [Classical](Classical.lean), [DoubleDrop](DoubleDrop.lean) | Parity, subtypes and consecutive drops |
| [CoverC/Forward](CoverC/Forward.lean) | `Nat.Partition.CPartition.isCMove_of_covBy` for even size and paired odd rows |
| [CoverBD/Forward](CoverBD/Forward.lean) | `Nat.Partition.BDPartition.isBDMove_of_covBy` for all sizes and paired positive even rows |

The upstream development targets Lean and Mathlib `v4.30.0-rc2`. This tree uses [Lean 4.38.0-rc2](../../lean-toolchain) and the [Mathlib revision pinned by Lake](../../lakefile.toml). [Young](Young.lean) reuses Mathlib's equivalence between Young diagrams and partitions in place of the older local implementation. The port narrows tactic imports, scopes the dominance order to `Nat.Partition` with instance reducibility, uses `Set.mem_sdiff` for set difference, rewrites diagram membership via the underlying cells, uses the current strong induction case name and updates conditional rewrites. The two forward cover theorems retain their original names and mathematical content.

The following steps are local to this repository.

1. [Moves](../AC/Moves.lean) gives one sign-dependent statement of the five changes of rows. [Generation](../AC/Generation.lean) uses the upstream cover implications and finite intervals to obtain chains. The argument needs no converse classification of covers.
2. [Rows](../AC/Rows.lean) connects the column lists used for ranks to row dominance. [Closure](../AC/Closure.lean) applies both covering results to reduce the remaining closure direction to individual skew specializations.
3. [Degenerate](../AC/Degenerate.lean) realizes all five steps as lines of skew operators on a fixed form. [Boundary](../AC/Boundary.lean) combines them with the chains from the port to prove the closure criterion and JAMS 8.7 and 8.9 for full orthogonal and symplectic orbits. See [#51](https://github.com/jiajunma/unipotentrepn/issues/51) for the port, [#52](https://github.com/jiajunma/unipotentrepn/issues/52) for the geometric steps and [#39](https://github.com/jiajunma/unipotentrepn/issues/39) for the closure criterion.
