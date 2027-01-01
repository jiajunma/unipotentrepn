# OpenAI's equal-parameter Kazhdan–Lusztig operators

We adapted six files from [OpenAI math at a2bbc6f](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/RepresentationTheory/KazhdanLusztig)
under the [Apache License 2.0](LICENSE). [UPSTREAM.tsv](UPSTREAM.tsv) records
the exact original file URLs, upstream Git blob IDs, and SHA-256 digests of
both versions, including the [upstream license](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/LICENSE).
These are local sources. Building the project does not fetch the upstream repository.

## Port and scope

OpenAI uses Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
This port targets Lean 4.38.0-rc2 and Mathlib `b5d6a12f76ab981adb878bb0dd9067d254ee5ece`.
It retains the `OAI.KLInvariance` namespace, restricts Mathlib imports,
updates internal module paths, and keeps simplification attributes local.

| Source | Material and additional adaptations |
| --- | --- |
| [Model](Model.lean) | Oriented reflection steps, intervals and the normalization of the two polynomial families. |
| [Coxeter](Coxeter.lean) | Coxeter words and reflections. |
| [Bruhat](Bruhat.lean) | Subword criterion and finiteness. Updated the finite-subset proof and strong induction cases. |
| [Hecke](Hecke.lean) | Regular operators, inverse columns and polynomial recurrences. Adjusted list and linear-map simplifications, coefficients of `Finsupp.single` and equality orientations. |
| [OrdinaryR](OrdinaryR.lean) | The ordinary R family. Updated induction cases. |
| [CanonicalKL](CanonicalKL.lean) | Existence and uniqueness of normalized R and P. Adapted coefficient extraction from finite sums and finitely supported functions. |

[H1](../CountingProof/HeckeAction.lean) specializes `Hecke` to
$H_s^2=1+(v^{-1}-v)H_s$. Its bar inverts Laurent coefficients and
then applies the linear inverse columns. The separate `HeckeQ` operators
in the source use the unnormalized quadratic relation. The integral
polynomials use their own indeterminate $X$, the left-descent R recurrence,
and the degree bound and reciprocity in `NormalizedKL`.

See the [comparison proof](../../blueprint/papers/joseph/coxeter.md),
[the adjoining Bruhat port](../TauCeti/README.md) and
[the H1 application](https://github.com/jiajunma/unipotentrepn/issues/847).
The imported results concern abstract Coxeter systems. The identification
of simple roots for a particular integral Weyl group, geometric realization,
positivity and comparison with the projective category require further arguments.
