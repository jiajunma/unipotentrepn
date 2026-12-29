# Real local Howe duality

The [proof issue](https://github.com/jiajunma/unipotentrepn/issues/27)
concerns the graph, the dimension of the space of maps and the simple head.
These are different statements from preservation of finite length and from
nonvanishing of a particular integral.

## Shared work on main

| Work | Common mathematical object | Responsibility |
|---|---|---|
| [#7](https://github.com/jiajunma/unipotentrepn/issues/7) | The normalized Schwartz action and its vacuum | Construct and identify the oscillator. Use its actual compact action and derivatives. |
| [#26](https://github.com/jiajunma/unipotentrepn/issues/26) | [SchrödingerPair.howePair](../../CombUnipotent/Analysis/NativeTheta.lean) and [the smooth category](../../CombUnipotent/Analysis/NativeCategory.lean) | For every finite length source, including zero, [admissibility](../../CombUnipotent/Analysis/NativeFullAdmissible.lean) and [ascending chains](../../CombUnipotent/Analysis/NativeAscending.lean) hold. Closure is equivalent to the [descending condition](../../CombUnipotent/Analysis/NativeDescending.lean). |
| [#27](https://github.com/jiajunma/unipotentrepn/issues/27) | [Pair.Joint and Pair.Howe](../../CombUnipotent/Theory/GoodCoinvariantHowe.lean) on that same pair | Work in CombUnipotent.Howe on first degree, joint harmonics, two-sided generation, uniqueness and multiplicity. Use the existing [projection](../../CombUnipotent/Theory/GoodCoinvariantJoint.lean). |
| [#2](https://github.com/jiajunma/unipotentrepn/issues/2) and [#3](https://github.com/jiajunma/unipotentrepn/issues/3) | The two radical maps and the doubled models | The [paired integral radicals](../../CombUnipotent/Analysis/NativeFirstLift.lean) belong to the category by separation. The simple head concerns uniqueness. Convergence and positivity have their own hypotheses. |
| [#19](https://github.com/jiajunma/unipotentrepn/issues/19) | The quotient graph in §5 and the actual joint maps in §10 | Use both directions on faithful labels. Apply the unique-kernel statement to the positive quotient in Theorem 10.9. |

Keep these interfaces on the same source revision. Use the shared checkout
for edits and the common Lean queue for tests. Freeze only the verification
inputs if an imported file is changing. Keep the dependency of each theorem
visible in its statement and record accepted checks in the verification ledger.

## Proof order and source comparison

1. In [JAMS §3.4](../../../papers/BMSZ_construction_unitarity.pdf#page=20)
   the tensor is the oscillator with the given source. Thus a continuous
   joint map has the form \(X\times W\to Y\). In the quotient-of-oscillator
   convention of [Howe, Theorems 1 and 1A](https://doi.org/10.2307/1990942)
   the first label is the contragredient. No occurrence at a prescribed
   level follows from the graph.
2. Start with the compact finite degree spaces and the actual two commuting
   actions. Follow Howe §§3–5 and the
   [real proof in realreductivegroups](https://github.com/jiajunma/realreductivegroups/blob/main/blueprint/src/chapters/howe-proof.tex),
   especially Tpf-single, Tpf-blocks, Tpf-harmonics and Tpf-survival.
   Prove the separate projections to creation operators for each family.
   Retain the full orthogonal compact groups, the two signatures of the
   unitary partner and the vacuum twists. Include zero dimensions.
3. At the least degree surviving in a common quotient, use both cyclic
   actions on a compact matrix coefficient. Compare kernels also for two
   maps into isomorphic simple representations. The argument must prove
   proportionality of maps, as uniqueness of a label alone permits repeated
   copies. Compare Tpf-cyclic, Tpf-commutant and Tpf-algebraic.
4. Use dense polynomial vectors and continuous compact projections. Check
   strictness wherever an intertwiner has only dense image. Compare
   Tpf-closed and Tpf-smooth. Keep the separate automatic continuity
   question for one-sided occurrence out of the proof.
5. Pass to [the actual tower](../../CombUnipotent/Theory/GoodCoinvariantScoped.lean)
   and [joint quotients](../../CombUnipotent/Analysis/IntegralTenDuality.lean).
   Preserve both open surjectivity and the Hausdorff kernel. Check every
   use of LocalAssumptions.howeBilinear, howeClosure and jointHowe on the
   specified model. The [positive quotient argument](../../CombUnipotent/Analysis/IntegralTenHowe.lean)
   already takes the unique maximal kernel as a separate hypothesis.

The [source review](https://github.com/jiajunma/realreductivegroups/blob/main/docs/HOWE-DUALITY-SOURCES.md)
distinguishes a manuscript proof from a checked Lean result. The source
project uses Lean 4.38.0-rc2 and this project uses 4.37.1. Adapt and check
the arguments on this project's actions before using them. The plan alone
discharges no registered input.

## First degree and the graph

[The chapter](../src/chapters/real_howe.tex) gives the joint map
convention and the hypotheses of each implication. The
[first degree](../../CombUnipotent/Howe/FirstDegree.lean) may depend on
both maps under comparison. The finite rank of the surviving column
allows the [multiplicity proof](../../CombUnipotent/Howe/Multiplicity.lean)
to use an eigenvalue on its image. The
[graph construction](../../CombUnipotent/Howe/Graph.lean) gives a closed
relation, with dense projections in both directions. For arbitrary simple
labels, [DegreeSpaces.howe](../../CombUnipotent/Howe/Quotients.lean)
uses strictness of projections. For two open surjections from the same
completed tensor, OpenJoint.compare uses those surjections themselves.
[Pair.howe_of_line](../../CombUnipotent/Howe/Line.lean) covers the
one-dimensional oscillator independently of either condition.

## Results on the native pair

For either defining dimension zero,
[howe_zero](../../CombUnipotent/Howe/Zero.lean) proves the graph and
multiplicity on the normalized oscillator.
[closure_zero](../../CombUnipotent/Howe/Finite.lean) proves the other
registered property on all finite length inputs of this pair, allowing a
zero lift. The two results use no local assumptions.

In arbitrary dimension the image of the source at one compact finite
Schwartz vector has finite dimension. The space spanned by all such
images can be infinite-dimensional. The derivatives on the full lift
exist, and the common [chains](../../CombUnipotent/Analysis/NativeRallisLength.lean)
used in [the simple head proof](../../CombUnipotent/Howe/Chains.lean) transfers
algebraic length to the closed invariant lattice. Existence of a simple
head requires a nonzero finite length lift. The separate uniqueness
hypothesis in simple_head and positive_simple is the at-most-one
maximal kernel statement.
