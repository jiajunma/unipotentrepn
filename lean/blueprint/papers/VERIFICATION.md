# Verification ledger

Read this page before submitting a proof check. The [concordance](entries.tsv)
records the mathematical scope of each paper entry. The [issue index](issues.md)
records priorities and dependencies. The [replay ledger](replays.tsv) records
the exact Lean declarations admitted to completed verification batches. These
are three different measures of progress.

## Work status

| Issue | State | Verified scope and outstanding work |
|---|---|---|
| [#1](https://github.com/jiajunma/unipotentrepn/issues/1) | Closed | JAMS 6.10 on the scalar representation, including the quotient and rank zero. [Proof](../../CombUnipotent/Analysis/ConvergentUnit.lean). |
| [#4](https://github.com/jiajunma/unipotentrepn/issues/4) | Closed | Counting 10.8, including the vacant metaplectic pair and the two quaternionic cell identities. [First two types](../../CombUnipotent/CountingProof/CMImageTotal.lean) and [quaternionic type](../../CombUnipotent/CountingProof/QuaternionicPaperImage.lean). |
| [#5](https://github.com/jiajunma/unipotentrepn/issues/5) | Closed | Both induction formulas of Counting 8.4 on the specified modules, including the Cartan test and good rank zero. [Proof](../../CombUnipotent/CountingProof/WeylLemma84.lean). |
| [#21](https://github.com/jiajunma/unipotentrepn/issues/21) | Closed | All 13 printed examples have proofs for their combinatorial claims. The separate representation count in C-2.28 follows from explicit inputs tracked by [#14](https://github.com/jiajunma/unipotentrepn/issues/14). |
| [#2](https://github.com/jiajunma/unipotentrepn/issues/2) | Proved | All twelve corrected statements, including [A-6.12](../../CombUnipotent/Analysis/NativeFirstLift.lean) and [A-6.15 for every prescribed contragredient](../../CombUnipotent/Analysis/NativePrescribedDual.lean), are proved without a registered input. [A-7.4](../../CombUnipotent/Analysis/NativeDouble.lean) identifies the scalar model by paired equivalence. The direct formula on its star quotient is under review. |
| [#76](https://github.com/jiajunma/unipotentrepn/issues/76) | Closed | [Theorem 6.15](../../CombUnipotent/Analysis/NativePrescribedDual.lean) for every Haar normalization and the given smooth dual. Both signs of the witness, the limiting dimension and rank zero are included. Rapid generation and full-lift closure are unnecessary. See I2M and I2N. |
| [#26](https://github.com/jiajunma/unipotentrepn/issues/26) | Closed | [Full theta lifting](../../CombUnipotent/Analysis/NativeClosure.lean) preserves the Casselman–Wallach category for all normalized pairs, arbitrary finite-length sources, both covering characters, zero output and all tensor and quotient presentations. [Corrected JAMS 6.12](../../CombUnipotent/Analysis/NativeLift.lean) applies it to the source and the conjugate dual, without a closure input. The graph and simple head remain separate in [#27](https://github.com/jiajunma/unipotentrepn/issues/27). |
| [#60](https://github.com/jiajunma/unipotentrepn/issues/60) | Closed | [Finite length](../../CombUnipotent/Analysis/ThetaLength.lean) for every smooth moderate representation of a classical cover with compact admissibility, stability and the ascending condition. The [trace tensor](../../CombUnipotent/Analysis/ThetaTraceTensor.lean) and [lifted compact chart](../../CombUnipotent/Analysis/ThetaCompactChart.lean) verify the [criterion](../../CombUnipotent/Analysis/ThetaCriterion.lean) on the actual covers. Batches THC–THF include the application in #26. |
| [#6](https://github.com/jiajunma/unipotentrepn/issues/6) | Closed | [Maximal subspaces](../../CombUnipotent/Orbit/MaximalIsotropic.lean), [all six signatures](../../CombUnipotent/Theory/SiegelSplit.lean) and [the Siegel stabilizer and determinant](../../CombUnipotent/Theory/SiegelSplitPlane.lean) in JAMS 6.6, including dimension zero. |
| [#7](https://github.com/jiajunma/unipotentrepn/issues/7) | Closed | JAMS 6.1 is [proved](../../CombUnipotent/Analysis/HeisenbergWeylInverse.lean) for arbitrary smooth Fréchet models of moderate growth. JAMS 6.2 has a [unique smooth extension](../../CombUnipotent/Analysis/NativeJacobiExtension.lean) on the given space, with both covers fixed and [joint smoothness in product coordinates](../../CombUnipotent/Analysis/OpenCellClosureProductSmooth.lean). See R126–R130. |
| [#9](https://github.com/jiajunma/unipotentrepn/issues/9) | Active | Counting 7.1–7.3. [Orbit sums](../../CombUnipotent/Symmetric/MarkedModules.lean), [(4.6)](../../CombUnipotent/Symmetric/MarkedSignUnits.lean), [ordinary](../../CombUnipotent/Symmetric/MarkedOrdinary.lean) and [genuine](../../CombUnipotent/Symmetric/MarkedGenuine.lean) families and the [numbered cross action](../../CombUnipotent/Symmetric/MarkedAbstract.lean). Continue with the [actual matrix subgroups](https://github.com/jiajunma/unipotentrepn/issues/96). Cartan conjugacy, coherent continuation, packet comparisons and JAMS 12.5 remain open. |
| [#10](https://github.com/jiajunma/unipotentrepn/issues/10) | Active | [Splitting](../../CombUnipotent/CountingProof/SplitStandard.lean), [uniqueness](../../CombUnipotent/CountingProof/SplitClass.lean), (6.23) on all ten standard spaces, the [fixed B line](../../CombUnipotent/CountingProof/TypeBLine.lean), [unitary covers](../../CombUnipotent/CountingProof/UnitaryRows.lean), [frame lift](../../CombUnipotent/CountingProof/FrameCompatibility.lean) and [metaplectic group](../../CombUnipotent/CountingProof/MetaplecticGroup.lean) with compact restriction ([#74](https://github.com/jiajunma/unipotentrepn/issues/74)). [Simultaneous linear similarity](../../CombUnipotent/CountingProof/NeutralSimilarity.lean) holds for arbitrary triples (#81). The block cover (#75), the diagram basis and dual exponential comparisons (#82–#84) and the Cartan comparison remain open. |
| [#11](https://github.com/jiajunma/unipotentrepn/issues/11), #12–#14 | Partial | The [coherent equations](../../CombUnipotent/Annihilator/Coherent.lean) use [actual modules](../../CombUnipotent/Annihilator/Blocks.lean) and [PBW annihilator varieties](../../CombUnipotent/Annihilator/PBW.lean). [#22–#24](issues.md#external-proof-obligations-for-counting) have [proofs](../../CombUnipotent/Annihilator/HarishPrimitive.lean) at the original specifications, as does [#25](../../CombUnipotent/Annihilator/TensorProof.lean). The [finite weight multisets are Weyl invariant](../../CombUnipotent/Annihilator/Invariant.lean) without assumptions (#30). [Generation](../../CombUnipotent/Annihilator/Generators.lean) follows from #28 and #43. Two virtual shifts give the [Verma basis and restriction](../../CombUnipotent/Annihilator/VermaFamily.lean) and [real evaluation](../../CombUnipotent/Annihilator/Evaluation.lean) under [#28–#38](issues.md#external-proof-obligations-for-counting). The [finite length AV union](../../CombUnipotent/Annihilator/Series.lean) is proved. [Counting 3.27](../../CombUnipotent/Annihilator/CutCategory.lean), the [simple families](../../CombUnipotent/Annihilator/SimpleFamily.lean), [comparison](../../CombUnipotent/Annihilator/ComparisonMatrix.lean) and [singular evaluation](../../CombUnipotent/Annihilator/SingularEvaluation.lean) include the category span and conditional Jantzen arguments. [Cutoff membership](../../CombUnipotent/Annihilator/FamilyAV.lean) can be tested at one regular point. [Surviving singular labels](../../CombUnipotent/Annihilator/SingularAV.lean) have the same AV. [Counting 5.1](../../CombUnipotent/Annihilator/RealCut.lean) follows from evaluation and finite blocks. Using [rank one twisting](../../CombUnipotent/Annihilator/Twist.lean), [reverse span inclusion implies ideal inclusion](../../CombUnipotent/Annihilator/WallOrder.lean) at every dominant weight. With Duflo each real simple at a regular dominant character has a [matching highest weight ideal](../../CombUnipotent/Annihilator/Representative.lean). [Projected tensor summands](../../CombUnipotent/Annihilator/ProjectiveValue.lean) can be read from the direct Verma matrix under the [block inputs](../../CombUnipotent/Annihilator/ProjectiveInput.lean). The converse and orbit labels remain open. [Proof obligations](issues.md#external-proof-obligations-for-counting) include the real category, multiplicities, twisting and Duflo. |
| [#8](https://github.com/jiajunma/unipotentrepn/issues/8) | Active | [JAMS A.4](../../CombUnipotent/Orbit/ParabolicLeadingQuotient.lean), [A.5](../../CombUnipotent/Orbit/ParabolicAction.lean), [A.6](../../CombUnipotent/Orbit/ParabolicLarge.lean) and [A.7](../../CombUnipotent/Orbit/ParabolicSmall.lean) are proved. R131–R137 cover 219 declarations. Remaining items in #8 concern associated varieties and the equivariant bundles. [#17](https://github.com/jiajunma/unipotentrepn/issues/17) tracks A.3 and the wavefront comparison. |
| [#3](https://github.com/jiajunma/unipotentrepn/issues/3) | Open | [7.9](../../CombUnipotent/Analysis/NativeRallisDecomposition.lean) and the [strict sequence](../../CombUnipotent/Analysis/NativeRallisExact.lean) use bilinear Howe on positive scalar pairs and character independence on the doubled group (#27, #37). [7.10](../../CombUnipotent/Analysis/NativeRallisTen.lean) is proved for every scalar integral at k and k−2 including dimension zero, with no registered input. [Both orders](../../CombUnipotent/Analysis/NativeRallisOrders.lean) use this comparison. [6.7 and 7.5](../../CombUnipotent/Analysis/NativeRallisPaper.lean) use the Siegel determinant and the diagonal twist for general characters on fixed doubling charts. [7.12](../../CombUnipotent/Analysis/NativeRallisTheorem.lean) uses these models on the same blocks at ordinary convergence. The open conditions include the smooth pair comparison and generation on closed subspaces for (d). The comparison with an arbitrary split plane and the application to 10.6 remain. |
| [#16](https://github.com/jiajunma/unipotentrepn/issues/16) | Partial | [AC4](AC.md#ac13-a-tangent-test-with-a-possible-cokernel) proves 8.18 on affine charts and principal covers. [AC5](AC.md#ac09-realizing-one-change-of-rows) proves the rank and string lemmas used to construct the skew lines. [AC2](AC.md) gives the full weighted quotient, independence on the matching block, the geometric bound with both kernel terms, and the order argument in 10.2. Follow the [21 steps](ac_steps.tsv) for the outstanding PBW, length, geometric and analytic inputs. AC1 proves rank image equality, joint transitivity and both dominance chains via the [attributed port](../../CombUnipotent/ClassicalDominance/README.md) [#51](https://github.com/jiajunma/unipotentrepn/issues/51). The closure equalities in 8.7 and 8.9 still use the individual skew specializations [#52](https://github.com/jiajunma/unipotentrepn/issues/52) in [#39](https://github.com/jiajunma/unipotentrepn/issues/39). |
| #15, #17–#20 | Open | Follow the [individual proof obligations](work.tsv) and the scope column in [entries.tsv](entries.tsv). Existing partial results and external statements remain available. |
| [#27](https://github.com/jiajunma/unipotentrepn/issues/27) | Partial | The [actual joint quotients](../../CombUnipotent/Howe/Joint.lean) and [positive quotients](../../CombUnipotent/Howe/Head.lean) use compact columns. [Either defining dimension zero](../../CombUnipotent/Howe/Zero.lean) is unconditional. For positive dimensions the [finite tests](../../CombUnipotent/Howe/Grades.lean) remain to prove. The full bilinear graph also uses [rapid generation](../../CombUnipotent/Howe/Native.lean). See [the proof plan](HOWE.md). |

### Worked examples in [#21](https://github.com/jiajunma/unipotentrepn/issues/21)

| Paper | Example | State | Evidence |
|---|---|---|---|
| A-3.2 | Painted diagram example | Proved | [`jams_3_2`](../../CombUnipotent/PaperExamples/Hook.lean) |
| A-3.4 | Painted bipartition example | Proved | [`jams_3_4`](../../CombUnipotent/PaperExamples/Hook.lean) |
| A-3.9 | Naive descent example | Proved | [`jams_3_9_counting_10_6`](../../CombUnipotent/PaperExamples/Descent.lean) |
| A-3.11 | Recoloring in B | Proved | [`jams_3_11`](../../CombUnipotent/PaperExamples/Descent.lean) |
| A-3.13 | Recoloring in D | Proved | [`jams_3_13_counting_10_7`](../../CombUnipotent/PaperExamples/Descent.lean) |
| A-12.4 | Unitary descent example | Proved | [`jams_12_4`](../../CombUnipotent/PaperExamples/Unitary.lean) |
| C-2.10 | Five-color painting example | Proved | [`counting_2_10`](../../CombUnipotent/PaperExamples/Rows.lean) |
| C-2.14 | Unitary painting of signature (6,5) | Proved | [`counting_2_14`](../../CombUnipotent/PaperExamples/Unitary.lean) |
| C-2.23 | Primitive pairs and a C bipartition | Proved | [`counting_2_23`](../../CombUnipotent/PaperExamples/CountingPairs.lean) |
| C-2.26 | B⁺ painting for SO(10,9) | Proved | [`counting_2_26`](../../CombUnipotent/PaperExamples/CountingPairs.lean) |
| C-2.28 | Eight labels for Sp₄(ℝ) | Conditional | [`sp4_packet`](../../CombUnipotent/PaperExamples/Sp4Packet.lean) |
| C-10.6 | Descent from the metaplectic cover of Sp₃₆(ℝ) | Proved | [`jams_3_9_counting_10_6`](../../CombUnipotent/PaperExamples/Descent.lean) |
| C-10.7 | Descent for SO(11,13) | Proved | [`jams_3_13_counting_10_7`](../../CombUnipotent/PaperExamples/Descent.lean) |

A-3.9 and C-10.6 share a calculation, as do A-3.13 and C-10.7.
The [blueprint](../src/chapters/paper_examples.tex) distinguishes the
orthogonal and special orthogonal groups in the respective papers.
For C-2.28 the [lists and cardinalities](../../CombUnipotent/PaperExamples/CountingPairs.lean)
are unconditional. The representation count requires the hypotheses of C-2.27.
The correction to A-12.5 concerns the tensor action and leaves A-12.4 unchanged.

## Completed kernel replays

Each row names a Git revision containing the verified inputs and an independent
replay with no replay cache hits. R103 and R111 used frozen inputs matched to the
listed checkout. The table counts inspections, including definitions, inductive
types and instances. The declaration ledger preserves the requested kind, actual
kind, statement specification, projection owner, type hash and axioms.

| Batch | Revision | Modules | Targets | Scope |
|---|---|---:|---:|---|
| AC5 | 587d44d478 | 4 | 38 | [AC09](AC.md#ac09-realizing-one-change-of-rows). Residual ranks, common rows, transport of a skew line, independent ends and existence of both kinds of strings. Fresh job 4884048, request bef2fc377f264dfd9f4fdb756a299534. |
| AC4 | d77a9a0c0b | 1 | 7 | [JAMS 8.18](AC.md#ac13-a-tangent-test-with-a-possible-cokernel). A closed point detects any nonzero nilpotent thickening of a smooth reduction. Converse, equivalence and localization on principal covers. Fresh job 4884048, request 7023208f78d047029fea4563092b08a0. |
| AC3 | 8169d7f543 | 9 | 38 | [Port adaptations](../../CombUnipotent/ClassicalDominance/README.md) for Mathlib v4.37.1. Two scoped order instances, the drop construction and 35 dependent AC1 and AC2 declarations including both cover implications. Fresh job 4883979, request 2fb4510d049b4577b62be516e9cca859. |
| AC2 | 7965d0a757 | 19 | 132 | [AC01–AC07 and AC12–AC21](AC.md). Source filtration, unique graded map, matched independence, two kernel terms, conditional bound, two-stage comparison and remaining formal statements. Fresh job 4883878, request f3ebf065ca57410e9d24aaed182afd4f. |
| AC1 | c3ba20743d | 8 | 34 | Full classical ranks and joint stratum, [sun123zxy’s forward cover implications](https://github.com/sun123zxy/nilpotent-orbit-classical-formalization/tree/e67911d33af1f99cc17c6c583ff34a138d13c262), admissible dominance chains and reduction to skew specializations. The class and the two closure applications remain conditional. Fresh job 4883674, request 93972ea761054c6eb16877f1d1bc09d9. |
| R103 | 43feabf | 46 | 132 | Integral estimates, their ranges, continuity and registered inputs. Four field projections supply assumptions. |
| HW1 | b4546c432b | 8 | 61 | First surviving degree, proportionality, graph relations and comparison of open tensor quotients. The full bilinear graph uses the column and strictness hypotheses. Fresh job 4883577, request f4420d0996f64c95aa8b62194689c26d. |
| HW2 | 2abe090952 | 3 | 12 | Both Howe assertions when either defining dimension is zero. Finite columns, derivatives and the conditional head and positivity arguments in all dimensions. Historical chains proof superseded by the same theorem in DB1. Fresh job 4883583, request 963f82db001c442c9f728ef5920e866c. |
| HW2R | 58e9a19b | 1 | 2 | Recheck simple_head and positive_simple after replacing the local chain proof with the common DB1 proof in NativeRallisLength. The uniqueness premise is unchanged. Fresh job 4883671, request 9ee967b78cda47ab9bca35f4878f4769. |
| HW3 | c2c735eaff | 5 | 35 | Compact averaging, reproduction with a fixed vector, finite intertwiner tests for a column and the commuting commutants criterion. Projection from a closed relation is open and onto given the stated admissibility, density and rapid generation. Fresh job 4883662, request 1d335c7488624ddf9968b955e619ed70. |
| HW4A | 7cfc5b59d1 | 1 | 8 | Tower recovery and multiplicity for each allowed pair with the column conditions. Only source recovery needs strictness of source projections. Stability and the separating atlases are explicit. Fresh job 4883784, request 6475fd6bd6db4a269eb6d6397b346a6b. |
| HW5 | 7198567af7 | 4 | 35 | Fischer positivity, the polar moment on finite homogeneous function spaces, the span of invariant moments and the real parameter ball. Full support, right invariance and polar density are explicit in the general argument. Fresh job 4883785, request 374cdeb8ed734498b995be35205d6ca0. |
| HW7 | 7198567af7 | 4 | 18 | Radial formula for complex-valued real linear forms, including the zero space, then vanishing in odd degree and quadratic generation in even degree. Assumes a real matrix action with the identity, orthogonal right translations and a dense polar locus. The classical group verification is separate. Fresh job 4883785, request 0fe08453dd7f4ed19a045494d84f2e36. |
| HW6A | 80937e1dc9 | 6 | 47 | Normalized pair and actual compact creation grades. JointHowe for open Hausdorff targets follows from the compact columns, without strictness. Uniqueness of a maximal kernel, existence with length and nonvanishing, irreducibility for a positive joint quotient of finite length. Both zero-member joint results are unconditional on the oscillator. The full bilinear graph also uses rapid generation. Fresh job 4883861, request 9136305167404adfa0f8750f4a5b2d1f. |
| HW8 | 3a95543bae | 1 | 7 | Coefficient extraction, multiplication and exact quadratic generation in every even degree under the polar and rotation hypotheses (#61). Fresh job 4883888, request e15ce16e079e48e7adb6cea6abf017d7. |
| HW9 | 3a95543bae | 8 | 55 | Classical compact polar factorization, real and complex spans, right invariant inner product and invariant generation for unital adjoint preserving actions (#62). The Hom actions and the quadratic centralizers remain. Fresh job 4883888, request 5db7093d77bc4f0d8e64b4c8f57296cd. |
| HW10 | 483fbd1677 | 4 | 24 | Joint factorization and descent of native closure, simple head for a nonzero full lift and positive irreducibility under columns with no extra length input (#26, #27, #66). Recheck Joint after Descent and Finite after NativeClosure changed. Fresh job 4884056, request c95e4583db66403987875fb641951162. |
| HW11 | db7e8bd3e4 | 10 | 48 | Both compact actions on the classical Hom space, rectangular centralizers, commutation on either phase and exact equality of the pure invariant quadratics with the opposite noncompact symbols (#62). The operator comparison belongs to #63. Fresh job 4884039, request 0c428ba2b6424f4b865ca147d3803898. |
| HW12 | 22f3f0aa28 | 1 | 4 | Both signed leading actions on the full polarization chart. All compact invariant quadratics occur and the normal-order remainder does not raise degree (#62, #63). Fresh job 4884166, request ef31158393804393a5ad1c37d04f6e2d. |
| R108 | 32ac3f5 | 1 | 5 | JAMS 6.10. |
| R109 | 26165ec | 1 | 2 | Definition 6.9 and the first integral quotient. |
| R110 | 8a324bf | 1 | 4 | Joint convergence and the second quotient. |
| R111 | 43feabf | 111 | 543 | Combinatorial and counting targets. Supersedes the rejected R104 request. |
| R114 | 0b0a4af | 2 | 6 | Counting 10.8. |
| R117 | cba8041 | 3 | 23 | Coset, external tensor and even-subgroup induction. |
| R120 | 43feabf | 3 | 33 | Diagonal branches, diagram models and Counting 8.4. |
| THA | b9c7c9f7 | 9 | 42 | Good filtration, admissibility, stability and the ascending chain condition on full smooth lifts at all ranks. Job 4883388 ran out of time before producing evidence. The retry used the same input hash with the updated dependency seed. Job 4883604, request `7f7ecc54cb984edbb7651afda4ca72ff`. No registered field paths on the theorem roots. |
| THB | 87e22dd5 | 1 | 4 | Corrected JAMS 6.12 on the actual integral quotients, including contragredience and the bound for the same witness. Job 4883539, request `425ca0ad14e242d68ab8dafa11a7717f`. No registered field paths on the theorem roots. |
| THC | 7a5a9b7e | 13 | 76 | The trace band, a uniform compact eigenvalue on nonzero factors, Haar detection and strict intersection with one finite range. Job 4883706, request `5c367e030b6149de9cf3460b96286e65`. No registered field paths on the theorem roots. |
| THD | c3fb8425 | 9 | 57 | Compact multiplicity, algebraic quotients, a common polynomial and the descending chain criterion for an equivariant operator on Hom spaces. Job 4883777, request `8fb01a7ba6684092a4498ee1b5b0429d`. No registered field paths on the theorem roots. |
| THE | 967a1871 | 8 | 57 | Dual real axes, signed trace tensor, compact coordinates and finite length from the ascending condition and admissibility on the actual covers. Job 4883891, request `49fc3003460b47289aa0cd38ab50a765`. No registered field paths on the theorem roots. |
| THF | 71e5eb9c | 6 | 30 | Full closure at all ranks, arbitrary input length, both integral quotients, the same projection and the corrected loss. Recheck the six affected modules after discharging the registered length input in NativeClosure and NativeLift, including the alternate proofs, differential comparison and zero-member special case. Job 4883910, request `203ee2804d1b4fa99baff010efe37c24`. No registered field paths on the theorem roots. |
| THG | d9bdb473 | 25 | 120 | Full and integral scalar comparison on both sizes in JAMS 7.10, both orders and downstream applications. Recheck 118 previously recorded declarations after changing the scalar category proof and removing the closure hypotheses in the Rallis chain. The remaining 2 are new. Job 4884028, request `37181bdd0b7e4f7e85b7862c02aae13e`. Reviewed 91 theorem roots. There are no registered paths on 7.10, the order bounds or support_closed. Other uses are bilinear Howe and character independence. The reverse implication of support_iff constructs the entire record, supplying closure by proof. |
| THR | 2c89fc55 | 2 | 7 | After merging the two admissibility arguments, recheck all of ThetaGood and ThetaRadical. The filtration proofs in THA now have the names full_admissible_of_good and full_ascending_of_good. The native full_ascending includes admissibility. THB uses the renamed proofs. Fresh job 4883780, request 0ad90b091aab4ed797a911e52953ec31. |
| I2A | ce4ce03a | 2 | 21 | JAMS 6.3, 6.4, corrected 6.8 and 6.13, and 6.16 on the classical groups. The first radial check was repeated after qualifying a namespace. The final oscillator check uses the corrected weight expansion. |
| I2B | 38ab292c | 1 | 6 | JAMS 7.1 and 7.3 for the block embeddings and the induced integral on completed projective tensors. |
| I2C | f729eddf | 4 | 29 | The linear descent, scalar lift and identification of both radicals by continuous intertwiners in JAMS 7.4. |
| I2D | f729eddf | 2 | 11 | JAMS 7.4 and 7.11 with the corrected ordinary, shifted and smaller-summand tests on those blocks. |
| I2E | 0a16e3e1 | 2 | 8 | JAMS 6.11 with any normalization and general JAMS 6.16 from the Cartan and Iwasawa decompositions at K. |
| I2F | 87757d43 | 7 | 38 | JAMS 6.15 in the conjugate model, admissibility and descent from the Harish-Chandra chain conditions, and comparison with an independently given dual under rapid generation. |
| I2G | 773b5f4a | 3 | 15 | JAMS 6.12, the full coinvariants, exact scope of the closure statement, conjugation on completed tensors and open equivariant projection onto the opposite radical quotient. |
| I2H | 63339719 | 8 | 33 | Smoothness on every one-parameter subgroup by the rank-one formula, the Fréchet and uniform moderate growth conditions and both radical quotients, including categorical descent from two full lifts. |
| I2I | 55a52567 | 3 | 12 | Comparison across all presentations and equivalence to Harish-Chandra length. The corrected bound holds for every extension and exponent. The conditional categorical implication uses only LocalAssumptions.howeClosure. |
| I2J | 5b787600 | 10 | 33 | Algebraic separation, the two descending chain conditions from the opposite ascending conditions, initial spaces, Noetherian polynomial types by null-fibre rotations and finite source generation. |
| I2K | c80cad23 | 13 | 38 | The normalized action on a common polynomial model, finite sums, real axes, compact kernels and Noetherianity for the opposite trace action on both kinds of compact type. |
| I2L | fa114db7 | 12 | 30 | Admissibility and the ascending chain condition on the full lift, closure equivalent to the descending condition and both contragredient integral quotients in corrected JAMS 6.12 without a registered input. |
| I2M | f7c4d56b | 13 | 56 | Uniform Cartan mass estimate, absolute double averages, the diagonal estimate for nonpositive witnesses and the spherical convolution test. The field probe found no registered input in the 45 theorems. |
| I2N | a16e30e7 | 16 | 59 | JAMS 6.15 with the prescribed dual and the same integral as 6.12. [8fea3bce](https://github.com/jiajunma/unipotentrepn/commit/8fea3bce) was checked after integrating the unconditional full-lift proof. The 301 theorem roots in the native integrals chapter have no registered field paths. Job 4884025, request `5b51be22c65c41ae9f00d054a3e37465`. |
| R121 | 3a0de85a | 2 | 11 | Finite test for paper paintings, JAMS 3.2 and 3.4 and Counting 2.10. |
| R122 | 01895a6d | 2 | 13 | Counting 2.23, 2.26 and both parts of 2.28. The packet count is conditional. |
| R123 | 0657d5a7 | 1 | 11 | JAMS 3.9, 3.11, 3.13 and Counting 10.6, 10.7. Exact cells changed by both recolorings. |
| R124 | 6e77ab68 | 1 | 10 | JAMS 12.4 and Counting 2.14, including the actual signed diagrams and unitary groups. |
| R125 | 687e3773 | 3 | 40 | JAMS 6.6 in all six families, including the zero plane and inducing determinant. |
| R126 | 999b5767 | 3 | 29 | JAMS 6.1 and 6.2 on Schwartz space. Rank-one averages, the commutant and extension as continuous linear automorphisms. |
| R127 | 60db355d | 4 | 31 | JAMS 6.1. Smoothness, growth, model existence and transport of the vacuum. The general classification is a definition of the claim. |
| R128 | be4d680b | 4 | 31 | JAMS 6.1. Convergence of Weyl averages, covariance, Fourier inversion and the dense intertwiner in any model. |
| R129 | e5e4a3a9 | 4 | 37 | JAMS 6.1. Extension of test functionals, rapid decay, a continuous inverse and smooth Stone–von Neumann in every dimension. |
| R130 | c8e286f0 | 6 | 52 | JAMS 6.2. Joint smoothness in all finite products of one-parameter subgroups, semidirect product and unique normalized extension on any model. |
| R131 | 70a330c2 | 5 | 16 | JAMS A.5(b). Diagonal factors, the kernel form orbit, and independence of the complement. |
| R132 | fcd750a0 | 6 | 26 | JAMS A.5. The sharp saturation in the real fibre, exceptional centralizer transport and the explicit stabilizer. |
| R133 | 19105f06 | 7 | 40 | JAMS A.4(a,b). Real leading orbits, open projection, density, transitivity and intersection with each slice. |
| R134 | 4999725c | 8 | 25 | JAMS A.6. Extension by zero, the quotient equivalence on kernel forms, surjectivity and (A.9). |
| R135 | b6515774 | 10 | 60 | JAMS A.4(c). Form and real structure on the radical quotient, adjoint sections, explicit centralizer lifts and descent. |
| R136 | 1c25730c | 5 | 27 | JAMS A.4(c). Regularity and realization in the radical quotient and the equivalence of actual orbit sets. |
| R137 | 26086d18 | 6 | 25 | JAMS A.7. Every permitted choice, including the slice, and both directions of the orbit correspondence. Index on the resulting representatives. |
| R138 | c3209719 | 5 | 46 | JAMS §4. Exact equivalence of polynomial descent data and full stabilizer representations. The comparison with algebraic bundles on the variety is separate. |
| AV1 | 79cfaa3530 | 13 | 183 | Definitions 3.1 and 3.2, the simple basis model, PBW varieties, matrix, coefficient and orbit tests. Four projections concern #22–#25 and are inputs. Request 466bf1882c5d45ffb5c01dca422784ae, job 4882975. |
| AV2 | 4420886338 | 4 | 35 | Simple quotients, adjoint exponentials and primitivity. Four matches with the AV1 specifications. Recheck Foundations after replacing three fields by proofs. The remaining projection is #25. Request 3c2d2935074742378291f65d7c8751d9, job 4883135. |
| AV3 | 99dc8ea1f8 | 5 | 47 | Comparison, graded images, matrix entries and the tensor estimate of #25. Rechecked Foundations without an assumption for tensor symbols. All three named specifications matched. Fresh CPU job 4883300, request b7d93f332a6845fe8396cf12a146ad24. |
| AV4 | 09050635c8 | 5 | 65 | Central projection, two shifts, the regular cutoff, finite lifting and category statements. Includes nine input projections, tracked in #28–#36. Fresh CPU job 4883346, request 6c6caffa062840f0a964883028a0c523. |
| AV5 | a605586ead | 5 | 58 | Real exact character, regular injectivity, the two actions and restriction under Verma bases, dominant translates and the formal input of #38. Includes one projection. Fresh CPU job 4883416, request 7f8c7afa013143c094478654c338ec5a. |
| WD1 | 806d8799f7 | 5 | 39 | Counting 6.7. Split test on all ten standard spaces, compatible Cartan operator and half-dimensional planes, including zero. Three fresh requests. |
| WD2 | c58aa7510b | 5 | 33 | Counting 6.8 and the products in 6.9. Top wedges in both quaternionic parities, uniqueness in all ten cases and inertia under orthogonal sums. |
| AV6 | c5e6666aa6 | 6 | 37 | Verma basis, restriction to smaller lattices, real evaluation including #38 at singular parameters, and the finite-length AV union. Fresh job 4883498, request e3c73419f1684e8282aa34c9c25d7a22. Field diagnostics 4883534 on the restriction, evaluation and family theorems (five classes). |
| AV7 | 4f1f85d7ef | 4 | 51 | Counting 3.27, sublattice restriction, the real category and direct Verma inputs #40–#48. Fresh job 4883551, request 1404d2d23d76469f84c70e1b45ad40d7. Field diagnostics 4883570 for the four classes used in 4.4. |
| WD3 | 953dd233df | 8 | 58 | Counting (6.19) and (6.23). Ten standard space products, necessity in the unitary cases, ordinary block actions and a pointwise fixed negative line in B. |
| TY1 | 1e8f68c4fc | 4 | 58 | Counting 7.1–7.3. Marked involutions, paired and single letters, both restricted signs and orbit classification through rank zero. Fresh CPU job 4883568, four requests. Includes the registered permutation action. |
| DB1 | 9851ffaad9 | 16 | 100 | JAMS 7.9 and 7.10 on a fixed doubled group, including the parity range, the scalar quotient, the determinant twists and strictness. Fresh job 4883571, request e871938d554a4f41bc0aacaa390d8a21, snapshot 77e92bbffb505dcd9223de7dbdb0dc23bfb81ee60190a79915a7dba6b8671fce. No build or replay cache hit. Field diagnostics 4883525 on ten declarations. |
| AV8 | a09a612cb3 | 5 | 44 | Equations (3.5), (3.9), integer block support, the cells and singular evaluation. Fresh job 4883590, request 6eb3bb5829ee4164bd575b187a61e8e8. Field diagnostics 4883661 separate linkage, comparison, regular translation and the wall inputs. |
| WD4 | 30c90712ed | 9 | 82 | Counting (6.19) and (6.23) for unitary determinant covers. Signed coordinates, topological coverings of the block images, exact fibres and agreement with the ordinary actions, including empty blocks. |
| TY2 | 10cd58003b | 5 | 59 | Counting 7.1–7.3 and (4.6). Orbit quotients, arbitrary representatives, real, quaternionic and both unitary orbit sums, coroot tests and stabilizers of the compact subspaces. CPU jobs 4883640 and 4883650, five fresh requests including the finiteness instance. |
| DB2 | 804ab6d224 | 4 | 25 | Simultaneous paired integrals and the exact support on the given blocks. Fresh job 4883665, request 505040e0bda54ced804de93145c3be0a, snapshot 4b690044b876583dc82f81a037cc61ec5de72f83db9949393b7276b6e1547628. No build or replay cache hit. Retry after 4883642 ran out of scratch space before inspection. Field diagnostics 4883525 on nine declarations. The proof reconstructing the record in `support_iff` visits the empty fields too. Its right side lists all requirements. `all_orders` and `all_rallis` use only #26, #27 and #37. |
| AV9 | abdbbf2c6b | 4 | 42 | Counting 5.1, support equality at all regular values, ad-nilpotent localization. Fresh job 4883677, request af1f1044151940c3a33b2d5a1dbb548b. Field diagnostics 4883716 for regular_AV, cutoff_span and count on the same source. |
| TY3 | 70ad777da2 | 7 | 47 | Counting (4.6) for type A, #67. Imaginary reflections, the semidirect product for every ordering, uniqueness over the complex units and restriction to the marked stabilizers. Fresh CPU job 4883724. Shared endpoint lemma and updated permutation support API required a new replay of the affected modules. Only final evidence is recorded. |
| WD5 | 7125756645 | 8 | 100 | Counting (6.23), #73. Positive frames, normalized square-root lift, two-cocycle and signed block sum in every signature, including empty summands. No external inputs. |
| DB3 | 20e5896f | 15 | 41 | Constructed normalized sections for (7.21), the two signed integral identities and the direct sum and cokernel comparisons at ordinary convergence. Fresh job 4883790, request d0c88fa787ed48f6b46686c32a42d116, snapshot 101af7ec5b078029db8ea081e6736da184ed8791e17ca1a3f7a1b31105f00f56. No build or replay cache hit. Both instance probes are definition projections of `SmoothPair`. Field diagnostics 4883653 on 14 declarations. Only `theorem_7_12` and `Rows.doubling` reach #26, #27 and #37. Explicit smoothness and generation hypotheses remain as indicated above. |
| AV10 | 0ae8abc19a | 5 | 50 | Left span containment to annihilator inclusion at every dominant character, surviving specialization AV, and regular real match. Fresh job 4883776, request 21e390a8f0e648289ef5aa824ffee3b0. Field checks 4883875 confirm that neither span_to_ideal nor singular_AV uses Duflo. The singular AV calculation also avoids twisting. |
| TY4 | 422c54a07f | 6 | 46 | Counting (4.2), (6.16)–(6.19) and 7.1–7.3, #79. The full imaginary sum, both directions of the coordinate tests, numbered translated strings, the determinant tags and the exact residual signature. Fresh CPU job 4883794, six requests. |
| AV11 | 873a8389da | 29 | 283 | Weyl invariance (#30) at its original specification by adjoint paths and traces. Root lattice integrality and generation (#68) from #28 and #43. All downstream targets of the two changed classes in this chapter are included. Fresh job 4883889, request c4468cb77c38450aace47be76d50ebd1. Diagnostics 4883928 on the four main applications confirm that only the orbit sum field remains in FiniteCharacters. |
| WD6 | 65596e0715 | 9 | 18 | Counting 2.4 and 2.7, #81 to #84. First ledger entries for the existing string operators, Jordan ranks and similarity, label family, principal strings and diagonal tests. This checks the prerequisites only. The comparison with arbitrary triples and the dual group is open. |
| TY5 | 7fc7c8e7f6 | 9 | 87 | Counting 4.2 and 7.1–7.3, #80. Numbered real tori, integral characters, exponentials, differentials and the full family classification by split signs. Fresh CPU jobs 4883902 and 4883926 with the corrected coordinate and sign proofs. |
| DB4 | bc4d5225 | 16 | 49 | Identified (6.5), proved the compact bound on a doubling chart and the twisted induction comparison at μ > 2\|ν\|−κ−m. Fresh job 4883983, request a11ee26d16854661a42101663ecfa941, snapshot ca6c84e1cbd8a5f3cf8130c722bd8ad7bdc431580e38b789e886689386fc33b2. No build or replay cache hit. Rechecked 12 DB3 declarations because the special comparison now factors through the general one and downstream modules depend on it. All 12 statement hashes and axiom lists agree. Field review 4883825 on 19 roots found no registered inputs for 6.7 or 7.5. The same three inputs occur in the two 7.12 results. |
| TY6 | c6d2735c94 | 7 | 77 | Counting 4.2, 6.1, (6.16)–(6.19) and 7.3, #90. The determinant cover, its unique exponential lift, genuine descent on whole families and the two-block criterion including odd and empty ranks. Fresh CPU job 4884060. |
| AV12 | eb50679e43 | 6 | 42 | [Regular output](../../CombUnipotent/Annihilator/Auxiliary.lean) and [summand formula](../../CombUnipotent/Annihilator/ProjectiveValue.lean) at any dominant input. The weight matrix factors through the transpose of the direct Verma matrix on distinct points. The full stabilizer sum still counts repetitions. Conditional on [the top column and block splittings](../../CombUnipotent/Annihilator/ProjectiveInput.lean), #85–#87, with the character inputs. Field review 4884108 found linkage and the top column in both computations, plus virtual orbit characters for cancellation. Fresh job 4884074, request 76358294c7de42aba0f219543cc4c2c7. |
| TY7 | aeb63a0987 | 9 | 68 | Counting 4.2, (4.5), (6.16) and 7.1–7.3, #92. Integral displacement, characterization by the full tensor law, action laws and transport of marks at the common central weight. Fresh CPU job 4884140 with the corrected reindexing and dependent action proofs. |
| WD7 | 54ce86d6e0 | 14 | 135 | Real symplectic double cover, the compact restriction, positive rank connectedness, two signs in rank zero and the action on any given space (#74). The product lift remains in #75. |
| WD8 | acd0e64eef | 6 | 26 | Counting 2.4 and (6.11), #81. Arbitrary complex triples with similar raising operators admit a simultaneous linear equivalence for the raising and neutral operators. The comparison of strings with diagrams remains in #82. |

R121–R124 cover the 45 new example theorems in six modules. Filtering
the combined example manifest at 6e77ab68 leaves no pending targets.
Retain these checks while their reviewed sources and dependencies match.
The initial eight batches contain 748 distinct declarations, including 20
matched statement specifications. The four projections are
`LocalData.siegel`, `LocalData.globalizations`, `LocalAssumptions.rallis`
and `LocalAssumptions.smoothVectors`. A successful replay establishes the
Lean declaration with its binders. It does not discharge an input model or
certify that a paper statement has the same hypotheses.

### Associated cycles in [#16](https://github.com/jiajunma/unipotentrepn/issues/16)

AC4 proves `tangent_criterion` in both directions for smooth complex affine charts. The proof includes the empty fibre. The converse uses only finite type of the source algebra and formal smoothness of the reduced fibre. `tangent_on_cover` proves the criterion for every finite principal cover. This resolves [#54](https://github.com/jiajunma/unipotentrepn/issues/54). The direct proof of 8.10 using polynomial vector fields is independent of this result.

AC5 uses the [string shift](../../CombUnipotent/Orbit/StringShift.lean) on a line or a hyperbolic multiplicity plane. It reduces the individual specializations in [#52](https://github.com/jiajunma/unipotentrepn/issues/52) to finding the skew perturbations and checking their end vectors. Strict coverage on the AC5 tree reached 7914 of 7914 modules. AC4 and AC5 used the same worker with separate fresh requests. The earlier development diagnostics were corrected before the two recorded checks. Receipt jobs 4884201 and 4884202 both completed with exit code zero.

AC3 follows changes to the two scoped instances and the set difference lemma in the port. The impact review found 25 modules including the root. The two instance requests returned definition bodies. Every one of the 35 previously checked targets in the affected modules retained its type hash and axiom list. Fresh replay and receipt generation (jobs 4883979 and 4884043) both exited successfully. Independent Lake job 4884035 built both cover modules on the same revision with no diagnostics in the port.

AC2 proves the polynomial model of 8.4 for any compatible good filtration, including both sheets and the zero quotient. It proves the matching algebraic independence theorem and the two-stage order deduction. The field inspection in job 4883880 used the same revision as AC2, built the regular comparison and checked all eight requested paths. Both 8.7 and 8.9 call `SkewDegenerations.move` through `closure_eq`. The first needs both spaces, the second only the target. The paths for `regular_inclusion`, `Model.lemma_8_8` and `Model.regular_bound` use the target. Both `Model.bounded_of_realizes` and `Model.regular_bound` use `GradedSupport.compare` for source and target. The latter also uses `FockLength.finite`. These checks supplement the statement review.

The regular comparison with a geometric sum in `Model.theorem_8_17` starts at a rank-ideal power bound. `Model.upper_via` assumes an explicit homomorphism satisfying the reduced formula. AC2 records `GeometricMap`, `HomogeneousEvaluation`, `TangentCriterion`, `VoganComparison` and `AlgebraicLength` as proof targets. The [step index](ac_steps.tsv) records the dependence on the real oscillator, smooth quotient, summed weak equality and geometric detection in the paper's application.

## Reusing evidence

1. Check the entry, current issue and replay rows before working. Reuse a
   proof across restatements and follow the remaining scope. A paper revision
   calls for a new comparison of the statement and hypotheses. Repeat the
   kernel check only when its inputs changed or evidence is missing or invalid.
2. Compare each candidate revision with the current sources, including local
   edits. Check the toolchain, dependency pins, build options, owning module,
   transitive imports and any separate specification. Use `lean4hpc impact`
   on changed modules to obtain their downstream users. Review the result
   and include affected owners and specification modules. Treat a changed
   global environment as affecting every batch. A docs-only edit needs only
   the relevant document and reference checks.
3. Pass only reviewed batch IDs and the union of affected modules to
   [Replay.lean](Replay.lean). The program uses this supplied source review.
   It does not infer freshness from a name or a type hash. Leave a batch out
   if its inputs cannot be confirmed. For an unchanged checkout at 43feabf
   with the ledger installed, the command below filters a proposed manifest.
   Replace `-` with a comma-separated list of affected modules when needed.
   Run Lean on a CPU node from the Lean project directory.

```sh
p=blueprint/papers
lean --run "$p/Replay.lean" pending "$p/replays.tsv" R103,R108,R109,R110,R111,R114,R117,R120 - proposed.json >remaining.json
```

4. Submit only the remaining targets. An empty array needs no job. Use
   fresh replay and fresh result review for each new batch. Check the job exit
   and the input versions. A change to a specification or to the requested
   declaration kind is a separate check. Retain the original target records.
5. From an accepted `lean4hpc result` JSON file, generate rows with
   `lean --run blueprint/papers/Replay.lean record BATCH RESULT.json`.
   The tool rejects failed jobs, changed sources, cached replays, unconfirmed
   targets and nonstandard axioms. Review the rows before appending. Record
   the batch, revision and scope here. Link the proof in the blueprint,
   update the concordance and issue, and keep missing cases visible.
