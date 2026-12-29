# Index of Combinatorial Proofs

The [labeled blueprint](https://jiajunma.github.io/unipotentrepn/reader.html) links each statement to a Lean declaration.
The [scope of the proofs](../../blueprint/src/chapters/status.tex) lists the results that still need to be invoked.
For page numbers and corrections to both papers, see the [errata](../../../papers/BMSZ_combinatorial_corrections.md).

## Main Theorems and Scope of the Proofs

| Location | Proof entry points |
|---|---|
| JAMS (2.2) and Theorem 2.1 | [Inputs for each of the ten classes of groups](../../CombUnipotent/Theory/PaperRow.lean), [quotient by isomorphism](../../CombUnipotent/Theory/PaperClasses.lean), [finiteness, counting, and positive definite forms on arbitrary representations](../../CombUnipotent/Theory/PaperTheorem.lean) |
| JAMS §12.1 | [Intersections of central ideals and the Pfaffian](../../blueprint/src/chapters/central_ideals.tex), [both directions of Proposition 12.1](../../blueprint/src/chapters/orthogonal_intertwiners.tex) |
| JAMS p. 90 | [The weakly fair theorem for ordinary unitary groups and its realization for each diagram](../../blueprint/src/chapters/type_a_columns.tex), [a single signature and the residual group](../../CombUnipotent/Theory/TypeAPacketLocal.lean) |
| JAMS §7–10 | [Wavefront induction on the same flag](../../blueprint/src/chapters/family_wavefront.tex), [degenerate principal series for each row](../../CombUnipotent/Theory/FamilyNative.lean), [successive lifts and integral estimates](../../blueprint/src/chapters/induction_step.tex) |

The main theorems above still depend on [registered classical results](../../CombUnipotent/LocalAssumptions.lean) and the models and comparisons for each row.
For example, mixed parity also requires relating the character of the actual induced representation to its values on the wall.

## Old Code

The [old Lean code checklist](lean_audit.md) lists the old hypotheses, gaps in the proofs, and declarations currently in use separately.
The [original program checklist](program_audit.md) lists the conclusions for a single selection, double labels, a specified signature, empty input, and auxiliary checks separately.
The [chapter on the original programs](../../blueprint/src/chapters/original_programs.tex) gives the corresponding proofs.
See [column words and signatures](program_audit.md#from-column-words-to-signature-tables), [original and corrected markings](program_audit.md#original-and-corrected-markings), and [the domain of direct descent](program_audit.md#conditions-for-calling-descent-directly) for the individual functions.

## Real Forms and Nilpotent Orbits

| Location in the paper | Proof entry points |
|---|---|
| Construction §§4.1–4.3 | [Classification of forms and Cartan operators](../../CombUnipotent/Orbit/FormClassification.lean), [signs on Hom](../../CombUnipotent/Classical/HoweTrace.lean), [moment maps](../../blueprint/src/chapters/moment.tex) |
| §9.1, (9.2)–(9.5) | [Existence of compatible homomorphisms](../../CombUnipotent/Cayley/Realize.lean), [uniqueness up to conjugation by the compact group](../../CombUnipotent/Cayley/Labels.lean), [Kostant–Sekiguchi correspondence](../../CombUnipotent/Cayley/Correspondence.lean) |
| (9.8)–(9.12) and Lemma 9.2 | [Classification of graded orbits](../../CombUnipotent/Moment/Classification.lean), [row-by-row comparison within the same complex orbit](../../CombUnipotent/Cayley/Fixed.lean), [geometric descent](../../CombUnipotent/Moment/Extract.lean) |
| §9.6 and Appendix A | [Induction of complex orbits](../../blueprint/src/chapters/complex_induction.tex), [real orbits and multiplicities](../../blueprint/src/chapters/real_induction.tex), [open intersection condition and integral cycles](../../CombUnipotent/Orbit/GeometricMap.lean) |
| §12.2 | [Three-box test and tensor conventions](../../../papers/BMSZ_unitary_12_5.md), [conclusions given the representation-theoretic inputs](../../CombUnipotent/Unitary/Construction.lean) |

In (9.5), the representative on the real side is $iE$. The row-by-row formulas use $E$ to compute the primitive forms on the real side,
and $X$ to compute the quotients of kernels by images on the graded side. These two sets of multiplicities agree for every compatible homomorphism.
The representation-theoretic comparison of wavefront cycles and weak associated cycles also requires the Schmid–Vilonen theorem.

## Counting

| Topic | Proofs and source code |
|---|---|
| Layer-by-layer deletion and uniqueness on each side in Definitions 2.8 and 2.24 | [Equivalence between painting in the paper and PBPSet](../../CombUnipotent/CountingProof/PaperPainting.lean) |
| Lemma 2.7, (6.14)–(6.19), and type A counting | [Parity of strings](../../CombUnipotent/CountingProof/StringParity.lean), [rank and relevance](../../CombUnipotent/CountingProof/AConditionsRank.lean), [valid inputs and the nonzero criterion](../../CombUnipotent/CountingProof/AConditionsCount.lean) |
| Definition 8.5, Lemma 9.2, and Proposition 9.3 | [Necessity of the dot diagram condition](../../CombUnipotent/CountingProof/RawCountExact.lean), [error by signature](../../CombUnipotent/CountingProof/PaperOvercount.lean), [recovery of blocks from lengths and markings](../../CombUnipotent/CountingProof/BlockSignsInduction.lean) |
| Type M signs for arbitrary selections | [The two kinds of first pairs and the fibers of misread labels](../../CombUnipotent/CountingProof/SelectedTagPairs.lean) |
| Type D inducing subgroup in Proposition 8.2 | [Stabilizers and multiplicities](../../blueprint/src/chapters/branching.tex), [independent signature recurrence](../../CombUnipotent/CountingProof/SplitZero.lean) |
| Cartan representatives in Propositions 8.1–8.2 | [Matrix calculations](../../blueprint/src/chapters/matrix_orbits.tex), [integral root systems and double cosets](../../blueprint/src/chapters/integral_cartans.tex), [precise scope of the hypothesis on the system of representatives](../../CombUnipotent/Cartans/RepresentativeIff.lean) |
| Proposition 10.2 and Lemma 10.3 | [Arbitrary selection sets](../../blueprint/src/chapters/pair_shift.tex), [first column in type C](lemma_10_3_C.md), [first column in type M](lemma_10_3_M_shape_shifting.md) |
| Descent and recovery in Propositions 10.8–10.10 | [Images and preimages for arbitrary selections](../../blueprint/src/chapters/selected_descent.tex), [complete row-length criterion for the endpoint rule](../../CombUnipotent/MYD/EndpointShapeTail.lean) |
| Coefficientwise correction to Proposition 10.11 | [Primitive pair criterion](../../CombUnipotent/CountingProof/PrintedRecurrence.lean), [uniqueness of the shift](../../CombUnipotent/CountingProof/ShiftRigidity.lean), [iteration formula](../../CombUnipotent/CountingProof/CMPrimitiveIteration.lean) |
| Proposition 10.12 | [Decomposition of the descent image by signature and tail class](../../CombUnipotent/CountingProof/CMPrimitive.lean) |
| Type B balanced step in Proposition 10.11 | [Double descent fibers](B_balanced_fiber_structure.md), [aggregation by label](balanced_double_descent_theorem.md) |
| Type D balanced step in Proposition 10.11 | [Single-cell swap](../swap_b0_cell_detailed.md), [aggregation of RC fibers](../RC_aggregate_detailed.md), [recurrence for the total count](../card_PBPSet_D_balanced_step_proof.md) |
| Counts and signatures for each type | [Cardinalities](../../blueprint/src/chapters/counting.tex), [signature coefficients](../../blueprint/src/chapters/signature_counts.tex), [quaternionic cases](../../blueprint/src/chapters/quaternionic.tex) |

To start with the actual cell-by-cell painting, read [type A box functions](../../CombUnipotent/CountingProof/APaper.lean), [the bad parity part](../../CombUnipotent/CountingProof/BadPaper.lean), [starred types](../../CombUnipotent/CountingProof/QuaternionicPaperInput.lean), [six types and two shapes](../../CombUnipotent/CountingProof/PaperFamily.lean), and [two counting entry points](../../CombUnipotent/CountingProof/PaperCount.lean) in order.
[Error by signature](../../CombUnipotent/CountingProof/PaperOvercount.lean) gives the consequences of omitting the common dots.
[Complex groups §2.9](../../CombUnipotent/CountingProof/APaperComplex.lean) gives the count for each complex orbit.

The [note on finiteness](../pitfalls_fintype.md) provides additional details on constructing finite types by shape in Lean.

## Associated Cycles

[When the full AC determines the parameter](ac_injectivity.md) gives necessary and sufficient conditions on row lengths, constructions of collisions, and a fixed-signature test for the six types of good parity.
The [criterion using only special paintings](ac_injectivity.md#a-fixed-signature-criterion-comparing-only-special-paintings) gives a termwise decoding and an [executable check](../../CombUnipotent/MYD/ChoiceReport.lean) at a fixed signature.

- [Unified marked diagrams](../../CombUnipotent/MYD/StarMarkLabels.lean), [test for each signature](../../CombUnipotent/MYD/FixedACReport.lean), and [external inputs required for representation packets](../../CombUnipotent/MYD/ACUniformPacket.lean)
- [Truncation, augmentation, twisting, and lifting in Section 9](../../blueprint/src/chapters/nonvanishing.tex), [composite lifts in Section 10](../../blueprint/src/chapters/matching.tex), and [correction for positive defect in starred types](../../CombUnipotent/MYD/StarMarkErratum.lean)
- [First-pair selection square](../../CombUnipotent/MYD/FirstPrimitiveSquare.lean), [balanced lifting](../../CombUnipotent/MYD/BalancedTheta.lean), and [support and recovery in (11.33)](../../CombUnipotent/MYD/CMDescentTotalRecovery.lean)

[Mixed parity, twisting, and strong AC](mixed_ac.md) gives families of collisions for ordinary types and the precise boundary for orthogonal families with compact residual group.

The [Section 11 index](BMSZ_section11.md) gives the correspondence between the paper and the Lean definitions.

- [Cardinality for a fixed real form](../../CombUnipotent/MYD/FixedFormCount.lean), [direct count of marked diagrams](../../CombUnipotent/MYD/MarkedCountFull.lean), and [count for each orbit](../../CombUnipotent/MYD/MarkedProductFibre.lean)
- [Four-row condition in Lemma 11.10](../../CombUnipotent/MYD/TailRecovery.lean), [necessary and sufficient conditions for recovery](../../CombUnipotent/MYD/SharpTailRecovery.lean), and [construction of the two families for positive and negative truncation](../../CombUnipotent/MYD/RepeatedRows.lean)
- [Recursive algorithm](../../blueprint/src/chapters/algorithm.tex) and [first term and sign bijection in Lemma 11.1](lemma_11_1_proof.md)
- [Full sequence of tail columns](../../blueprint/src/chapters/tail.tex) and [recovery from double descent](../../blueprint/src/chapters/recovery.tex)
- [Two-step formulas](../../blueprint/src/chapters/lemma_11_5.tex) and [nonvanishing](../../blueprint/src/chapters/nonvanishing.tex)
- [Lemma 11.9 and the crossing case](../../blueprint/src/chapters/quasi.tex) and [conditions for injectivity and bijectivity](../../blueprint/src/chapters/main_bijection.tex)
