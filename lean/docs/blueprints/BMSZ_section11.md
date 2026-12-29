# Combinatorial proofs for Section 11 of Construction

This document follows the order of pages 74–87 of the [published JAMS version](https://doi.org/10.1090/jams/1082).
The [errata](../../../papers/BMSZ_combinatorial_corrections.md) list the corrected formulas and their ranges of applicability.
The [legacy code checklist](lean_audit.md) explains how to distinguish general lemmas from propositions about actual parameters.
The [AC injectivity theorem and proof for all six types](ac_injectivity.md) give necessary and sufficient conditions over all ordered signatures and distinguish the conclusions concerning monomiality, fixed signatures, and representation packets.

## Guide to theorems and proofs

In type B we combine the two labels, and M denotes the paper's $\widetilde C$. We first state the results for dual orbits of good parity.

| Paper | Conclusions and conditions | Lean proof |
|---|---|---|
| Lemma 11.1 | The BV orbit has at most one column, the first-pair formula, and the bijection with a determinant bit | [OrthogonalBase](../../CombUnipotent/MYD/OrthogonalBase.lean) |
| Lemma 11.2 | Bijection from first pairs for $C^*$ to pairs of nonnegative even integers | [QuaternionicBase](../../CombUnipotent/CountingProof/QuaternionicBase.lean) |
| Lemma 11.3, Proposition 11.4 | The full tail column of the original partition, the image, inverse map, and signature of double descent | [AlgorithmTail](../../CombUnipotent/MYD/AlgorithmTail.lean), [BDImage](../../CombUnipotent/MYD/BDImage.lean), [BDInverse](../../CombUnipotent/MYD/BDInverse.lean) |
| Lemmas 11.5, 11.6, Proposition 11.7 | Two formulas for integral cycles and three first-pair formulas. The two split branches have disjoint supports and coefficients equal to one | [IntegralBranches](../../CombUnipotent/MYD/IntegralBranches.lean) |
| Proposition 11.8 | Multiplicity-freeness, nonvanishing, and nonvanishing conditions for the two truncations | [OrthogonalTests](../../CombUnipotent/MYD/OrthogonalTests.lean), [CycleWidth](../../CombUnipotent/MYD/CycleWidth.lean) |
| Lemmas 11.9, 11.10 | Obstruction to twists of opposite signs, exact criterion for recovering the tail signature | [Crossing](../../CombUnipotent/MYD/Crossing.lean), [SharpTailRecovery](../../CombUnipotent/MYD/SharpTailRecovery.lean) |
| Lemma 11.11, Proposition 11.12 | Recovery of the determinant bit and the $\varepsilon$ of the painting for general B and nonempty D | [Determinant](../../CombUnipotent/MYD/Determinant.lean) |
| Lemmas 11.13, 11.14, Proposition 11.15 | Quasi-distinguished orthogonal inputs, construction and inversion of the actual map | [BDQuasiInjection](../../CombUnipotent/MYD/BDQuasiInjection.lean), [BDQuasiImage](../../CombUnipotent/MYD/BDQuasiImage.lean) |
| Proposition 11.16 | Descent images and unique preimages for C and M. Empty M descends precisely to empty B⁺ | [CMImage](../../CombUnipotent/MYD/CMImage.lean), [CMDescentTotal](../../CombUnipotent/MYD/CMDescentTotal.lean) |
| (11.24)–(11.29) | When the first pair is a primitive pair, a bijection of marked diagrams across signatures, a commutative square, and recovery of integer coefficients | [FirstPrimitiveSquare](../../CombUnipotent/MYD/FirstPrimitiveSquare.lean) |
| (11.30)–(11.33) | In the balanced case the two branches have disjoint supports, and the second signature occurs if and only if the tail symbol after descent is d | [BalancedTheta](../../CombUnipotent/MYD/BalancedTheta.lean), [CMDescentTotalRecovery](../../CombUnipotent/MYD/CMDescentTotalRecovery.lean) |
| Proposition 11.17 | Nonvanishing and signature recovery for general C and M, bijection in the quasi-distinguished case | [CycleNonzero](../../CombUnipotent/MYD/CycleNonzero.lean), [DescentSignature](../../CombUnipotent/MYD/DescentSignature.lean), [CMQuasi](../../CombUnipotent/MYD/CMQuasi.lean) |
| Propositions 11.18–11.19 | Actual shapes, all choices, and descent signatures for the quaternionic types | [QuaternionicExtended](../../CombUnipotent/CountingProof/QuaternionicExtended.lean), [QuaternionicDescent](../../CombUnipotent/CountingProof/QuaternionicDescent.lean) |
| Propositions 11.20–11.21, Lemma 11.22 | Single descent, double descent, and row-by-row recursion for the quaternionic types | [Quaternionic](../../CombUnipotent/CountingProof/Quaternionic.lean), [QuaternionicCycle](../../CombUnipotent/CountingProof/QuaternionicCycle.lean) |
| Deduction of Propositions 4.10–4.13 | Marked diagrams and signature fibers for a fixed real form, with geometric identifications listed separately | [FixedForm](../../CombUnipotent/MYD/FixedForm.lean), [FixedFormCount](../../CombUnipotent/MYD/FixedFormCount.lean), [QuaternionicExtended](../../CombUnipotent/CountingProof/QuaternionicExtended.lean) |

## Correspondence table for definitions

| Paper | Lean declaration | Status |
|-------|-----------------|--------|
| Def 9.3 (MYD) | `ILS = List (Z x Z)` | formalized |
| Eq (9.11) Sign | `ILS.sign` | formalized |
| §9.5 p. 66, swapped auxiliary signature | `ILS.firstColSign` | formalized |
| Eq (9.17) sign twist | `ILS.twistBD` | formalized |
| Eq (9.18) involution T | `ILS.charTwistCM` | formalized |
| Eq (9.19) T^2=id | `charTwistCM_involutive` | proved |
| Eq (9.20) augment | `ILS.augment` | formalized |
| Eqs (9.21)–(9.22) truncate | `ILS.truncate` | formalized |
| (9.26)–(9.29) Truncation | [Typed truncation and forgetting marks](../../blueprint/src/chapters/nonvanishing.tex) | In types B and D, signed truncation descends for all markings only when the truncation amount is zero |
| (9.31) Defect | [TypedThetaTarget](../../CombUnipotent/MYD/TypedThetaTarget.lean), [StarMarkErratum](../../CombUnipotent/MYD/StarMarkErratum.lean) | Augmentation uses $(\delta,\delta)$, with $\delta=0$ for a good lift |
| (9.32) Exponent | `ILS.thetaLift_{DC,CD,BM,MB}` | $B\to M$ uses $(p'-q'+1)/2$, including both split branches |
| §9.5 Single-step coefficients | [ThetaCoeff](../../CombUnipotent/MYD/ThetaCoeff.lean) | Partial inverse and kernel for a fixed source signature, injectivity criterion independent of the recursive labels |
| Eq (11.2) AC recursion | `AC.step`, `AC.fold` | formalized |
| Eq (3.3) signature | `PBP.signature` | formalized |
| Eq (3.6) epsilon | `PBP.epsilon` | formalized |
| §11.2 Full tail column | `PBP.paperTailSymbols`, `PBP.paperTailSymbol` | formalized |
| tailContrib | `DRCSymbol.tailContrib` | formalized |
| §11.2 Tail column signature | `PBP.paperTailSignature` | formalized |
| gamma_tau | `PBP.paperGammaTau` | formalized |
| Sign preservations | `charTwistCM_sign`, `twistBD_sign`, ... | proved |
| theta lift sign (std) | `thetaLift_{CD,DC,MB,BM}_sign{,_std}` | proved |
| theta lift sign (split) | `thetaLift_{DC,BM}_sign_split` | proved |
| AC base sign | `AC.base_sign` | proved |
| AC step sign (all 5 types) | `AC.step_sign_{D,Bplus,Bminus,C,M}` | proved |

---

## Lemma 11.3 and Proposition 11.4

First take the [full tail column](../../blueprint/src/chapters/tail.tex). Type B has one extra cell, and type D uses
an interval condition to determine whether to repaint a cell. Matched dots do not occur in the tail column. The last cell is the greatest element in the layer ordering,
so ε = 0 is equivalent to the last cell being d, and p_t = 0 is equivalent to the last cell being s.
Each cell contributes a nonnegative amount to q_t, and only r contributes zero, so q_t = 0 is equivalent to the entire column consisting of r's.
This is the statement of Lemma 11.3 on page 77 of JAMS. In the example [s,r], the last cell is r, but q_t = 2.

[Double descent and recovery](../../blueprint/src/chapters/recovery.tex) corresponds to
`DualPart.prop_11_4` and `DualPart.prop_11_4_coordinates`.

## Lemmas 11.5–11.6 and Propositions 11.7–11.8

The common exponent for the two steps is (p_t − q_t)/2. See [formulas and signs](../../blueprint/src/chapters/lemma_11_5.tex).
When the first step has multiple branches, the next step acts term by term. If both split branches are nonempty, their first entries have different absolute values.
The explicit [proof for extended parameters](../../blueprint/src/chapters/nonvanishing.tex) uses
`DualPart.lemma_11_5_a`, `DualPart.lemma_11_5_b`, `DualPart.prop_11_7_split`
and `DualPart.prop_11_8`, and handles inputs with fewer than two steps separately.

## Corrections to Lemmas 11.9–11.10

If $r_2=r_3>0$, applying Lemma 11.9 after double descent requires $r_3>r_5$.
Under the original truncation comparison hypotheses, even without any additional row-length hypothesis, the tail signatures are equal if and only if $c$ occurs in both tail columns or in neither.
The [proof of the exceptional patterns](../../blueprint/src/chapters/quasi.tex) treats both positive and negative truncations,
giving a whole family of constructions for each case in both types B and D. Lemma 11.13 already assumes quasi-distinguishedness and is unaffected by this correction.
