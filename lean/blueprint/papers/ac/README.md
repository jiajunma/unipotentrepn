# Associated cycles for the classical real groups

[Paper concordance](../README.md) · [Verification ledger](../VERIFICATION.md) · [JAMS article](https://doi.org/10.1090/jams/1082) · [Corrections](../../../../papers/BMSZ_correction.tex)

This is a natural-language proof companion to the [graded comparison](../AC.md). It treats associated cycles (AC) of Harish-Chandra modules, their weak cycles and the parabolic induction needed in §§9–10. Formal proof status is recorded independently in [entries.tsv](../entries.tsv). A proposed declaration on these pages is a target for future work.

## The question that determines the route

Fix a complex nilpotent orbit $\mathcal O'$ and a bounded source representation. For a good filtration we know the support and the successive reduced layers of its symbol module. We need the **individual** ranks on each top compact-complex orbit of the normalized induction in Proposition 9.5. A statement about the largest complex orbit or the sum of ranks loses information needed in 10.5. The application to 10.2 retains the stabilizer representations until the last positivity test.

Start with the [good filtrations and cycle construction](../AC.md#ac01-source-and-symbols) and [the two meanings of support](../AC.md#ac05-the-two-support-conditions). For induction use the following division of the proof.

| Task | Statement to establish | Current mathematical text |
|---|---|---|
| [#49](https://github.com/jiajunma/unipotentrepn/issues/49), [#151](https://github.com/jiajunma/unipotentrepn/issues/151) and [#190](https://github.com/jiajunma/unipotentrepn/issues/190) | Convert a graded support bound to the annihilator bound for the full classical groups. | [Proof P1–P7](annihilator.md), using the algebra of [#299](https://github.com/jiajunma/unipotentrepn/issues/299). |
| [#335](https://github.com/jiajunma/unipotentrepn/issues/335) | Compute the scaled action on the actual compact-finite sections, including the action of the whole linear factor. | [Proof C1–C8](compact.md), including the second Levi factor and a singular parameter. |
| [#336](https://github.com/jiajunma/unipotentrepn/issues/336) | Compare the order of the two specializations in the equivariant group and read the result on any common closed support. | [Proof S1–S4](specialization.md) |
| [#337](https://github.com/jiajunma/unipotentrepn/issues/337) | Construct the full complex incidence and separate the local branches over the induced top stratum. | [Proof G1–G7](eigenflags.md), with the corrected complex table and the flags of [#352](https://github.com/jiajunma/unipotentrepn/issues/352). |
| [#338](https://github.com/jiajunma/unipotentrepn/issues/338) | Identify the branches lying in the specified symmetric family and compute the special length. | [Proof D1–D5](signed.md) and the [signed rules](../../../CombUnipotent/Orbit/InductionCycle.lean). |
| [#284](https://github.com/jiajunma/unipotentrepn/issues/284) and [#17](https://github.com/jiajunma/unipotentrepn/issues/17) | Obtain the fixed-flag support inclusion before choosing a cutoff, then prove (9.38) and apply it in 10.5. | [G2](eigenflags.md#g2-the-family-before-any-rank-cutoff) gives [the required inclusion](../../../CombUnipotent/LeviExtension/InducedBound.lean) before a cutoff. [D5](signed.md#d5-the-complete-formula) gives (9.38). Compare [the existing conditional theorem](../../../CombUnipotent/LeviExtension/Induced.lean). |
| [#347](https://github.com/jiajunma/unipotentrepn/issues/347) | Refine the weak formula to the full stabilizer class. | [Proof R1–R5](stabilizer.md), independent of the proof of the weak formula. |
| [#356](https://github.com/jiajunma/unipotentrepn/issues/356), [#164](https://github.com/jiajunma/unipotentrepn/issues/164) and [#17](https://github.com/jiajunma/unipotentrepn/issues/17) | Compute the double geometric rank at each signed orbit for arbitrary source fibres. | [T1–T6](doubling.md) prove 10.3–10.5, including both determinant terms and the two possible intermediate signatures in the second excess-one case. |
| [#357](https://github.com/jiajunma/unipotentrepn/issues/357) | Prove the equality of all three cycles for good sizes zero and one on the actual covers. | [T7](doubling.md#t7-sizes-below-the-doubling-range) proves this case of 10.2 by finite averaging. |
| [#16](https://github.com/jiajunma/unipotentrepn/issues/16) | Pass from two inequalities to equality in 10.2. | [AC19–21](../AC.md#ac19-the-range-and-the-quotient-chain), [#307](https://github.com/jiajunma/unipotentrepn/issues/307) and [#341](https://github.com/jiajunma/unipotentrepn/issues/341) |

The two parameters on these pages are the PBW variable $t$ and the scaled split character $s$. Signature letters in the paper have their original meaning. In §9.6 the integer $\kappa$ is the **complex** dimension of the isotropic space. The quaternionic linear factor has size $\kappa/2$. The constraints are $\kappa>0$, $\kappa\ge c_2(\mathcal O')$ and even $\kappa$ in quaternionic type. The source may be zero. No irreducibility assertion about a module after forgetting the compact group is needed for the specialization argument.

The article compares weak cycles through wavefront cycles. [#17](https://github.com/jiajunma/unipotentrepn/issues/17) also tracks the independently stated Appendix A.3. A direct calculation of (9.38) on symbols can bypass that comparison for §§9–10 while leaving the separate distribution theorem to its own proof.
