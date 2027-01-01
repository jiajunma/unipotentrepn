# BMSZ papers and corrections

## Corrections to the published articles

Each English note follows the page and equation numbers of the linked journal edition. The LaTeX files compile independently with two runs of pdfLaTeX.

| Article | LaTeX | PDF |
|---|---|---|
| [JEMS, Counting and reduction](https://doi.org/10.4171/JEMS/1609) | [Source](BMSZ_JEMS_correction.tex) | [Corrections](BMSZ_JEMS_correction.pdf) |
| [JAMS, Construction and unitarity](https://doi.org/10.1090/jams/1082) | [Source](BMSZ_JAMS_correction.tex) | [Corrections](BMSZ_JAMS_correction.pdf) |

## Counting and reduction revision for arXiv

The [marked draft](BMSZ1/BMSZ1.pdf) uses the arXiv layout and JEMS numbering. The last page summarizes the corrections. For a clean copy, replace `\correctionmarktrue` with `\correctionmarkfalse` in the [source](BMSZ1/BMSZ1.tex).

The [full proof of Proposition 9.3 in type $\widetilde C$](BMSZ1/notes/BMSZ1-Prop93-Ctilde.pdf) has its own [source](BMSZ1/notes/BMSZ1-Prop93-Ctilde.tex). The [Overleaf archive](BMSZ1/BMSZ1-Overleaf.zip) contains both sources. Compile `BMSZ1.tex` and the note in `notes/` independently with pdfLaTeX.

## Questions on the corrections

### JAMS

The [four-page correction sheet](BMSZ_JAMS_correction.pdf) gives the proposed changes to the published text. The [review](BMSZ_JAMS_review.pdf) ([LaTeX](BMSZ_JAMS_review.tex)) groups the 46 original questions by argument. Select a number on the first page to see why a change is needed or why the printed version stands.

| Journal passage | Decision and supporting argument |
|---|---|
| Definition 3.14 and Lemma 4.3 | [Check the whole interval in type $D$. Specify the orthogonal decomposition.](BMSZ_JAMS_review.pdf#page=2) |
| Sections 4, 6, 8 and 9 | [Keep the adjoint and central character. Track the polarization and the two vacuum characters.](BMSZ_JAMS_review.pdf#page=3) |
| Lemma 6.8 through Theorem 7.12 | [Correct the joint estimate and separate the two convergence bounds.](BMSZ_JAMS_review.pdf#page=4) [The boundary example leaves the abstract identity (7.7) open outside the corrected range.](BMSZ_JAMS_review.pdf#page=5) |
| Sections 8 and 9 | [Correct the filtration and define the signed truncation directly.](BMSZ_JAMS_review.pdf#page=6) [Move only $C^*$ after (9.35) and retain the signed lists.](BMSZ_JAMS_review.pdf#page=7) |
| (9.35) and Lemma 10.3 | [When can $\delta_0$ be odd?](BMSZ_JAMS_10_3.pdf) The complex case $\star'=C^*$ allows odd values. The signed diagrams in Theorem 10.9 force even values. [LaTeX](BMSZ_JAMS_10_3.tex) |
| Lemma 10.4 through Lemma 10.8 | [Keep the equality in 10.4 and specify the summand for injectivity.](BMSZ_JAMS_review.pdf#page=7) [Use (4.18) for general fibers and positivity to separate the determinant choices.](BMSZ_JAMS_review.pdf#page=8) |
| Section 11 | [Restrict Lemma 11.10. Retain its use in 11.13 and the notation defined on the left of (11.24).](BMSZ_JAMS_review.pdf#page=9) |
| Theorem 12.5 and Appendix A | [Specify the second tensor action and retain the recursion.](BMSZ_JAMS_review.pdf#page=10) [Only the index of the stabilizer and a nonnegative kernel dimension are needed in the appendix.](BMSZ_JAMS_review.pdf#page=12) |

### JEMS

The [reader's note](BMSZ_review_decisions.pdf) ([LaTeX](BMSZ_review_decisions.tex)) records which formulas stand, which changes correct the text and which additions only supply proof details. The marked pages refer to the JEMS review copy with deletions visible. Use the proposition number to locate a passage in a different edition.

| JEMS reference | Marked pages | Decision |
|---|---|---|
| [Proposition 8.6, pp. 80–81](BMSZ_review_decisions.pdf#page=1) | 82 | The journal shorthand $(\mathcal O'_b,\mathcal O'_b)$ counts each equal pair of rows once in each entry. The revised draft writes $\widetilde\tau_b=(\tau_{L,b},\tau_{R,b})$ using (8.4)–(8.5). The separate induction for $\mathcal C_b$ goes directly to $W'_{n_b}$. |
| [Proposition 8.2 and §8.3](BMSZ_review_decisions.pdf#page=1) | 74, 76–79, 81 | Use $W_c$ in type $D$. Keep the type I constituent in (8.10) and the subscript I off the diagonal in type $\widetilde C$. |
| [Corollaries 2.2 and 5.4, Proposition 3.33 and Lemma 3.35](BMSZ_review_decisions.pdf#page=2) | 6–7, 35–36, 53–54 | Use $\nu=\check h_{\check{\mathcal O}}/2$ for (3.13)–(3.14) and both corollaries. State the isomorphism once with $\cong$. The argument by maximality of $I_\nu$ stands. |
| [§10.5 and Corollary 10.10](BMSZ_review_decisions.pdf#page=3) | 98–99, 101–102 | Use (2.12) for the bounds. In type $D$ keep $r_2=r_3>0$ and the pair $(r,c)$ in row $c_1(\jmath)+1$. Check $\mathcal P(i,1)\in\{r,d\}$ for every $c_1(\jmath)<i\le c_1(\imath)$. The tail recovery argument is supplementary. The one-row $C^*$ formula needs $r_1=2k+1$. |
| [Proposition 10.11 and proof of Proposition 10.2](BMSZ_review_decisions.pdf#page=3) | 103–104 | Use $c_1(\mathcal O)-2k$ in both exponents. Keep both $\mathrm{PBP}_\star$ subscripts and explain the passage to a fixed group. |

## Blueprint references and earlier notes

| Work | Edition used for all references |
|---|---|
| Construction and unitarity | [JAMS, DOI 10.1090/jams/1082](https://doi.org/10.1090/jams/1082), published online 21 September 2026. Page numbers start at 1. |
| Counting and reduction | [arXiv 2205.05266v4](BMSZ_counting_reduction_v4.pdf) |

The earlier [combined corrections](BMSZ_correction.pdf) follow v4 for *Counting and reduction*. Equations (3.23) and (3.24) in v4 correspond to (3.13) and (3.14) in JEMS.
The [combinatorial notes](BMSZ_combinatorial_corrections.md) give examples and links to the Lean proofs.
The [geometric comparison of associated cycles](../lean/blueprint/papers/AC.md) traces the good filtration, the two kernel contributions, the corrected summation and the remaining [proof issues](../lean/blueprint/papers/ac_steps.tsv).
The [one-page integral correction](BMSZ_integral_correction.pdf) is the second page of the combined note.
The [proofs of the estimates](BMSZ_estimate_proofs.pdf) include the quaternionic counterexamples on pages 8 and 9.
The [note on Theorem 12.5](BMSZ_unitary_12_5.md) compares the two tensor actions on p. 91. For the conjugated second factor the original recursion works under the stated hypotheses. The ordinary tensor action requires a smooth dual.

The local filename `BMSZ_construction_unitarity.pdf` is reserved for the journal copy.
The [archived preprint](BMSZ_construction_unitarity_v6.pdf) has different page and equation numbers.
Use the journal edition when checking a proposed correction, including the signs in Section 4 and the statements in Section 11.
