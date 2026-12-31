# BMSZ papers and corrections

## Corrections to the published articles

Each English note follows the page and equation numbers of the linked journal edition. The LaTeX files compile independently with two runs of pdfLaTeX.

| Article | LaTeX | PDF |
|---|---|---|
| [JEMS, Counting and reduction](https://doi.org/10.4171/JEMS/1609) | [Source](BMSZ_JEMS_correction.tex) | [Corrections](BMSZ_JEMS_correction.pdf) |
| [JAMS, Construction and unitarity](https://doi.org/10.1090/jams/1082) | [Source](BMSZ_JAMS_correction.tex) | [Corrections](BMSZ_JAMS_correction.pdf) |

## Questions on the corrections

The [reader's note](BMSZ_review_decisions.pdf) ([LaTeX](BMSZ_review_decisions.tex)) records which formulas stand, which changes correct the text and which additions only supply proof details. The marked pages refer to the JEMS review copy with deletions visible. Use the proposition number to locate a passage in a different edition.

| JEMS reference | Marked pages | Decision |
|---|---|---|
| [Proposition 8.6, pp. 80–81](BMSZ_review_decisions.pdf#page=1) | 82 | Keep $\widetilde\tau_b=(\mathcal O'_b,\mathcal O'_b)$. Count each equal pair of rows once in each entry. The separate induction for $\mathcal C_b$ goes directly to $W'_{n_b}$. |
| [Proposition 8.2 and §8.3](BMSZ_review_decisions.pdf#page=1) | 74, 76–79, 81 | Use $W_c$ in type $D$. Keep the type I constituent in (8.10) and the subscript I off the diagonal in type $\widetilde C$. |
| [Corollaries 2.2 and 5.4, Proposition 3.33 and Lemma 3.35](BMSZ_review_decisions.pdf#page=2) | 6–7, 35–36, 53–54 | Use $\nu=\check h_{\check{\mathcal O}}/2$ for (3.13)–(3.14) and both corollaries. State the isomorphism once with $\cong$. The argument by maximality of $I_\nu$ stands. |
| [§10.5 and Corollary 10.10](BMSZ_review_decisions.pdf#page=3) | 98–99, 101–102 | Use the pair in (2.12) for the column bounds. The tail recovery argument is supplementary. The one-row $C^*$ formula needs $r_1=2k+1$. |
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
