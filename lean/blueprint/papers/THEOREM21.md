# JAMS Theorem 2.1 · Unitarity in Table 2.1

[Read the proof](https://bmsz-proof-atlas-95.hoxide.chatgpt.site/jams21.html) · [Print the argument](https://bmsz-proof-atlas-95.hoxide.chatgpt.site/jams21.pdf) · [Published article](https://doi.org/10.1090/jams/1082) · [Corrections](../../../papers/BMSZ_JAMS_correction.tex) · [Formal target #707](https://github.com/jiajunma/unipotentrepn/issues/707)

**Claim.** For every real group in Table 2.1 and every nilpotent orbit of its indicated dual, each member of (2.2) carries a continuous, positive definite, invariant Hermitian form. The completion is an irreducible unitary representation of the specified group. The group includes its components and covering kernel. Keep only the genuine sector in the two covered rows.

**Status.** This is the written proof for mathematical review. The formal theorem remains conditional, state H in the [concordance](entries.tsv#L2). The declaration index and the [verification ledger](VERIFICATION.md) have separate scopes. In particular, a proof that compares two formulations of the target leaves the actual positivity assertion to prove.

## Start at chapter 8

Read [the statement, parameter and proof by families](../src/chapters/written_unitarity.tex) through the conclusion on (2.2). The separate application at the end can be skipped. Section 8.2 constructs the strings of the given neutral element and checks the shift by the half-sum of positive roots. The ideal is defined using the full matrix group. Averaging on finite word spaces shows that the sum of the proper stable ideals over the character is proper. This argument also works when the orthogonal group permutes central characters. The dual complex groups supply parameters only.

[Chapter 41](../src/chapters/written_rankclosure.tex) proves the bridge between (2.2) and the rank tests on the symbols. [NC1–NC3](ac/rank-closure.md) construct the five skew specializations from an arbitrary rank inequality and prove strict dimension drop. Use (NR7) before inserting any bad pair. The central dimension lower bound in (NR8) only uses the column list. The opposite bound comes from the actual ideals. Thus (NR9) applies to every competitor in the packet. In the reverse direction it proves ideal annihilation for each constructed simple from the scalar action and the symbol bound. The two implications cover both orientations in a very even shape.

The central reduction for **unitarity** is (U1). Suppose the classes of positive, finite-length pair modules span the simple classes in the packet. In a linear combination giving one simple class, its coordinate is one. It occurs in some column. In each compact type orthogonal complements split submodules, and the skew adjointness of every real Lie letter preserves the perpendicular. The class therefore has a positive representative. This argument only needs spanning. In particular the proof can stop before the assertion in Theorem 2.3 that individual mixed columns are simple.

| Family | Construct the positive columns | Bound all competitors and check the join |
|---|---|---|
| Real and quaternionic general linear groups | [34](../src/chapters/written_linearform.tex) takes the cyclic span of a single exterior or constant compact type. The scalar and word growth calculations give the ideal on the span. | [LG1–LG3](ac/linear-pairs.md) compare the marked sign multiplicities with the upper bound. On the quaternionic row an odd height excludes the packet. The surviving list gives one class. |
| Unitary group and determinant cover | [35](../src/chapters/written_unitarylift.tex) lifts the indicated signed tail, with the two sheet characters and the open Gram integral. [AH3](ac/hom.md#ah3-the-two-local-computations-on-symbols) checks the actual graded quotient on a maximal minor. | [36](../src/chapters/written_unitarycount.tex) bounds arbitrary pairs by signed tails. Insert the equal bad heights by single trivial linear blocks. Each output has a unique shortened tail and every allowed tail occurs. See [UG1–UG4](ac/unitary-pairs.md). |
| Full orthogonal, symplectic, metaplectic and both starred groups at good parity | [40](../src/chapters/written_tailtests.tex) gives the finite labels and two sign tests. [31](../src/chapters/written_paintednorm.tex), [39](../src/chapters/written_rallisbound.tex) and [32](../src/chapters/written_paintedcycle.tex) give the positive, nonzero quotient with its prescribed class. [29](../src/chapters/written_polyhowe.tex) proves simplicity and recovers the input. | [33](../src/chapters/written_goodcount.tex) bounds any finite list of distinct simple pairs. The zero orbit, forbidden starred tie, last determinant choice and repeated positive tie are included. See [PG1–PG3](ac/good-pairs.md) and [PT1–PT6](ac/tail-tests.md). |
| The same six groups after adding the paired bad rows | [38](../src/chapters/written_mixedspan.tex) constructs positive normalized inductions. On the ordinary rows use the separated traces of [6, §§2–5](../src/chapters/written_separation.tex). On the starred rows shorten each top diagram. | [37](../src/chapters/written_mixedbound.tex) uses [3 through (P6)](../src/chapters/written_planes.tex) on the relative flags. The number of independent columns equals the upper bound even when the residual group is empty or a line. See [MB1–MB4](ac/mixed-bound.md) and [MS1–MS4](ac/mixed-pairs.md). |

In every row the count and the test for equality are on admissible $(\mathfrak g,K)$-modules. The compact group is the full one. [Chapter 28 through (UH4)](../src/chapters/written_hilbert.tex) integrates the positive action using analytic vectors and descent along the compact deformation. This gives the specified group and the specified compact-finite space.

[Chapter 30](../src/chapters/written_givenform.tex) returns to the action in the published definition of $\operatorname{Irr}(G)$ on p. 5. Let $F$ be that space. Its compact-finite module has finite length by hypothesis. Choose a simple quotient with the inherited ideal and sector. Use (UF2) on its compact projections, then (UF3)–(UF8) to sum these maps continuously into its unitary completion. The intertwiner is nonzero and its closed kernel is invariant, hence zero by irreducibility of $F$. The image contains the dense simple module. Pulling back the inner product gives (UF9). This uses neither an equivalence of categories nor a uniqueness theorem for smooth realizations.

## Where the paper needs care

| Passage in the published proof | Argument used here |
|---|---|
| Definition 3.14 and §§11.2–11.5 | Use the whole segment of the first left column in type D. At repeated ties use the two separate survival tests and the minimum of the first signed coordinate, followed by reverse polynomial recovery. No unrestricted version of Lemma 11.10 is used. |
| §§4, 6, 8 and 9 | Retain the vacuum character in the symbol calculation. [M1–M5](ac/marks.md) transport the two determinant tests. [Y1–Y7](ac/minors.md) compute the weak induction lengths including the exceptional primitive plane. The projection to a position space in [SC1](ac/symplectic-source.md) uses [DL5](ac/differential.md) with coefficients. |
| Lemma 7.11 and Theorems 7.12, 10.2 and 10.9 | Use the corrected loss in (PI10). For two or more rows the first margin is $R_1-R_2+2c$ with $2c=2$ or $4$. Thus the first loss vanishes even at equality. One row starts from a compact source. The smaller starred term uses the strict inequality $D-2>0$. |
| Lemma 10.6 | Only the scalar 7.9 and 7.10 on the original ambient cover are used from [the Rallis proofs](../src/chapters/native_rallis.tex). [RP1–RP5](ac/rallis-pairs.md) explain (RB1)–(RB16). On the actual compact types the second integral sum accounts for every top rank. The smaller polynomial quotients contribute zero there, including size zero. |
| Theorem 12.5 | Use $V\otimes\overline W=\operatorname{Hom}(W,V)$ and $F\mapsto gFh^{-1}$. The two bounds in [the unitary calculation](ac/unitary-pairs.md) force rank one at the specified signature. This supplies occurrence directly. |

**Two separate uses of Howe duality.** The polynomial relation (JH1) gives at most one simple quotient with multiplicity one, and recovers an input from an occurring output. The existence of a nonzero quotient comes separately from (DC1)–(DC5). The two sums bound the same ranks in opposite directions. Every intermediate difference is effective, so equality forces each difference to vanish. Detection on the interval of the first defect then gives its vanishing. Positivity comes from the norm estimate and the integral on the quotient by its radical. This order avoids assuming occurrence, an equality of cycles or unitarity in the correspondence statement.

## Reproduce the reading list

From the project root use a new output directory.

```sh
python3 tools/jams21.py --output /tmp/jams21
```

[The extractor](../../../tools/jams21.py) creates a standalone TeX entry point with the shared macros and a JSON index. Run it without `--output` for the index checks alone. The 17 chapters and extracts retain the original chapter numbers. The PDF contains the central argument. Its links lead to the proofs of subsidiary results. In particular a numbered equation in parentheses and a companion step with the same letters are separate targets.

The scoped check takes the union of the written links and follows the declared prerequisites, keeping two separate graphs. It also checks the companion selection against the paper tag. A step indexes the assertion in its `output` column. A shared source section can include other assertions, variants or later applications. The source of a local blueprint label contains its statement, hypotheses and proof. Reachability checks that these texts can be found. It cannot decide whether every appeal is justified.

This audit stops at Theorem 2.1. The separate extensions of Theorem 2.2, a classification of representations of complex groups and the general counting results beyond the bounds above are outside its scope.
