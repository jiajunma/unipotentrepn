# Paper concordance and proof status

[Written proofs and unresolved implications](written.md) · [Section index](written.md#find-a-proof)

**Project scope.** For both papers classify simple admissible
$(\mathfrak g,K)$-modules with the prescribed annihilator and the full
compact action, including component and deck characters. Counting uses
this category for standard objects, tensor functors, coherent continuation,
parabolic induction and all subquotients. Existence, simplicity, the
isomorphism test and exhaustion must hold for pairs. Unitarity is a
separate assertion about an invariant positive form and a unitary action
of the specified group. See [project instructions](../../../AGENTS.md#representation-classification-counting-and-unitarity).

Start with the [verification ledger](VERIFICATION.md) to find completed work,
remaining obligations and reusable Lean checks.

Read the scope column before using a result. The [concordance](entries.tsv) records the source number, status, work item, inputs, corrections, blueprint evidence, statement and scope for each entry. The [page index](headings.tsv) lists the page on which each numbered item begins. A refers to the JAMS edition of [Construction and unitarity](https://doi.org/10.1090/jams/1082) and C to [Counting and reduction](../../../papers/BMSZ_counting_reduction_v4.pdf), version 4. A-A.3 is Theorem A.3 in the appendix of the first paper. Restatements such as A-2.4 and A-3.16 keep separate identifiers.

|Paper|Theorems|Propositions|Lemmas|Corollaries|Results|Other entries|Total|
|---|---:|---:|---:|---:|---:|---:|---:|
|A|18|30|62|1|111|28|139|
|C|12|39|34|7|92|54|146|
|Total|30|69|96|8|203|82|285|

Both tables use the same 285 identifiers in source order. The following counts cover only the 203 results. They track the mathematical claims and their domains. A successful build checks the Lean code. Comparing the formal statements with the papers requires separate review.

|Paper|P|E|H|F|S|N|Y|T|X|Total|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|A|80|9|19|0|0|0|2|0|1|111|
|C|20|0|45|9|2|0|15|1|0|92|
|Total|100|9|64|9|2|0|17|1|1|203|

For Counting §3.6, [signed inversion](joseph/inversion.md) and
[order reversal](joseph/double-cells.md) prove the finite Coxeter
calculation for the two regular bases. [Right components](joseph/cell-quotient.md)
and [sign on constituents](joseph/constituents.md) give the corresponding
multiplicities and the order on right types.
[Transport](joseph/transport.md) and [resolution labels](joseph/labels.md)
identify the full regular families across matched Coxeter systems.
[Regular support](joseph/support.md) identifies the unique double
cell of each irreducible right type and its full multiplicity.
[Principal spans](joseph/principal.md) give the corresponding
preorder by reverse inclusion. Under signed transport the
[ascent collections](joseph/descents.md) correspond by taking
complementary preimages.
The [coset coordinates](joseph/coset-basis.md) give the integral
right action on every copy in the ambient regular model.
The left and product paths lift between any prescribed copies,
so the ambient double cell contains all copies of its integral cell.
Both left and product principal spans consist of all independent
rows in the corresponding integral spans.
The [actual generated span](joseph/generated.md) realizes truncated
induction from a simple input occurring once at its first degree.
The [action matrices](joseph/matrix-image.md) span all maps from
that copy to its generated summand. Precomposition with a retraction
picks out the maps vanishing on its kernel.
The [dual tensor comparison](joseph/tensor-image.md) gives both actions
with the inverse on the input. The [sum of conjugate projections](joseph/coset-projector.md)
is the scalar given by the index and the two dimensions.
The [linear section](joseph/split-block.md) uses the reciprocal scalar
for a positive-dimensional subgroup type and determines the kernel.
The [two actions](joseph/block-transport.md) respect this splitting,
including on the [actual generated summand](joseph/generated-splitting.md)
at multiplicity one.
The [subgroup matrix lift](joseph/subgroup-lift.md) acts through
the specified inclusion and retraction on the entire target.
The [assembled column](joseph/generated-lift.md) agrees with the
intrinsic matrix lift, independently of the coset coordinates, and
realizes the column on the actual generated summand.
The [individual left spans](joseph/row-ideal.md) support the
corresponding columns when the given elements act by the indicated
rank-one operators on the ambient representation.
The [common kernel criterion](joseph/common-kernel.md) characterizes
support for a whole family of columns and gives a minimum set of labels
for split coordinate actions.
The [supported restriction](joseph/supported-quotient.md) descends
to the strict quotient with an explicit section under the row hypotheses.
Its residual kernel measures the ambient annihilator modulo that space.
The [power column](joseph/power-column.md) detects the operator.
The [Verma comparison](joseph/verma-action.md) reads its action as
the numerator on the specified simple family in every degree.
The [first nonzero operator](joseph/projected-degree.md) characterizes
the first degree. In the supported model, the central column and the
homogeneous tests have the same fibres under the row hypotheses.
[Both Verma actions](joseph/verma-translations.md) transport to
the group algebra and to the full two-variable test. On
[incomplete rows](joseph/incomplete-rows.md) the comparison and
the quotient kernel hold with the stated support conditions.
[A rank-one operator](joseph/rank-column.md) identifies a simple
column occurring once. Its translates give the equality criterion
for two such spaces in the same representation.
[The sandwich test](joseph/column-paths.md) identifies equal
columns, separates distinct ones and propagates equality on
paths preserving the specified lines.
[The first block](joseph/path-block.md) gives the exact image
and kernel on a two-sided span when its strict part acts by zero.
[The actual basal spaces](joseph/basal-split.md) give the direct
sum and the two actions. Full right multiplication requires the
full integral subgroup.
[The first homogeneous image](joseph/homogeneous-cell.md) uses
the internal paths and strict growth with the two line and rank
conditions.
[The first column](joseph/first-column.md) attains the given degree.
[The separation argument](joseph/degree-separation.md) excludes all
other supported simple types through that degree at full integral group.
[The right dual](joseph/right-dual.md) detects the dual of a simple
constituent of the principal span and applies this separation bound.
[The right quotient](joseph/right-quotient.md) lifts a nonzero
intertwiner to this span for any integral subgroup. Dual support
then applies at the full integral group.
[The polynomial transform](joseph/symmetric-dual.md) gives equal
multiplicities for a type and its dual in each degree and transfers
the exclusion to the original right type.
[Real inverse coefficients](joseph/column-duality.md) transfer
nonvanishing to the dual. At the full group a [detected self-dual
simple type](joseph/right-occurrence.md) killed by the strict image
embeds in the right quotient. The leading column is
[self-dual](joseph/column-duality.md) under the full subgroup hypotheses.
Its application to the right quotient remains open here. For every
integral subgroup the [unique preimage](joseph/integral-range.md) of
the inverse translate gives the [first column](joseph/integral-first.md).
Its inclusion generates the ambient column. The stated rank and line
conditions identify the [actual columns on the cell](joseph/integral-cell.md).
The geometric inputs and specialness remain open.
The [right multiplicity comparison](joseph/coset-types.md) transfers
the two-witness order and sign reversal to the ambient basis.
The [comparison with projectives](joseph/lefschetz.md)
and the application to the integral Weyl group in C-3.21 remain open.

[Coherent continuation and annihilator varieties](../../../papers/BMSZ_annihilator_varieties.pdf) gives a short argument for the real comparison and the one-ideal bound, with a proposed orbit comparison by orbital varieties. The [source](../../../papers/BMSZ_annihilator_varieties.tex) links the Lean proofs and open inputs for Counting §§3–5 and JAMS 3.6.

The [augmentation calculation](ac/augmentation.md) characterizes
membership at the augmentation ideal for the full compact action.
When the compact image commutes on each member, the
[character lines](ac/good-pairs.md) classify the sector quotient.
Identifying the paper ideal and proving unitarity are separate steps.

For a given irreducible unitary action the [weighted compact
test](lifts/compact-test.md) is a norm when the operator is a
nonzero contraction. Its translation bound precedes (UF3).
A [common finite-dimensional image](lifts/fixed-image.md) satisfying
the two approximation bounds gives the estimate at one radius.
Given bounds at each fixed radius, the [dyadic alternative](lifts/dyadic-test.md)
gives normalized witnesses if the polynomial estimate fails.
The [application to the weighted test](lifts/applied-test.md) uses the
same projection throughout and gives exponent zero for zero derivative
under the approximation at radius one.
The [simultaneous estimates](lifts/simultaneous.md) give the finite
image approximation from concentration, small translations and
evaluations of compact intertwiners under the joint mean hypothesis.
The [projection theorem](lifts/orbit-minimum.md) gives joint convex
approximation on a real Hilbert space. The [finite cover estimate](lifts/concentrated-power.md)
gives the mass and tail bounds from a strict peak and its translated
observations.
The [normalized real trace](lifts/trace-peak.md) gives such a peak
for a finite-dimensional faithful action with continuous orbit maps
and a nonempty orthonormal basis.
Each power has a [single finite coefficient test](lifts/matrix-test.md)
evaluated at the inverse.
The [compact test](lifts/height-change.md) is right invariant
even when the height on the compact group exceeds one.
The [defining matrix height](lifts/matrix-height.md) is symmetric
and submultiplicative. The compact unitary identity makes the
height bi-invariant under the compact subgroup.
The [column action](lifts/coefficient-action.md) realizes both translated
power tests with the same finite column. Fixed operators are intertwiners.
The [Hilbert sum action](lifts/column-isometry.md) is unitary and its
evaluation agrees with translation of the corresponding operator.
The [simultaneous projection](lifts/simultaneous-projection.md)
uses one convex combination for the scalar and vector coordinates.
The scalar is independent of the vector input.
The [projected column evaluation](lifts/projected-evaluation.md)
gives a common real linear map and a finite orbit span for each
individual output.
The [positive column mass](lifts/column-mass.md) gives a single
normalization, contractivity and a local half estimate for the
compact trace peak.
The [common finite image](lifts/common-column-image.md) gives the
fixed-radius bound and dyadic alternative under the stated unitary,
displacement, compact model and finite multiplicity hypotheses.
[One symmetric perturbation](lifts/rayleigh-step.md) controls the
original residual and the previous errors under the stated bounds.
[The Rayleigh threshold](lifts/rayleigh-threshold.md) supplies
another approximate eigenvalue when perturbation preserves the
old errors. A lower witness is retained at the first selection.
[Simultaneous selection](lifts/joint-selection.md) proves this
stability and obtains an attainable list for a finite family under
the given uniform estimates.
[The common sequence](lifts/frequency-sequence.md) realizes those
values on increasing indices and gives the normalized quotients
under the stated bounds.
[The word limits](lifts/frequency-words.md) kill the top symbol
of each positive degree scalar relation under the shorter word
bounds and approximate eigenvector estimates.
[Trace words](lifts/frequency-traces.md) give the vanishing trace
powers. [The conjugation bound](lifts/frequency-conjugates.md) forces
a coordinate of size at least one in each translate, under the stated
hypotheses on the scaled words and vectors.
[Real contraction](lifts/frequency-contraction.md) excludes those
simultaneous witnesses when the trace and transport hypotheses hold.
[The common invariant domain](lifts/frequency-domain.md) transfers
the test and the transported derivatives to the Hilbert space under
the specified covariance and isometry conditions.
[The first output](lifts/frequency-output.md) yields normalized units
and bounds for all shorter words on a single tail under the
given output estimates.
[Common selection](lifts/frequency-sampling.md) supplies these
estimates from one finite family under the stated operator bounds.
[The dyadic estimate](lifts/frequency-polynomial.md) yields the
conditional polynomial bound at all radii. [Small compact paths](lifts/frequency-compact-path.md)
supply the fixed radius approximations under the stated conditions.
[The differentiated averages](lifts/frequency-commutator.md) give the
commutator estimate with a common error. A quarter bound suffices
for the required positive expectation.
[Bochner estimates](lifts/frequency-integrals.md) give the compact
projection bound with the prescribed mass, paths and scalar identities.
A common compact set of endpoints gives the
[defining matrix height bound](lifts/frequency-defining-height.md)
on transferring back from the normalized inner product.
Excluding the exceptional alternative remains open.
Integration of the positive pair and the polynomial estimate
are separate steps.

For A-9.5, [inversion on actual sections](ac/compact-inverse.md)
gives a faithful compact restriction in the left translation
convention. The [operator law](parabolic/evaluation-law.md) holds on
the section values and extends to the full space under the stated
surjectivity or descent hypotheses. The [differential formula](parabolic/section-derivative.md)
holds under local factorization, continuity and the indicated derivative
limits. Given the modulus derivative, its [normalizing term](parabolic/half-modulus.md)
contributes one half that derivative times the section value.
For an absolute determinant at the identity the
[trace calculation](parabolic/modulus-trace.md) gives this derivative
from the derivatives of the matrix entries.
The [compact factor](parabolic/full-factors.md) gives a bijection for
every translate under the stated slice hypotheses. A [fibre integral](parabolic/fibre-averaging.md)
transfers a weighted change of variables to any measurable equivariant
lift with the same projection.
With the orbit and measure data, the [prescribed slice](parabolic/slice-change.md)
gives a normalized decomposition using exactly those factors.
A [closed stable slice](parabolic/haar-slice.md) gives continuous
factors and uses the actual compact intersection under the flag,
measure and modulus hypotheses.
In a [real orthonormal frame](parabolic/adjoint-entries.md) the
modulus term reduces to the trace pairing with the original tangent
under the projected derivative and determinant hypotheses.
For the [actual matrix inverse](parabolic/inverse-jet.md), the
forward derivative at the identity already gives the inverse derivative.
The [polar criterion](parabolic/polar-haar.md) gives right and inversion
invariance for ambient and Levi Haar measures under the stated
decompositions and compact lifting hypotheses.
The [triangular layer](parabolic/triangular-haar.md) preserves both
translation laws. In Levi-first coordinates the right pushforward
has the forward real absolute determinant under the stated hypotheses.
The [modulus comparison](parabolic/modulus-comparison.md) identifies
this scaling factor with the specified parabolic modulus and fixes
the positive square root under the chart hypotheses.
The [moving projections](parabolic/projector-flag.md) give the
compact flag under the full group stabilizer and factorization
hypotheses, with the scalar law supplied separately.
The [three matrix levels](parabolic/three-grades.md) give injective
polynomial coordinates, the half commutator, the product and the
inverse. The [upper isometry chart](parabolic/matrix-radical.md)
identifies the real upper locus with identity diagonal and gives
both translation laws for its pushed product measure.
[The diagonal factorization](parabolic/levi-diagonal.md) includes
all real upper isometries in the given three levels.
[The power lift](parabolic/radical-power.md) preserves multiplication
and the prescribed linear conjugations given the fibre and section
conditions. [Diagonal conjugation](parabolic/levi-action.md)
gives one linear coordinate action for all lifts of the given
diagonal. [The lifted chart](parabolic/levi-homeomorphism.md) reads
both factors continuously without a section on the diagonal group.
[The two translations](parabolic/product-translations.md) use a
continuous variable shift on the left and the fixed inverse
coordinate action on the right.
[The product modulus](parabolic/product-modulus.md) gives the forward
real determinant. [The normalized action](parabolic/power-normalization.md)
uses the same factor in the compact integral and its square root in
the translated section.
[The real determinant](parabolic/radical-frame-determinant.md)
computes this modulus in a specified orthonormal frame for every
section with the stated jets. The [two grades](parabolic/radical-orthonormal.md)
give such a frame on the radical.
[The forward derivatives](parabolic/radical-forward.md) and
[the compact orbit](parabolic/radical-conjugate.md) give the scalar
term from the original derivative. [Quotient evaluation](parabolic/radical-evaluation.md)
gives joint continuity on the inducing space. A [compact section
jet](parabolic/radical-lifted-velocity.md) gives the half trace
by joint evaluation. The cover, section jets and
induction comparison remain open.
The full weak cycle formula is open.

The [associated cycle proof companion](ac/README.md) develops the direct approach to normalized induction in JAMS §§9–10. Use the [theorem guide](ac/guide.md) to find the signed formulas, the comparison of three lifts, the good packet count and the unitary case. The [mathematical index](ac/nodes.tsv) gives a reading order for each argument. It separates the mathematical arguments from the scope of the checked Lean declarations. For JAMS 9.5 start with the [standalone parabolic induction formula](ac/induction-proof.md#exact-target) and [the verified Lean steps](ac/induction-proof.md#checked-revisions). The [two-axis comparison](ac/specialization.md#s5-the-weak-reading-on-the-two-axes) now includes the weak cycle of each reduction. Identifying the normalized sections and computing the signed multiplicities remain open.

The [geometric comparison](AC.md) follows JAMS 8.1–8.21 and 10.2. Its [step index](ac_steps.tsv) joins each proof paragraph to the paper identifiers, Lean declarations, prerequisites and issues. In (8.1) the increasing filtration uses `Fᵢ/Fᵢ₋₁` and the eventual recurrence `Fᵢ₊₁ = Fᵢ + 𝔤 Fᵢ`. This is an editorial convention, distinct from the corrections listed below.

[Relevant Cartans in Counting 6.10](cartan-6-10.md) gives the
operator test on the original bad block, its proof for every subgroup
and the comparison with the numerical split test. The construction on
the replacement block is treated in [the marked Cartan chapter](../src/chapters/written_cartans.tex), with a correction proposed for [Lemma 6.11](https://github.com/jiajunma/unipotentrepn/issues/755).

## Reading the evidence

- **P** denotes a proof at the stated scope. For a revised entry only the corrected range counts. **E** denotes a result cited from elsewhere that also has a proof in this library.
- **H** denotes a conditional theorem with substantial hypotheses still to discharge. **F** denotes a partial direction, a restricted family or a substitute lemma. **S** records a statement only. **N** means no matching formalization has been located.
- For cited results, **Y** records partial or conditional coverage, **T** a statement only and **X** a missing statement. A citation across the two papers still requires work on the underlying claim when it belongs to this project.
- **D** records a definition or equivalent encoding. **R** is a reference for the reader. Examples, conjectures and hypotheses are excluded from the result counts. Update missing entries when more precise evidence becomes available.
- For example, `thm:paper_2_1@theorem_2_1` selects one declaration under a [blueprint label](https://jiajunma.github.io/unipotentrepn/reader.html#thm:paper_2_1). A bare label refers to the whole group of declarations and their hypotheses. A projection, a statement or a proof parameterized by a model does not establish an unconditional result.
- [LocalData](../../CombUnipotent/LocalData.lean) selects the objects in each application. A proof needs the corresponding independent [mathematical inputs](../../../sheaf/INPUTS.md). Inspect arguments, instances, model fields and the actual index set even when the kernel reports only standard axioms. The input column identifies areas to check.

## Correction index

Consult the [correction](../../../papers/BMSZ_correction.pdf) and the [integral estimates](../../../papers/BMSZ_estimates.tex). The codes track downstream applications and record which formulas remain valid.

|Code|Scope|
|---|---|
|A01|Test the whole interval in type D descent. The change to A-3.14 repairs injectivity in A-3.15(b), A-2.4(b) and A-5.2 without changing the parameter set.|
|A02|Keep J, L, (4.10), (4.13) and (6.3). Adjust the form on Hom, the polarization, the target vacuum character and the vertical arrows of A-8.21.|
|A03|Include the mixed term in A-6.8. Put D = μ + N − ν′ and L(D) = max(δ − D, 0). Subtract L(D) from the output in A-6.12. Check the zero partner separately in A-6.13.|
|A04|Use ν′⁺ in A-6.14 and A-6.15. Put E = N′ + N″ − 2ν. A-7.4 requires D, E positive with sum greater than δ. Use ṗ/2 in A-7.10, distinguish convergence and overconvergence in A-7.11 and use both determinant twists in A-10.6.|
|A05|Align the forms and markings in (9.1), (9.29), (9.31) and (9.32), together with the exponents in (11.10) and (11.25).|
|A06|Exchange the two quaternionic types in the complex orbit grouping after (9.35). Correct the last pair in the final line of (9.37) and keep the factor 2.|
|A07|When r₂ = r₃ > 0, add r₃ > r₅ in A-11.10. The application in A-11.13 satisfies this condition.|
|A08|In A-12.5 use the conjugate second embedding or the ordinary tensor action with the smooth dual.|
|A09|In Appendix §A.2 take d = max(dim ker X₀ − dim E, 0).|
|C01|Keep stabilizer fixed-space dimensions for general infinitesimal characters. Remove the weights only for special parameters after the appropriate case analysis.|
|C02|In C-3.33, C-3.35 and C-5.5 take the special member s of the family containing the sign twist. The twist itself need not be special.|
|C03|Use translation by wβ before (4.13) on page 32. Retain Definition 4.2.|
|C04|Reverse the top-degree pairing. The determinant in (6.7) is (−1)ⁿ. Keep (6.5) and (6.13). Correct the lattices for real type A and covering type A in odd rank.|
|C05|In §8 use W_c in the [type D induction](../../../papers/BMSZ_counting_D.pdf) and restrict the whole term to W′. Correct the roots and summation range in B. Conjugate the paired blocks before ordinary induction to W′. Use one orientation for both branch labels.|
|C06|In C-8.5 require the two diagrams to have identical dot sets, as in C-2.24.|
|C07|In C-9.3 use only the orbit upper bound. Test individual constituents first, then apply compact-type multiplicities and the total count to prove exhaustion.|
|C08|In §10.5 when (2,3) is selected, form the tail using the revised length of the second column.|
|C09|Use exponent r₂ − 1 in both signature polynomials of C-10.11(a) and (b).|
|C10|Project proposal for C-6.11–13. In B allow either determinant on the auxiliary complement. Require special conjugacy of the matching after the good block is added. In covering unitary type preserve the nontrivial deck action. See the [counterexamples and proof](../src/chapters/written_cartans.tex).|

## Work and priorities

Find the [individual issue for each unfinished result](proof-tasks.md).
The index also lists separate comparisons for the Counting remarks, example,
definitions and hypothesis that still have outstanding inputs. The task for
an application records its full range even if one of its prerequisites has
a separate proof. The classification of proof status stays in the concordance.

From the repository root run `python3 tools/paper_tasks.py` to check coverage
and distinct issue numbers. After reviewing changes to the concordance or
the work table, use `--write` to update the index and review its diff.

The [GitHub issue index](issues.md) covers outstanding entries from both papers. Join the concordance to [work.tsv](work.tsv) on the work code. Follow the dependency order and check off each item against its proof. Issue numbers do not encode priority.

The input codes HC, HOWE and DPS refer to real group structure and Harish-Chandra theory, Howe correspondence and degenerate principal series. CW, OSC, PAR and CLIFF denote the smooth representation category, oscillator representations, parabolic induction and Clifford theory. CELL, PRIM, FILT, BUNDLE, SV and AG refer to cells and counting, primitive ideals, good filtrations, homogeneous bundles, Schmid–Vilonen theory and algebraic geometry. MODEL denotes a concrete model still to construct. TYPEA and RF denote further results for type A and for general real forms. ABV and ROOT refer to parameter classification and root systems.

For HOWE, first consult the [declarations used at each paper call](HOWE.md).
The real graph and head theorems are proved. Entries about a given integral
can also require nonvanishing, positivity or an independent cycle comparison.
The unitary recursion in A-12.5 has its own [one-step inputs](../../CombUnipotent/Unitary/LiftInputs.lean).
The [current deduction](../../CombUnipotent/Unitary/Construction.lean)
requires completions, both seeds, the primitive comparison, weakly fair
models, duality, the one-step theta estimates and the type A calculations.
The [input map](../../../sheaf/INPUTS.md) distinguishes the proof tasks
for these ingredients from the two oscillator tests. [AS7](ac/smooth.md#as7-applying-this-to-jams-122) gives the proof in prose
for the corrected tensor action.

## Rebuilding the page index

Run these commands from the Lean project. On the cluster use a Slurm node with the local toolchain available. Both extraction modes preserve page breaks. Keep only the first occurrence of each number and kind on a page. The program excludes four cross-page citations explicitly and checks agreement on order, kind and page. Review the mathematics entry by entry.

```bash
work=$(mktemp -d)
for mode in layout raw
do
  pdftotext "-$mode" ../papers/BMSZ_construction_unitarity.pdf "$work/A.$mode"
  pdftotext "-$mode" ../papers/BMSZ_counting_reduction_v4.pdf "$work/C.$mode"
done
lean --run blueprint/papers/Headings.lean "$work"/{A.layout,A.raw,C.layout,C.raw} "$work/result.tsv"
diff -u blueprint/papers/headings.tsv "$work/result.tsv"
```

### SHA-256 of the source PDFs

- A `7e8ca1d514d59edce5699dc156dda47280839637f5d0b2c18651d68b1ffda1c9`
- C `1394994203fb811e0be4927614fd776945c8b47de46094a8ad1ea47828ba5e8f`
