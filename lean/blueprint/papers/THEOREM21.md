# JAMS Theorem 2.1 · Unitarity in Table 2.1

[Read the proof](https://bmsz-proof-atlas-95.hoxide.chatgpt.site/jams21.html) · [Print the argument](https://bmsz-proof-atlas-95.hoxide.chatgpt.site/jams21.pdf) · [Published article](https://doi.org/10.1090/jams/1082) · [Corrections](../../../papers/BMSZ_JAMS_correction.tex) · [Formal target #707](https://github.com/jiajunma/unipotentrepn/issues/707)

**Claim.** For every real group in Table 2.1 and every nilpotent orbit of its indicated dual, each member of (2.2) carries a continuous, positive definite, invariant Hermitian form. The completion is an irreducible unitary representation of the specified group. The group includes its components and covering kernel. Keep only the genuine sector in the two covered rows.

**Status.** This is the written proof for mathematical review. The formal theorem remains conditional, state H in the [concordance](entries.tsv#L2). The declaration index and the [verification ledger](VERIFICATION.md) have separate scopes. In particular, a proof that compares two formulations of the target leaves the actual positivity assertion to prove.

[Start the Lean comparison](THEOREM21_LEAN.md) with the residual quantifiers of the existing reductions. The [declaration table](jams21-calls.tsv) selects the particular names used at each direct local reference. The comparison records which neighboring proofs still depend on additional assumptions.

**SHEAF proof.** [All ten groups and duals](../../../sheaf/dag/nodes/UnitaryTableRows.json), [the original action tests](../../../sheaf/dag/nodes/UnitaryOriginalTests.json) and [the comparison with Special](../../../sheaf/dag/nodes/UnitaryTableRange.json) fix the input before passing to pairs. [U3–U4](lifts/full.md) give [A-2.1](../../../sheaf/dag/nodes/JAMSTheorem21.json) from [pair positivity](../../../sheaf/dag/nodes/JAMSPacketPositive.json) and [the form on the given action](../../../sheaf/dag/nodes/UnitaryOriginalForm.json). Use [the four type A rows](../../../sheaf/dag/nodes/JAMSTypeAUnitarity.json) and [the six full isometry rows](../../../sheaf/dag/nodes/UnitaryFullIsometry.json). The latter combine a finite-list bound with [real](../../../sheaf/dag/nodes/UnitaryRealAxes.json) and [quaternionic](../../../sheaf/dag/nodes/UnitaryQuaternionAxes.json) tests on the positive columns. These tests need traces only for constructed unitary actions.

The [two-coset argument](lifts/full.md#u5-a-nonzero-orthogonal-remainder) is also available for [A-2.3](../../../sheaf/dag/nodes/JAMSTheorem23.json), using [C-2.20](../../../sheaf/dag/nodes/CountingTheorem220.json). The [determinant criterion](../../../sheaf/dag/nodes/JAMSProposition121.json) treats the action before completion. Neither stronger conclusion is required for A-2.1. The formal target remains conditional.

## A direct route through the written DAG

Start with one actual input of (2.2). The following steps identify
the precise objects shared between the three family arguments.

1. [I21–23](lifts/theorem21-input.md) and [M0–8](lifts/trace-finiteness.md)
   give the admissible pair on the original compact-finite space.
   The trace equations on one cyclic subpair precede admissibility.
   M4 shows that the pair itself is simple. The stable ideal and
   sector act on it by the original operators.
2. Use [I38](lifts/packet-growth.md) and [I180–181](lifts/center-values.md)
   to check central values by the highest line, including the last
   orthogonal sign. In the half-neutral dimension bound use
   [I182–185](lifts/confluent-trace.md) with the actual list moments,
   [L2–4](ac/order.md) to identify the degree, and
   [I186–190](lifts/inserted-trace.md) to read the shifted
   coefficient on every symbol space. At (NR8w) in
   [chapter 41](../src/chapters/written_rankclosure.tex),
   cycling the last root letter gives the commutator recursion.
   Apply [U4](ac/euler.md) on the linear dual and
   [I191–194](lifts/rank-euler.md) at maximum bracket rank. The direct proof
   needs no regular conjugation chart.
   Use the finite projection of [I178–179](lifts/finite-projection.md)
   on the symbol itself. Match [the growth convention](../../../sheaf/dag/nodes/UnitaryGrowthConvention.json) and [the finite core bound](../../../sheaf/dag/nodes/UnitaryCoreBound.json). For ordinary primes use [right multiplication](../../../sheaf/dag/nodes/UnitaryPrimeIncrement.json) and [ordered products](../../../sheaf/dag/nodes/UnitaryProductPower.json). For pairs use [detection on a single layer](../../../sheaf/dag/nodes/UnitaryWordDetection.json) and [the maximal orbit dimension](../../../sheaf/dag/nodes/UnitaryPairUpper.json). Apply I39–41 to pass from the ideal
   to the symbol bound for competitors and back to annihilation
   for constructed simple pairs. In I35–36 apply these steps directly
   with [the transpose identity](../../../sheaf/dag/nodes/ACPB3.json).
   Use the [matrix Verma convention](../../../sheaf/dag/nodes/UnitaryMatrixVerma.json),
   [triple strings](../../../sheaf/dag/nodes/UnitaryTripleStrings.json)
   and [matrix polar map](../../../sheaf/dag/nodes/UnitaryMatrixPolar.json).
   All three steps are written in the linked DAG nodes.
   Prove positivity by the family constructions below.
   For one bad pair use [I110–117](lifts/mixed-operators.md)
   directly. For several bad pairs use [I118–125](lifts/mixed-cuts.md)
   and [I126–133](lifts/mixed-plane.md) for the upper bound and the
   positive finite-length columns. Prove independence by
   [I134–145](lifts/full-axes.md) on the same full group. Sum both
   orientations in $D$. In $M$ use [J140–142](parabolic/mp-phase.md)
   and [J143–144](parabolic/mp-levi.md) for the common lift.
   In $C^*,D^*$ separate whole quaternionic lines. Apply I133
   to get every simple from at least one column.
3. Integrate the positive pair by [I0–5](lifts/polar.md).
   [Finite polar products](../../../sheaf/dag/nodes/UnitaryPolarOrbits.json) work for each admissible positive pair.
   [Closure and intersection](../../../sheaf/dag/nodes/UnitaryClosedPairs.json) identify its subpairs with closed invariant subspaces.
   Fix **one** unit vector of one compact isotype. Use
   [L1–5](lifts/local-casimir.md) to compare its coefficient and
   [I146–148](lifts/one-coordinate.md) for the polynomial estimate.
   [F14–16 and I168–171](lifts/common-observation.md) apply
   [F1–6](lifts/fixed-operator.md) on the completion even for an
   abstract compact test. Keep the auxiliary faithful compact
   matrix separate from the defining matrix in the trace words.
   For the path estimate normalize the height by F7–8 there.
   Combine [P2a, P4a and P5](lifts/projection.md) with the
   [single covector](lifts/one-frequency.md) and
   [the trace-dual coordinates](lifts/frequency-application.md).
4. [I149–152](lifts/one-coordinate.md) use the compact resolvent
   on each finite span at one scale to get continuity of the map
   into the completion. Detect equivariance by the translates of
   that one coefficient. Pull back the form as in
   [I24](lifts/theorem21-input.md).

M4 uses local Casimir uniqueness before positivity. I146 uses
it again after integrating the positive pair. [L6–9](lifts/compact-sum.md)
give the separate last step by summation on compact types.

For the absolute integrals, use the DAG proofs of
[product integration](../../../sheaf/dag/nodes/UnitaryProductIntegral.json),
[chart change](../../../sheaf/dag/nodes/UnitaryDensityChange.json)
and [Haar normalization](../../../sheaf/dag/nodes/UnitaryGroupHaar.json).
The [norm limits](../../../sheaf/dag/nodes/UnitaryDensityLp.json)
and [vector integrals](../../../sheaf/dag/nodes/UnitaryVectorIntegrals.json)
apply before the positive quotient. For the unitary group
use [finite regular matrices](../../../sheaf/dag/nodes/UnitaryRegularMatrices.json)
and [the two norm limits](../../../sheaf/dag/nodes/UnitaryRegularSquare.json)
at [AP4](../../../sheaf/dag/nodes/ACAP4.json). The
[short second summand](../../../sheaf/dag/nodes/UnitarySplitFactors.json)
has its own source action even below the rectangle range.
For (UT9) use [the doubled action](../../../sheaf/dag/nodes/UnitaryDoubleAction.json),
[Gram charts](../../../sheaf/dag/nodes/UnitaryHermitianGram.json) and
[absolute integration](../../../sheaf/dag/nodes/UnitaryGramAverage.json).
[Uniform density](../../../sheaf/dag/nodes/UnitarySiegelImages.json)
uses the sum over signatures. [Compact transfer](../../../sheaf/dag/nodes/UnitaryTestTransfer.json)
and [Lie differentiation](../../../sheaf/dag/nodes/UnitaryTestDerivative.json)
identify the polynomial image in each quotient.
[The coefficient at the doubled diagram](../../../sheaf/dag/nodes/UnitaryDoubledSelection.json)
then isolates one signature. For (UT7) the [absolute overlap](../../../sheaf/dag/nodes/ACAD4.json)
controls [truncation](../../../sheaf/dag/nodes/ACAD6.json) of the
[open pairing](../../../sheaf/dag/nodes/UnitaryOpenPairing.json).

[Matrix units](../../../sheaf/dag/nodes/UnitarySlotVanishing.json) and
[complete pairings](../../../sheaf/dag/nodes/UnitarySlotPairings.json)
give the two [homogeneous invariant identities](../../../sheaf/dag/nodes/UnitaryQuadraticPowers.json).
They apply in [the Howe argument](../../../sheaf/dag/nodes/HoweTensorContractions.json),
[the unitary rectangle](../../../sheaf/dag/nodes/ACAH2i.json)
and [the commutative lift](../../../sheaf/dag/nodes/JAMSLemma83.json).
For the six isometry types use [the two row ranks](../../../sheaf/dag/nodes/HoweDoubleImage.json)
for [uniqueness](../../../sheaf/dag/nodes/HoweCorrespondence.json),
[compact projections](../../../sheaf/dag/nodes/UnitaryCompactDenseRange.json)
for [the actual quotient maps](../../../sheaf/dag/nodes/ACV6.json),
and [the signed classes](../../../sheaf/dag/nodes/UnitaryRecordPairs.json)
for occurrence and injectivity of the polynomial projection.
In [J5](../../../sheaf/dag/nodes/ACJ5.json) use
[the fixed fibre](../../../sheaf/dag/nodes/UnitaryJointScheme.json),
[its Cayley transporter](../../../sheaf/dag/nodes/UnitaryIsometryChart.json)
and [evaluation on both sheets](../../../sheaf/dag/nodes/UnitaryJointEvaluation.json).
[The moving scheme](../../../sheaf/dag/nodes/UnitaryJointTop.json)
uses [split ranks](../../../sheaf/dag/nodes/UnitaryJointRanks.json) and
[the tangent calculation](../../../sheaf/dag/nodes/UnitaryTangentEquations.json).
For (OQ5) use [the ungraded source fibre](../../../sheaf/dag/nodes/OrdinaryFixedEvaluation.json).
[Infinitesimal conjugation](../../../sheaf/dag/nodes/UnitaryPowerDirections.json) and the same coordinate intersection argument prove [Y2](../../../sheaf/dag/nodes/ACY2.json) for the actual power ideals, including nonreduced test rings.

## Start at chapter 8

Read [the statement, parameter and proof by families](../src/chapters/written_unitarity.tex) through the conclusion on (2.2). The separate application at the end can be skipped. Section 8.2 constructs the strings of the given neutral element and checks the shift by the half-sum of positive roots. The ideal is defined using the full matrix group. Averaging on finite word spaces shows that the sum of the proper stable ideals over the character is proper. This argument also works when the orthogonal group permutes central characters. The dual complex groups supply parameters only.

[Chapter 41](../src/chapters/written_rankclosure.tex) proves the bridge between (2.2) and the rank tests on the symbols. [NC1–NC3](ac/rank-closure.md) construct the five skew specializations from an arbitrary rank inequality and prove strict dimension drop. Use (NR7) before inserting any bad pair. The lower bound in (NR8) uses the half-neutral list to control the pole. In (NR8t) apply the [two list formulas](../../CombUnipotent/Howe/WeylListTrace.lean) to the stable core. At a singular parameter extract precisely the order of the vanishing positive coroots before dividing. The [shift of the equations](ac/shift.md), [order calculation](ac/order.md) and [Euler estimate](ac/euler.md) are further steps. The opposite bound comes from the actual ideals. In (NR8a), apply [the prime growth drop](../../CombUnipotent/Theory/MixedBoundGrowthDrop.lean) to ordinary primes above the annihilator. A product of representatives over the finitely many conjugates proves that the sum with the specified stable ideal is proper. This allows [the power conclusion](../../CombUnipotent/Theory/MixedBoundPower.lean) even when the annihilator itself has several components. Thus (NR9) applies to every competitor in the packet. In the reverse direction it proves ideal annihilation for each constructed simple from the scalar action and the symbol bound. The two implications cover both orientations in a very even shape.

For the local steps in the two bounds use
[I172–177](ac/coordinate-derivations.md). In [U2](ac/euler.md)
the normal coefficients of the adjusted Euler field generate
the reduced orbit ideal. Its action on the last nonzero layer
of the cyclic module still detects nilpotent thickness.
In [SR2](ac/single-reduction.md) differentiate only in the
matrix variables. First relations hold over the whole smaller
symbol ring at the joint points. Use [the Rees cokernel](../../../sheaf/dag/nodes/UnitaryReesCokernel.json) and [individual denominator lifts](../../../sheaf/dag/nodes/UnitaryReesClearing.json) in (K3). For (DC3f)–(DC3g) use [exact completion](../../../sheaf/dag/nodes/UnitaryAdicExact.json), [the flat extension](../../../sheaf/dag/nodes/UnitaryAdicFlat.json) and [the coordinate test](../../../sheaf/dag/nodes/UnitaryAdicChart.json) at the specified point. [SR5](ac/single-reduction.md)
uses the second induction assertion only after proving the
support equality, as in [GQ4](parabolic/reduction.md).

The finite argument for **unitarity** is [I133](lifts/mixed-plane.md). Suppose the classes of positive, finite-length pair modules span the simple classes in the packet. In a linear combination giving one simple class, its coordinate is one. It occurs in some column. In each compact type orthogonal complements split submodules, and the skew adjointness of every real Lie letter preserves the perpendicular. The class therefore has a positive representative. This argument only needs spanning. In particular the proof can stop before the assertion in Theorem 2.3 that individual mixed columns are simple.

| Family | Construct the positive columns | Bound all competitors and check the join |
|---|---|---|
| Real and quaternionic general linear groups | [34](../src/chapters/written_linearform.tex) takes the cyclic span of a single exterior or constant compact type. The scalar and word growth calculations give the ideal on the span. | [LG1–LG3](ac/linear-pairs.md) compare the marked sign multiplicities with the upper bound. On the quaternionic row an odd height excludes the packet. The surviving list gives one class. |
| Unitary group and determinant cover | [35](../src/chapters/written_unitarylift.tex) lifts the indicated signed tail, with the two sheet characters and the open Gram integral. [AH3](ac/hom.md#ah3-the-two-local-computations-on-symbols) checks the actual graded quotient on a maximal minor. | [36](../src/chapters/written_unitarycount.tex) bounds arbitrary pairs by signed tails. At (UC10) the count in [ACount.lean](../../CombUnipotent/CountingProof/ACount.lean) evaluates the set of indices. Insert the equal bad heights by single trivial linear blocks. Each output has a unique shortened tail and every allowed tail occurs. See [UG1–UG4](ac/unitary-pairs.md). |
| Full orthogonal, symplectic, metaplectic and both starred groups at good parity | [40](../src/chapters/written_tailtests.tex) gives the finite labels and two sign tests. [31](../src/chapters/written_paintednorm.tex), [42](../src/chapters/written_scalarimage.tex), [39](../src/chapters/written_rallisbound.tex) and [32](../src/chapters/written_paintedcycle.tex) give the positive, nonzero quotient with its prescribed class. [29](../src/chapters/written_polyhowe.tex) proves simplicity and recovers the input. | [33](../src/chapters/written_goodcount.tex) bounds any finite list of distinct simple pairs. The zero orbit, forbidden starred tie, last determinant choice and repeated positive tie are included. See [PG1–PG3](ac/good-pairs.md) and [PT1–PT6](ac/tail-tests.md). |
| The same six groups after adding the paired bad rows | [38](../src/chapters/written_mixedspan.tex) constructs positive normalized inductions. Check (MS2) on continuous sections. Use [I135–144](lifts/full-axes.md) to separate them by their traces in all six rows. | [37](../src/chapters/written_mixedbound.tex) uses [3 through (P6)](../src/chapters/written_planes.tex) on the relative flags. The number of independent columns equals the upper bound even when the residual group is empty or a line. See [MB1–MB4](ac/mixed-bound.md) and [MS1–MS4](ac/mixed-pairs.md). |

### Which compact section model is used

For every scalar flag and every flag over a smaller unitary
action, use [J52–57 and J5](parabolic/compact-factors.md).
The right-translation model uses $P K$. Invert its argument
to obtain the left-translation model of N1. The [whole compact
Jacobian](../../../sheaf/dag/nodes/JAMSSectionJacobian.json)
yields the positive Hilbert norm after normalization. On smooth
coefficient vectors [J57](../../../sheaf/dag/nodes/JAMSSectionTraceJet.json)
identifies the Lie action including the positive half trace.
This includes the comparison at a nonunitary parameter in
(RB11), where we only use the section action.

In $M$ first identify the compact cover by C8m. Then
[J140–142](parabolic/mp-phase.md), [J143–144](parabolic/mp-levi.md)
and [J145–147](parabolic/mp-projection.md)
give the actual projection and its compatibility with induction
in stages. Use [J27](../../../sheaf/dag/nodes/JAMSSectionDeck.json)
before taking the genuine part. On the negative determinant
component a real linear factor has sheet $\pm\mathrm i$.
The residual compact root over the zero space still takes
both values.

### The linear flags

[I49–51](lifts/linear-columns.md) use just the cyclic span in
the compact flag model. For quaternionic matrices the open
fibre has scalar stabilizer differential by [I42](lifts/open-fibre.md).
It is already trivial by the additive one-parameter groups of
I44. The comparison I45–48 then gives uniqueness. This argument
does not use the real flag count. For real matrices the same
cyclic construction and the marked even moments give the
lower bound. For the upper bound in the
[type A node](../../../sheaf/dag/nodes/JAMSTypeAUnitarity.json)
take **any** finite list of distinct pairs and apply
[I54–66](lifts/arrow-opens.md) in the real row.
[I77–80](lifts/real-cut.md) give the following comparison.

1. The full orthogonal orbit and the divided line recover the
   pair. The two parity lists decouple at the sheet test.
   Keep both endpoint signs when deleting a cut by
   [RO4–5](ac/real-flags.md).
2. The [rectangular exchange](lifts/arrow-rank.md) gives one
   bound at each cut. For the other use
   [RG1–4](ac/symmetric-derivative.md) with
   [RC3–5](ac/derivative-columns.md). Take the minors before
   eliminating the extra variables. The excess one fixes
   the sum of the two bits.
3. [RW1–4](ac/marked-walks.md) and I80 inject the list into
   the box of choices for the lower bound. Appending one
   more class would contradict this bound on finite lists.
   No cell decomposition or general packet count enters
   this comparison.

### The two unitary rows

Start with [I52–53](lifts/signature-obstruction.md) for the
necessary conditions at one nonzero fibre. Use
[I33–37](lifts/unitary-columns.md) for coverage. For the Hom convention
in A08, a quotient on symbols gives an upper bound after
shortening each signed chain. The opposite inequality comes
from the single doubled diagram in (UT12), with all intermediate
signatures included in (UT7). Thus the positive test quotient
itself has rank one, even at repeated widths. Insert the paired
bad heights by trivial scalar characters on the individual
complex linear blocks. [I81–82](lifts/scalar-ranks.md) give the
rank in (UT7) and the disjoint supports at each insertion by
one specialization calculation on the actual symbol. The
ideal test then uses I40. The only numerical input about arbitrary
competitors is the upper bound in I37. It is now supplied
by [I76](lifts/unitary-upper.md) directly on the pairs.

1. [I54–57](lifts/arrow-lift.md) form the internal reduction
   by a **left** ideal and recover the original simple by
   untwisted invariants.
2. [I57a–62](lifts/arrow-charts.md) give the orbit fibre
   and normal derivative rules. [I63–66](lifts/arrow-opens.md)
   bound the word image on one normal layer. Test injections
   and reverse surjections in their own polarizations.
3. [I67–70](lifts/arrow-rank.md) give the rectangular
   rank inequality and enlarge the acting group on the
   existing simple. [I71–76](lifts/unitary-upper.md) read
   adjacent drops and handle the terminal pair of odd
   bits. This replaces the use of C-2.15 at I37.
   It also avoids C-2.16 and A-12.5.

### The lower bound before occurrence is known

For the ordinary and starred good cases keep the lower bound
in [(DC3)](../src/chapters/written_paintedcycle.tex) and the upper bound from (DC1) and (DC5)
separate until the comparison on each signed orbit. The new
[application at DC3](../../../sheaf/dag/nodes/DoubledRankInduction.json)
uses just the fixed extensions in (RB11). The calculation of
(9.38) for them is [I160–163](lifts/doubled-ranks.md) with
correction A06. First descend the class equality to the
containing shape. At one minimal prime through each representative
read the length by [all ideal layers](../../../sheaf/dag/nodes/DoubledOpenLength.json).
In the quadratic case [each lifted path](../../../sheaf/dag/nodes/DoubledPuncturedLength.json)
reads its own summand before adding the answers.
The local computation (DC3a)–(DC3h) and the two reductions (DC3i)–(DC3j)
give the same signed coefficient, counted once per normalized
induction. The [pair argument I83–87](lifts/doubled-pairs.md)
uses this equality as follows.

1. Pair each preceding space with its conjugate as in
   [I154–159](lifts/same-integral.md). [Regular columns](../../../sheaf/dag/nodes/UnitaryRegularColumns.json) give [PI7](../../../sheaf/dag/nodes/WeakRegularPower.json) at the endpoint.
   [PI8](../../../sheaf/dag/nodes/UnitaryCutIntegral.json) bounds the error for each finite cutoff.
   Use the splittings of (PI9) for positivity of the first pairing. Its [radical quotient](../../../sheaf/dag/nodes/UnitaryPositiveIteration.json)
   may still be zero. Use this very pairing at order $n-\nu$
   for the [second integral](../../../sheaf/dag/nodes/UnitaryAuxiliaryPairing.json).
   Its ordinary convergence and the absolute double integral
   follow from $n+m-2\nu>0$ and $D\ge\delta$ in I84.
   The two applications of (W4) bound the actual symbols.
2. Start from the scalar image on the given split space in
   [chapter 42](../src/chapters/written_scalarimage.tex).
   Use the two onto fibre maps (RB11), reciprocal test (RB12)
   and [factorization through both radicals](../../../sheaf/dag/nodes/UnitarySecondPairMap.json).
   [The smaller term](../../../sheaf/dag/nodes/UnitarySmallerTerm.json)
   has zero top rank even when the intermediate size is two.
   This gives the required inequality of [chapter 39](../src/chapters/written_rallisbound.tex).
3. Compare the two sums at each signed orbit. Use A-10.4 to
   detect the first defect, and then the finite survival test
   of [I90](lifts/good-records.md) or (PT3)–(PT4).
   Apply the polynomial graph theorem **after**
   nonvanishing. On the original polynomial quotient use its
   central scalar and I40–41 to kill the projection kernel.
   Retain the positive radical quotient for the next step.

Use [the records](lifts/good-records.md) to separate construction
and exhaustion. Start with [the seed lines](../../../sheaf/dag/nodes/UnitaryRecordStart.json) and [the orders at each deletion](../../../sheaf/dag/nodes/UnitaryRecordMargins.json). Use [survival and class equality](../../../sheaf/dag/nodes/UnitaryRecordClassStep.json) before [the polynomial kernel test](../../../sheaf/dag/nodes/UnitaryRecordProjection.json). For the [single-line test](lifts/record-lines.md)
read the stabilizer action on each occurring term by trace.
At excess zero the [length-two reflection](../../../sheaf/dag/nodes/UnitaryRecordReflections.json)
gives the shorter length-one reflection including the input twist.
For [ordinary injection](../../../sheaf/dag/nodes/UnitaryRecordInjection.json)
the positive first cut at a tie recovers the two ordered
signature coordinates in (PT5). The two positive tests
need not hold on a common term. Cancel the twists before
[recovering the preceding pair](../../../sheaf/dag/nodes/UnitaryRecordPrevious.json) by the reverse polynomial correspondence.

For the reverse inequality use the
[coupled simple](../../../sheaf/dag/nodes/OrdinaryCoupledSimple.json)
of [I93–102](lifts/ordinary-descent.md). The scalar
comparison at zero follows already from the reduced
PBW quotient. At a strict alternating step the two
maximal ranks are both visible. At a first tie retain
the full reflection in [I97](../../../sheaf/dag/nodes/OrdinaryUnusedReflection.json).
When the two maxima are complementary the opposite chart
gives the same smaller pair and [the formal rotation](ac/rotation.md)
excludes two different determinant exponents. Thus
[the alternating step](../../../sheaf/dag/nodes/UnitaryAlternatingStep.json)
needs just shorter orthogonal exhaustion.

For the [orthogonal step](lifts/orthogonal-return.md)
recover a single smaller simple and two determinant bits
across the frame opens. The symbol rank at a contributing
point can be lower than the largest coordinate rank.
Apply the [axis test](../../../sheaf/dag/nodes/OrthogonalAxisRank.json)
only when the whole smaller symbol satisfies the required
one-block bound. I105 gives this at equality even when
the smaller list starts with a tie. The [bit assignment](../../../sheaf/dag/nodes/UnitaryOrthogonalStep.json)
then injects a separated list into the records.

[I109](../../../sheaf/dag/nodes/UnitaryOrdinaryCoverage.json)
proves both directions by induction on positive rows,
retaining the two position bounds on returning to the
orthogonal type. No packet-size formula from Counting
or A-3.6 enters this good-parity proof.

For $C^*,D^*$ in good parity there is
[a direct proof of coverage](../../../sheaf/dag/nodes/UnitaryStarredCoverage.json).
Use the doubled comparison on the prescribed diagram.
A competitor over the same top has the same scalar
differential on every filtration by I42. The stabilizer is
connected, the possible gradings differ by an integer shift
and I91 bounds the boundary in the compact slice. Thus
I45–47 apply to the diagonal, including at the point orbit.
The conclusion concerns the full pair. It does not
require an upper bound by paintings.

### The first mixed case

Use [the global operator image](../../../sheaf/dag/nodes/MixedWordImage.json)
at the invariant central evaluation. A boundary kernel would
embed its left annihilator quotient in a finite sum of
modules supported off the top, contradicting maximality.
For [the simple lift](../../../sheaf/dag/nodes/MixedSimpleLift.json)
compare the lengths on the unique top flags. A quotient
is generated by the images of the original simple and
its sections already recover that simple. By [the last
plane](../../../sheaf/dag/nodes/MixedTableRecovery.json)
each competitor determines a good residual simple.
This also handles zero residual rank and impossible signatures.

With one jump the primitive-line and torus tests leave only
the nondegenerate open orbit. [I116–117](lifts/mixed-operators.md)
construct the real plane and evaluate the generating
sections in compact frames. The resulting injection is into
the actual normalized induction with the common cover sign.
Pull back its invariant inner product. Proving that the
whole induction is simple would be a further assertion.

### Several jumps on the full group

For the [two cuts](lifts/mixed-cuts.md) always take
the normal kernel before evaluating on the base orbit.
The original generators yield nonzero sections on the
**whole** relative flag. At a merged cut the two rank
bounds control the common-plane slots. At a prefix use
the [triangular dimension bound](ac/triangular-detection.md)
to force the top, including with mixed rows still left.

For the largest remaining plane [I126–129](lifts/mixed-plane.md)
use the last nonzero ideal power on the primitive
invariants and the Rees comparison of sections at the
unique flag. In [the graph argument](../src/chapters/written_planes.tex)
the variable second plane carries no derivatives.
This excludes crossings of the form slots. I130
encodes a run of length $m'$ by a single integer in
$[0,m']$. Recover all the even entries before propagating
any bits, since the comparison of bits fixes the table.

The [upper bound](../../../sheaf/dag/nodes/UnitaryMixedBound.json)
applies to any finite list. It implies finite length of
[the positive columns](../../../sheaf/dag/nodes/UnitaryMixedColumns.json)
by a finite set of compact projections. The [coverage
criterion](../../../sheaf/dag/nodes/UnitaryMixedCriterion.json)
does not identify a column label with the code of the
simple which it contains. It needs linear independence
of the multiplicity columns, automatic for $bh\le1$.

[The full trace argument](lifts/full-axes.md) supplies
this independence. [Uniform multiplicity](../../../sheaf/dag/nodes/UnitaryOrbitMultiplicity.json) and the [compact character sum](../../../sheaf/dag/nodes/PositiveCompactGrid.json) give [trace norm convergence](../../../sheaf/dag/nodes/UnitaryTraceBands.json) with $j>\dim K/2$ powers of $D_K$. At I135 the trace is the actual trace
on a positive column, so a relation among multiplicities
would give a relation of distributions. Use normalized
restriction to bands and partition the fixed flags by
axes. I141 gives a differential equation in every axis
retained in the good factor. On real lines I143 uses
[I25–26](lifts/paired-tests.md) with every assignment.
On quaternionic lines I142 tests with the constant
function on each unit group. The equation has no even
integral root, whereas every leading entry on the linear
side is even. Its coefficient survives averaging even
at zero and at repeated levels. These two tests recover
a relation on the residual traces for each block label.
I144 uses [finite isolation](../../../sheaf/dag/nodes/UnitaryWindowIsolation.json), [the joint image of compactly supported tests](../../../sheaf/dag/nodes/UnitaryWindowSpan.json) and [one smooth test per residual class](../../../sheaf/dag/nodes/UnitaryWindowTest.json). [The support argument](../../../sheaf/dag/nodes/UnitaryResidualSupports.json) places all these tests in a common choice of intervals with both residual sheets retained.

## The given representation and the pair

[Chapter 43](../src/chapters/written_finitepair.tex) gives two ways of entering the proof. For the uniform mathematical argument use all ten rows. For the formalization first use the proved reductions (JP1) and (JP2). They omit several entire series of parameters. A positive-dimensional metaplectic group still requires the principal dual case. The reduction on classical groups uses [the finite-piece criterion](../../CombUnipotent/Theory/JAMSPieceReduction.lean).

For an arbitrary action on one of the six classical groups (JP4) identifies the two auxiliary vacua on the full compact cover. Thus [the fixed cover](../../CombUnipotent/Homogeneous/DataCover.lean) and [the real compact map](../../CombUnipotent/Analysis/IntegralCycleFamilyRecognition.lean) give the hypotheses of [finite_coordinates](../../CombUnipotent/Howe/FiniteUnique.lean) without a choice of dual partner. Formula (JP5) compares every generator with the differential used by (2.2). Use [finiteTypes_of_length](../../CombUnipotent/Howe/RestrictedBidual.lean) and [real_finiteTypes](../../CombUnipotent/Howe/SheetTests.lean) to get finite compact multiplicities. On the four type A rows (JP6) proves the same assertion by restricting traces of matrix powers to the real Cartan summand and averaging polynomial coefficients. This precedes all occurrence and orbit tests.

For the direct argument take the identity quotient in (JP7) by [M4](lifts/trace-finiteness.md). Its projection need only be algebraic. Only the composite with a single compact projector has to be continuous at the start of (UF2).

In every row the count and the test for equality are on admissible $(\mathfrak g,K)$-modules. The compact group is the full one. [Chapter 28 through (UH4)](../src/chapters/written_hilbert.tex) integrates the positive action using analytic vectors and descent along the compact deformation. Start with the [isometries on the completion](../../CombUnipotent/Analysis/PositiveBridge.lean) for the compact group alone. The derivative of the exponential on the common ball gives (UH3) by the same finite commutator identity on the pair and on matrices. This gives the specified group and the specified compact-finite space.

As an alternative to [I146–152](lifts/one-coordinate.md), [chapter 30](../src/chapters/written_givenform.tex) returns to the action in the published definition of $\operatorname{Irr}(G)$ on p. 5. Let $F$ be that space. Its compact-finite module has finite length by hypothesis. Choose a simple quotient with the inherited ideal and sector. Use (UF2) on its compact projections, then (UF3)–(UF8) to sum these maps continuously into its unitary completion. The intertwiner is nonzero and its closed kernel is invariant, hence zero by irreducibility of $F$. The image contains the dense simple module. Pulling back the inner product gives (UF9). The last Lean step can use [series_unitary_simple](../../CombUnipotent/Theory/JAMSSeriesIsometry.lean) for an arbitrary group. It reverses the slots of the Hilbert form to make the first one linear. This uses neither an equivalence of categories nor a uniqueness theorem for smooth realizations.

## Where the paper needs care

| Passage in the published proof | Argument used here |
|---|---|
| Definition 3.14 and §§11.2–11.5 | Use the whole segment of the first left column in type D. At repeated ties use the two separate survival tests and the minimum of the first signed coordinate, followed by reverse polynomial recovery. No unrestricted version of Lemma 11.10 is used. |
| §§4, 6, 8 and 9 | Retain the vacuum character in the symbol calculation. [M1–M5](ac/marks.md) transport the two determinant tests. [Y1–Y7](ac/minors.md) compute the weak induction lengths including the exceptional primitive plane. The projection to a position space in [SC1](ac/symplectic-source.md) uses [DL5](ac/differential.md) with coefficients. |
| Lemmas 6.3, 6.4 and 6.16 | [Chapter 44](../src/chapters/written_spherical.tex) computes the real root multiplicities, compares both triangular conventions and proves the spherical estimate up to the chamber walls. The DAG gives [the triangular coordinates](../../../sheaf/dag/nodes/UnitaryWittFlags.json), [the conull cell on the identity orbit](../../../sheaf/dag/nodes/UnitaryFlagPivots.json) and [the flag density](../../../sheaf/dag/nodes/UnitaryOppositeDensity.json). Apply (XI4) to the middle compact average in (PI8) and (RB12). For (RI3) only the density bound (XI3) is needed. In Lean use [the matrix model](../../CombUnipotent/Analysis/SphericalRootsNative.lean) with the matched signature, [the actual extension](../../CombUnipotent/Analysis/SphericalRootsExtension.lean) and [the radial lemmas](../../CombUnipotent/Analysis/NativeRadial.lean). |
| Lemma 7.11 and Theorems 7.12, 10.2 and 10.9 | Use the corrected loss in (PI10). For two or more rows the first margin is $R_1-R_2+2c$ with $2c=2$ or $4$. Thus the first loss vanishes even at equality. One row starts from a compact source. The smaller starred term uses the strict inequality $D-2>0$. |
| Lemma 10.6 | [Chapter 42](../src/chapters/written_scalarimage.tex) gives the required part of 7.9 and 7.10 on the original ambient cover. The maps are evaluation at zero after translation, with the prescribed twists. The proof uses the Haar radical and compact images. No strict sequence of smooth spaces is required. [RP1–RP5](ac/rallis-pairs.md) explain (RB1)–(RB16). On the actual compact types the second integral sum accounts for every top rank. The smaller polynomial quotients contribute zero there, including size zero. |
| Theorem 12.5 | Use $V\otimes\overline W=\operatorname{Hom}(W,V)$ and $F\mapsto gFh^{-1}$. The two bounds in [the unitary calculation](ac/unitary-pairs.md) force rank one at the specified signature. This supplies occurrence directly. |

**Scalar comparison in the double lift.** The SHEAF route uses [the position calculation](../../../sheaf/dag/nodes/UnitaryScalarPosition.json), [absolute margins](../../../sheaf/dag/nodes/UnitaryScalarMargin.json), [the cutoffs](../../../sheaf/dag/nodes/UnitaryScalarCutoff.json) and [the compact tests](../../../sheaf/dag/nodes/UnitaryScalarCompactTests.json). The [reciprocal pairing](../../../sheaf/dag/nodes/UnitaryScalarReciprocal.json) gives the [lower polynomial arrow](../../../sheaf/dag/nodes/UnitaryScalarLowerArrow.json) and the [minor calculation](../../../sheaf/dag/nodes/UnitarySmallerMinors.json) kills its contribution at every doubled top. [SQ1–SQ6](ac/scalar-image.md) start with the generic frames in the position space. Integrating compact cutoffs proves that the scalar Haar radical is killed by the section map. Compact elimination and the Gaussian creation identity then give the required spanning statement. For $C^*$, paired highest weights either cross the thresholds in (RI10) strictly or meet exactly one of them. Equality singles out an image at size $N-2$ in the reciprocal series. Transpose these maps using the Haar forms. The compact orthogonal projection in (RI11) produces the precise polynomial surjection used at (RB16).

For Lean keep [the actual rows and block maps](../../CombUnipotent/Analysis/NativeRallisFamily.lean). Use [finite surjectivity](../../CombUnipotent/Theory/GoodIntegralOscillatorCWUpperDirect.lean) and injectivity to see that a preimage of a compact-finite vector is compact finite. In the remaining row use [compact exactness on these upper copies](../../CombUnipotent/Analysis/NativeRallisStarCompact.lean). This proves the cokernel assertion for (RB4). The pullback of a compact-finite test is represented by the actual Haar form. The last section of chapter 42 explains why these choices work through (RB16) without asserting that an arbitrary Frobenius map is literally evaluation at zero.

**Two separate uses of Howe duality.** The polynomial relation (JH1) gives at most one simple quotient with multiplicity one, and recovers an input from an occurring output. The existence of a nonzero quotient comes separately from (DC1)–(DC5). The two sums bound the same ranks in opposite directions. Every intermediate difference is effective, so equality forces each difference to vanish. Detection on the interval of the first defect then gives its vanishing. Positivity comes from the norm estimate and the integral on the quotient by its radical. This order avoids assuming occurrence, an equality of cycles or unitarity in the correspondence statement.

**Apply the existing proofs to the same vectors.** [The vacuum comparison](../../CombUnipotent/Howe/VacuumModel.lean) fixes a single polynomial model for the real pair. Use [joint_equiv](../../CombUnipotent/Howe/AlgebraicDescent.lean) with the input itself and [algebraic_howe](../../CombUnipotent/Howe/AlgebraicHowe.lean) with both covers. In the tensor version the first output is the restricted dual. [Finite multiplicities](../../CombUnipotent/AC/LiftMultiplicity.lean) and [finite length](../../CombUnipotent/AC/RealizedLength.lean) hold on the full quotient even before the lower bound. Use [the prescribed bound](../../CombUnipotent/Analysis/NativeLift.lean) and [the declaration `positive`](../../CombUnipotent/Analysis/NativePositive.lean) with exactly the same matrix integral. The latter only needs strong continuity, a dense antilinear comparison, a positive form with the stated normalization and the two parameter inequalities. The final sections of chapters 29 and 31 spell out these specializations. The comparison on compact vectors, the two orbit bounds and the kernel argument must still refer to this particular projection.

## Reproduce the reading list

From the project root use a new output directory.

```sh
python3 tools/jams21.py --output /tmp/jams21
```

[The extractor](../../../tools/jams21.py) creates a standalone TeX entry point with the shared macros and a JSON index. Run it without `--output` for the index checks alone. The 20 chapters and extracts retain the original chapter numbers. The PDF contains the central argument. Its links lead to the proofs of subsidiary results. In particular a numbered equation in parentheses and a companion step with the same letters are separate targets.

The JSON field `lean.calls` groups the selections by chapter. Each row records the equation or section, the local label, the chosen declarations and their use. The check fails if a direct chapter and label pair is missing, repeated or stale, if the place no longer exists, or if the name is absent from that very statement. The field `lean.history` locates previous replay records by name only.

The scoped check takes the union of the written links and follows the declared prerequisites, keeping two separate graphs. It also checks the companion selection against the paper tag. A step indexes the assertion in its `output` column. A shared source section can include other assertions, variants or later applications. The source of a local blueprint label contains its statement, hypotheses and proof. Reachability checks that these texts can be found. It cannot decide whether every appeal is justified.

This audit stops at Theorem 2.1. The separate extensions of Theorem 2.2, a classification of representations of complex groups and the general counting results beyond the bounds above are outside its scope.
