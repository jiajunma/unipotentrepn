# Written proofs of the two papers

[Open the public blueprint](https://bmsz-proof-atlas-95.hoxide.chatgpt.site) · [Search the paper records](entries.tsv)

**Audit of [95cd72e51](https://github.com/jiajunma/unipotentrepn/tree/95cd72e51).** The local arguments give several routes to the main results. The project does not yet document a self-contained derivation of both papers. A reference to a named theorem outside the repository remains an input until a local proof or a bypass covers the same objects, parameters and boundary cases. Even a local proof must be checked recursively. The review below follows the main junctions. The index checks references across the whole corpus. It does not certify every inference in the prose.

**Classification and Counting.** In both papers, representation labels are isomorphism classes of simple admissible $(\mathfrak g,K)$-modules. Keep the given full compact group, component and deck actions. Use submodules, ordinary quotients and algebraic tensor products. Prove existence, simplicity, the isomorphism test and exhaustion for pairs. The unitarity argument separately produces representations on Hilbert space. See the [project instructions](../../../AGENTS.md#representation-classification-counting-and-unitarity).

## JAMS Theorem 2.1

[Proof and scope](THEOREM21.md) · [Lean reductions and assumptions](THEOREM21_LEAN.md) · [Read the ten rows](https://bmsz-proof-atlas-95.hoxide.chatgpt.site/jams21.html) · [Theorem 2.1 PDF](https://bmsz-proof-atlas-95.hoxide.chatgpt.site/jams21.pdf)

**SHEAF proof.** [U3–U4](lifts/full.md) give [A-2.1](../../../sheaf/dag/nodes/JAMSTheorem21.json) from [pair positivity](../../../sheaf/dag/nodes/JAMSPacketPositive.json) and [the form on the given action](../../../sheaf/dag/nodes/UnitaryOriginalForm.json). Use [the four type A rows](../../../sheaf/dag/nodes/JAMSTypeAUnitarity.json) and [the six full isometry rows](../../../sheaf/dag/nodes/UnitaryFullIsometry.json). The latter combine a finite-list bound with [real](../../../sheaf/dag/nodes/UnitaryRealAxes.json) and [quaternionic](../../../sheaf/dag/nodes/UnitaryQuaternionAxes.json) tests on the positive columns. These tests need traces only for constructed unitary actions.

The [two-coset argument](lifts/full.md#u5-a-nonzero-orthogonal-remainder) is also available for [A-2.3](../../../sheaf/dag/nodes/JAMSTheorem23.json), using [C-2.20](../../../sheaf/dag/nodes/CountingTheorem220.json). The [determinant criterion](../../../sheaf/dag/nodes/JAMSProposition121.json) treats the action before completion. Neither stronger conclusion is required for A-2.1. The formal target remains conditional.

For the direct application start with [I21–24](lifts/theorem21-input.md)
and [M0–8](lifts/trace-finiteness.md). Use the coefficient test
[I25–26](lifts/paired-tests.md) on all assignments in I143.
I27–29 also treat the alternative through special orthogonal groups. For the current proof of the
projection bound follow [S1–8](lifts/one-frequency.md) and
[I30–32](lifts/frequency-application.md). [F7–8, F14–16 and I168–171](lifts/common-observation.md)
check [finite types](../../../sheaf/dag/nodes/UnitaryRankFinite.json)
on the completion, [the compact estimate](../../../sheaf/dag/nodes/UnitaryCommonAlternative.json)
and [one family before selection](../../../sheaf/dag/nodes/UnitaryCommonSample.json).
[The path argument](../../../sheaf/dag/nodes/UnitaryCompactPathBound.json)
uses height one on the compact subgroup and transfers back by F7.
For the last step use
[I146–152](lifts/one-coordinate.md) on the given space, with
[the first output](../../../sheaf/dag/nodes/UnitaryOutputExclude.json)
and [one resolvent scale](../../../sheaf/dag/nodes/UnitaryResolventScale.json).
[L8–9](lifts/compact-sum.md) give an alternative by summation.

Apply [I38–41](lifts/packet-growth.md) at [J2](counting/linear.md).
[I180–181](lifts/center-values.md) separate the [fixed
central values](../../../sheaf/dag/nodes/UnitaryCentralValues.json).
[I182–185](lifts/confluent-trace.md) give [the fixed line](../../../sheaf/dag/nodes/UnitaryListMoment.json),
[the signed confluence](../../../sheaf/dag/nodes/UnitarySignedConfluence.json)
and the [single coefficient](../../../sheaf/dag/nodes/UnitaryPoleMonomial.json)
that supplies a [finite translation grid](../../../sheaf/dag/nodes/UnitaryPoleGrid.json)
for the half-neutral bound.
Use [I186–190](lifts/inserted-trace.md) to obtain
[one Laurent field](../../../sheaf/dag/nodes/UnitaryShiftField.json),
[the word recursion](../../../sheaf/dag/nodes/UnitaryInsertedTrace.json)
and [a functional on symbols](../../../sheaf/dag/nodes/UnitarySymbolTrace.json).
[The Weyl action](../../../sheaf/dag/nodes/UnitaryWeylVector.json)
gives [the ideal estimate](../../../sheaf/dag/nodes/UnitaryIdealDimension.json)
via U4 on one vector. [I191–194](lifts/rank-euler.md)
derive the [Euler estimate](../../../sheaf/dag/nodes/UnitaryRankEuler.json)
from [rank](../../../sheaf/dag/nodes/UnitaryRankProjection.json),
[normal trace](../../../sheaf/dag/nodes/UnitaryNormalTrace.json)
and [the radical](../../../sheaf/dag/nodes/UnitaryRankRadical.json).
[I178–179](lifts/finite-projection.md) give the [growth
bound](../../../sheaf/dag/nodes/UnitarySymbolEstimate.json)
on arbitrary finite symbols directly from linear coordinates.
[The power argument](../../../sheaf/dag/nodes/UnitaryIdealPower.json)
handles a nonstable annihilator and the [rank test](../../../sheaf/dag/nodes/UnitaryRankLength.json)
proves length once the symbol bound and central scalar hold.
[I172–177](ac/coordinate-derivations.md) apply the same
[injectivity argument](../../../sheaf/dag/nodes/ACCoordinateInjective.json)
to the [reduced orbit equations](../../../sheaf/dag/nodes/ACOrbitEquations.json)
and the [first symbol relations](../../../sheaf/dag/nodes/GoodMomentRelations.json).
Only [the second assertion](../../../sheaf/dag/nodes/GoodJointReduced.json)
of the deletion needs the smaller ideal reduced on its top.

For the linear rows the [positive cyclic spans](lifts/linear-columns.md)
give the lower bounds by word growth and marked moments.
[Open orbit fibres](lifts/open-fibre.md) give quaternionic
uniqueness, with the [diagonal comparison](../../../sheaf/dag/nodes/UnitaryLiftFibreKernel.json)
proved for homogeneous lines and boundary of codimension
at least two. In the determinant cover keep the sheet
through [the parity calculation](lifts/signature-obstruction.md).

At the good painted steps of A-2.1 use [I83–87](lifts/doubled-pairs.md).
[I154–159](lifts/same-integral.md) pair the positive inputs
with their conjugates. [The matrix cutoff](../../../sheaf/dag/nodes/UnitaryCutIntegral.json)
and [the six splittings](../../../sheaf/dag/nodes/UnitarySplitOscillators.json)
prove positivity for the actual integral at the endpoint.
The auxiliary quotient needs only the second convergence test.
The [two maps and the reciprocal pairing](../src/chapters/written_rallisbound.tex)
give a map from the actual second quotients whose cokernel
has zero top rank. Keep the smaller polynomial quotient of
(RB16) separate from this positivity argument. Detect the
first class before invoking the graph theorem.
For actual normalized sections use [the full compact Jacobian
and J52–57](parabolic/compact-factors.md) with the [lifted
projection J145–147 and J27](parabolic/mp-projection.md).
The trace in the derivative is the real radical trace.
For the induced side of (DC3), [I160–163](lifts/doubled-ranks.md)
compute [one length per signed orbit](../../../sheaf/dag/nodes/DoubledWeakAxes.json)
on the whole normalized pair. The number of roots per layer and
the number of scalar extensions are independent factors.

Use [I88–92](lifts/good-records.md) for the parameters.
[I164–167](lifts/record-lines.md) read the ordered group and the
twists directly on the [actual lines](../../../sheaf/dag/nodes/UnitaryRecordLine.json).
At a tie one unused reflection decides survival. At excess
zero length two gives the shorter length-one signs.
In ordinary type the two [positive cuts and recovery](../src/chapters/written_tailtests.tex)
give distinct simple pairs by the reverse correspondence.
In starred type every competitor meets a signed top and
the common scalar stabilizer action on the two fibres,
with the boundary bound, gives an isomorphism there by
lifting the diagonal. This proves starred good exhaustion
without a count.

For the alternating upper bound [I93–102](lifts/ordinary-descent.md)
use the [coupled quotient](ac/coupled.md) of the actual
competitor. In the tied case compare the two [frame charts](ac/rectangular.md)
before applying [the polynomial rank exclusion](ac/rotation.md).
The shorter orthogonal exhaustion in I102 is a premise of
the step. Keep the rank data for the return to that type.

[The return I103–109](lifts/orthogonal-return.md) supplies
that shorter result by simultaneous induction. First
compare the simple radial extensions across the Gram
opens. Use the two actual ranks of the smaller pair to
bound the moment blocks on its whole support. Only on
a saturated axis apply the [formal Gram calculation](ac/gram-heat.md).
Then the bit table I108 needs a single record per member.
This completes the direct upper bound at good parity.

For a nonempty half bad list [I110–115](lifts/mixed-operators.md)
retain the actual operator kernel and just the injection on
graded sections of [the lift](ac/flag-lift.md). The [dense
flag](ac/flag-orbits.md) gives two tables and a single good
simple. For one jump I116–117 pull the induction norm back
along an injection. Several jumps require an additional
argument since the common plane can have paired slots.

For several jumps use [I118–125](lifts/mixed-cuts.md) to
test the prefix and the merged flag separately. The
[graph argument](../src/chapters/written_planes.tex) uses
[I126–128](lifts/mixed-plane.md) on the extension for a
fixed plane. I129–131 then give the bound on finite lists
by decoding the even entries before comparing bits.
I132 gives positive columns and finite length at the
actual ideal. For I133 apply [I134–145](lifts/full-axes.md)
to the actual traces. The general competitor needs no
group realization until after the coverage proof.

For the real upper bound [I77–80](lifts/real-cut.md)
connect the ordered lift to [RO4–6](ac/real-flags.md).
Use [the Schur calculation](ac/symmetric-derivative.md)
and [the derivative quotient](ac/derivative-columns.md)
on the same section. [The walk](ac/marked-walks.md)
then gives one integer per distinct height and hence
the same size bound as the marked cyclic construction.

For both unitary rows start the upper bound at
[the ordered lift](lifts/arrow-lift.md). The [orbit charts](lifts/arrow-charts.md)
give the [two full-rank tests](lifts/arrow-opens.md) by a word
estimate. At (UC8) use [I70](lifts/arrow-rank.md) to supply
two independent actions on the existing simple. The
[diagram injection](lifts/unitary-upper.md) proves (UC10).

For the two unitary rows use [I33–37](lifts/unitary-columns.md)
at [the type A application](../../../sheaf/dag/nodes/JAMSTypeAUnitarity.json).
Use the leading symbol inequality and the double integral
at the good columns. The [same scalar rank formula](lifts/scalar-ranks.md)
gives the coefficient on the induced side of (UT7) and
separates the flag insertions at paired bad heights.

For the weak lower bound see [chapter 32, (DC3a)–(DC3j)](../src/chapters/written_paintedcycle.tex).
[The ten claims](../../../sheaf/dag/nodes/DoubledRankInduction.json)
feed the [two sums](../../../sheaf/dag/nodes/ACE5.json).
The two inductions in $B,D$ and the two lift tests in $C,M$ have distinct roles.

The separate reader starts at chapter 8, keeps the original chapter numbers and ends with the form on the given action in chapter 30. The [open verification task](https://github.com/jiajunma/unipotentrepn/issues/707) concerns the formal proof.

[Integrating a positive pair](../../../sheaf/dag/nodes/IntegratePositivePair.json)
uses the common exponential radius on the specified group. In the
alternative via summation for an original action in (2.2), [F1](lifts/forms.md) selects one simple
quotient. The [polynomial estimate](../../../sheaf/dag/nodes/PositiveFrequencyBound.json)
and [compact summation](../../../sheaf/dag/nodes/JAMSGivenPositive.json)
then pull its form back to that action. [F2–F3](lifts/forms.md)
use the same estimate on each simple unitary summand to compare the
left radicals for a separately prescribed pairing in 6.15. The latter
argument needs positivity on finite tensors, proved separately.
A-2.1 uses the conjugate from the outset by I154, so F2–F3
are unnecessary there.

## New written arguments

[Read the 44 chapters together](https://bmsz-proof-atlas-95.hoxide.chatgpt.site/written.pdf). These are mathematical drafts for review. Their premises are listed in the text. No Lean status has been promoted.

| Start with | Argument | Remaining dependency |
|---|---|---|
| [Polynomial lines](../src/chapters/written_lines.tex) | Projectors, growth, rank one and the intrinsic least-degree type | Comparison with the special and Springer classifications |
| [Tensor products](../src/chapters/written_cells.tex) | A faithful bimodule test, kernel estimate, cell comparison and weighted count | Identification of the geometric labels for the pair category |
| [Moving planes](../src/chapters/written_planes.tex) | Relative plane test, adjacent ranks, repeated heights and entirely bad induction | For mixed induction continue with separation and the common-constituent test |
| [Marked Cartans](../src/chapters/written_cartans.tex) | Relevance, the revised C-6.11, parameter gluing and its inverse | [Standard and simple vectors](klv/standards.md) |
| [Changing parabolics](../src/chapters/written_induction.tex) | Finite trace separation, the [formal intertwiner](../../../sheaf/dag/nodes/PairGaussianJet.json) and [parabolic independence](../../../sheaf/dag/nodes/PairParabolicIndependence.json) on pairs | [Both induction rules](../../../sheaf/dag/nodes/CountingStandardStages.json) and [the two squares](../../../sheaf/dag/nodes/CountingLemma94.json) |
| [Separating inductions](../src/chapters/written_separation.tex) | Real split axes, a radial differential equation and signed string recovery | Local packet and upper count arguments, then the common-constituent test |
| [A common constituent](../src/chapters/written_overlap.tex) | A normal jet, the opposite residue obstruction, and both symbol inclusions | The unitary partial isometry of chapter 28, support detection and the independent columns above |
| [Positive forms on the ten rows](../src/chapters/written_unitarity.tex) | All ten rows of A-2.1, with the reductions to local arguments and the pair test (U1) | Review of the underlying arguments, especially the moving-plane bound and the separated trace |
| [Counting at a fixed real form](../src/chapters/written_counts.tex) | Restriction, determinant twists, the good and mixed counts, and the common-dot bijection | The upper bound and the independent classes, plus the corrected finite selections |
| [Real forms beyond the table](../src/chapters/written_central.tex) | Finite maps, products, scalar characters of SU, and the two parameters of complex SL via equality of symbol supports | Apply chapter 11 for the real fixed group |
| [Real structures](../src/chapters/written_realforms.tex) | Matrix forms, D₄, integration on covers, real points, maximal compact subgroups and admissibility for [#803](https://github.com/jiajunma/unipotentrepn/issues/803) | Use the next comparison for exchanged factors |
| [Two central traces](../src/chapters/written_periods.tex) | Equal parameters in the complex matrix case and exclusion of genuine complex spin, including singular rows | Chapters 20–23 for positivity at equal parameters [#804](https://github.com/jiajunma/unipotentrepn/issues/804) and chapters 13 and 19 for fixed spin factors [#805](https://github.com/jiajunma/unipotentrepn/issues/805) |
| [Genuine quaternionic spin](../src/chapters/written_qspin.tex) | Obstruction at odd lengths, exchange of adjacent flag steps, the closed position and a positive induction for every allowed signed top | See chapter 19 for real signatures [#805](https://github.com/jiajunma/unipotentrepn/issues/805) |
| [Complex flag models](../src/chapters/written_complexflags.tex) | Component group bound (J1) for all common parameters and positivity for the scalar flag families listed at the end | Use chapters 20–23 for unrestricted parameters [#804](https://github.com/jiajunma/unipotentrepn/issues/804) |
| [Real signature spin](../src/chapters/written_sigspin.tex) | Odd length obstruction for every parameter and the complete single bad pair argument for B and D | Chapter 19 includes several pairs and the nonempty good part [#805](https://github.com/jiajunma/unipotentrepn/issues/805) |
| [Regular character detection](../src/chapters/written_traces.tex) | Distribution trace without positivity, radial equations, singular support and the single root transition | Apply the projected tensor tests at singular parameters [#805](https://github.com/jiajunma/unipotentrepn/issues/805) |
| [Singular numerators](../src/chapters/written_numerators.tex) | Reduced central fibre, common tensor projectors and the full symmetric power test (NT2) | Compute the permitted coefficients on each real Cartan |
| [Signed permutations](../src/chapters/written_signeddegree.tex) | The elementary degree bounds (SD1) and (SD2), with a one-dimensional equality test on the full signed grid | Apply to the genuine sectors of each Cartan |
| [The genuine real signature packet](../src/chapters/written_realpacket.tex) | All real signature counts (RS1)–(RS2), the twist and restriction rule, and positivity of every class | Review and formalization under [#805](https://github.com/jiajunma/unipotentrepn/issues/805) |
| [Repeated sizes in the complex case](../src/chapters/written_pairremoval.tex) | The one-sided trace degree, a forced linear string and the compact induction map (PR1)–(PR6) for any equal pair | Chapters 21–23 for distinct sizes [#804](https://github.com/jiajunma/unipotentrepn/issues/804) |
| [The complex oscillator on a rectangle](../src/chapters/written_rectangles.tex) | Both annihilator ideals, the full top line, and the algebraic counts (CR7) and (CR8) | Realize the distinct lists by positive nonzero quotients of (CR4) |
| [The positive integral](../src/chapters/written_complexintegral.tex) | Realization of the Weyl bimodule, absolute convergence in both orders and positivity on distinct complex lists | Nonvanishing in chapter 23 |
| [Detecting each complex lift](../src/chapters/written_complexdouble.tex) | Gram integration in the two rectangle sizes, the two orthogonal components, the estimate for the open orbit and the length test for each first integral | Review of chapters 10–23, the local steps of the ten-row theorem and their formalization [#708](https://github.com/jiajunma/unipotentrepn/issues/708) |
| [Compact conjugation](../src/chapters/written_compactform.tex) | A direct construction of the compact form from the radical condition, including compatibility with a prescribed real form | Chapter 25 compares the actual compact subgroups |
| [The full compact group](../src/chapters/written_polar.tex) | Polar coordinates, comparison with the prescribed compact group, exponential growth, radial directions and simultaneous type projections | Use the compact bounds for the finite detector and the scalar trace test |
| [Finite length and block finiteness](../src/chapters/written_detector.tex) | The adjoint mixed polynomial, two traces, the common compact detector (FT3), admissibility of (FT4) and labelled series | Review and formalization of general length and block finiteness [#41](https://github.com/jiajunma/unipotentrepn/issues/41) |
| [Radial matrix coefficients](../src/chapters/written_radial.tex) | Formal series, jet equations, convergence, continuation through intersecting walls and a common exponential bound (RE1)–(RE5) | Use on finite isotypes in chapter 16 |
| [Unitary completion](../src/chapters/written_hilbert.tex) | The compact Hilbert bridge, a common analytic radius, real differentiation in (UH3), compact contraction on all loops, the prescribed components and a partial isometry on normalized flag models | Review and formalize (UH1)–(UH5) on the concrete pair and Hilbert objects [#707](https://github.com/jiajunma/unipotentrepn/issues/707) |
| [Howe duality for Theorem 2.1](../src/chapters/written_polyhowe.tex) | Polynomial invariants, both finite rank tests, the simple positive quotient and recovery of the input with its twists | Apply after nonvanishing and positivity in 10.9 [#322](https://github.com/jiajunma/unipotentrepn/issues/322) |
| [The form on the action in (2.2)](../src/chapters/written_givenform.tex) | A polynomial estimate for one compact projection of a unitary representation and a continuous positive form on the given action | Use after the pair proof for the ten series [#707](https://github.com/jiajunma/unipotentrepn/issues/707) |
| [Positivity along the construction](../src/chapters/written_paintednorm.tex) | The mixed minimum term in 6.8, the corrected order, the operator estimate (PI7) and each of the six splittings in (PI9) | The nonzero assertion requires the separate double lift in [#322](https://github.com/jiajunma/unipotentrepn/issues/322) |
| [Nonvanishing for a prescribed painting](../src/chapters/written_paintedcycle.tex) | Compare the two total ranks of the actual integral modules through the signed induction table, detect each first defect and use the surviving marked term. | The comparison with the actual integral modules and the general tower applications remain Lean tasks. |
| [Exhaustion of the good pairs](../src/chapters/written_goodcount.tex) | Start with an arbitrary simple at the specified ideal. Recover a shorter pair on each position chart and compare the two available bits with the corrected tails. The starred case uses one line. | The actual symbol, chart and application comparisons still need Lean proofs. |
| [Positive representatives in the two linear rows](../src/chapters/written_linearform.tex) | Generate a simple pair by the unique exterior or constant type. Count words on opposite flag charts to prove membership, then compare the signed multiplicities and quaternionic bound. | The general flag chart and finite-list arguments still need Lean comparison. |
| [Positive lifts in every unitary signature](../src/chapters/written_unitarylift.tex) | Signed letters, the central action on the actual algebraic quotient, both principal symbols, finite generation by averaging, local polynomial rank, absolute integrals on test tensors, the square Gram calculation and detection of a single signature | The upper bound on arbitrary simple pairs and the mixed flag step |
| [Counting the unitary pairs](../src/chapters/written_unitarycount.tex) | The parity split at (UC2), the finite count at (UC10), open ranks in both orientations, the two rectangular comparisons and exhaustion by positive scalar inductions | The local ideal, support and normalized induction proofs linked from UG1–UG4 |
| [The bound for the six mixed rows](../src/chapters/written_mixedbound.tex) | Pass from an arbitrary pair to the flag, detect the top on the two relative fibres, and count tables and bits for each good pair | Realizing the bound by a span of positive induced classes |
| [Positive columns span the mixed packets](../src/chapters/written_mixedspan.tex) | Use the full compact change of variables on continuous sections, compare (MS2) with (MF2), prove finite length from the upper bound, and separate the classes by signed recovery or restricted traces. | Port the chart comparison, trace restriction and independence on the actual pairs. |
| [The Rallis lower bound on pairs](../src/chapters/written_rallisbound.tex) | Use the scalar comparison, a convergent graph integral and compact projection. Only the image on the doubled top is needed. | Port (RB8)–(RB16) for the actual compact-finite spaces and compare the two bounds in (DC3). |
| [The two cuts at every good step](../src/chapters/written_tailtests.tex) | Choose the signatures and twists in (PT1)–(PT2). Check nonvanishing, read exactly the bits in (PT3)–(PT5), and compare the upper count with (PT6). | Port the recognition test at the application of (JH1) to the nonzero quotients. |
| [Power ranks and the ideal](../src/chapters/written_rankclosure.tex) | The closure, strict drop, bad cut and ideal tests (NR1)–(NR9), including the normalized list trace on the stable core in (NR8t) and a power bound from ordinary primes in (NR8a) | Formal proof of the remaining ideal comparisons [#386](https://github.com/jiajunma/unipotentrepn/issues/386) |
| [The scalar image on a doubled space](../src/chapters/written_scalarimage.tex) | Prove (RI2) from actual Haar cutoffs, compact trial functions and the lower adjoint. This supplies the exact input to (RB4) and (RB16). | Port the compact image and the maps under [#3](https://github.com/jiajunma/unipotentrepn/issues/3) |
| [A simple quotient of the given compact-finite module](../src/chapters/written_finitepair.tex) | (JP1)–(JP7) apply the proved reductions, compare the actions, prove finite compact multiplicities and pass the ideal to one simple quotient. | The two comparisons are tracked in #806 and #807. Integration and the return to the given action are #808–#810. |
| [Spherical bounds in the integral proof](../src/chapters/written_spherical.tex) | (XI1)–(XI9) derive both radial estimates in six real types, including singular walls, the full compact group and the actual cover. | Use the proved native estimates and product formula at (PI2), (PI8), (RB12) and (RI3). The source-coefficient and occurrence steps are separate. |

**Shortest route for A-2.1.** In [chapter 8](../src/chapters/written_unitarity.tex) use the table and the parameter of the given nilpotent to obtain the [packet ideal and sector](../src/chapters/jams_paper_criterion.tex). The highest line and the invariant average give the same test as (2.1)–(2.2). Pull back its positive form by a pair injection and use chapter 28 to realize the unitary action of the specified group. For the mixed cases it suffices to span the space of simple classes by classes of positive representations. Thus one can omit the common-constituent chapter when proving unitarity. The stronger packet bijection in A-2.3 uses it. For the fixed flag, chapter 6 proves (S2)–(S6) by compact kernels and radial differentiation under the integral. It changes the frame only after pairing with an invariant distribution on a separated open set. This avoids the change of parabolic of chapter 5, whose general argument after (I4) needs a separate justification in [#781](https://github.com/jiajunma/unipotentrepn/issues/781). The links in chapters 8–44 open individual steps in the public reader. For A-2.2 use chapters 10–23 for the extra cases.

**Exchanged factors in A-2.2.** In chapter 12 prove the two directions of (T2) separately, then work over a rational function field in the squared exponential variables. The top polynomial monomials with parity tags in (T3) recover the two row lists by (T4). A genuine spin action would interchange the lists of counts, which is impossible. This gives a proof of the conclusion of [the spin paper, Theorem 7](https://arxiv.org/pdf/2303.03571#page=6) without invoking its assertion. Equality of the ordinary orbit dimensions would lose this information.

**Quaternionic spin in A-2.2.** Chapter 13 uses the same linear module in two orders of a flag cut. For formalization start with the trace parity in (QS1) and the implications of the square-zero matrix in (QS2) for the two position tables. Prove (QS2) by descending the two open frame spaces from one Weyl module. The lower bound compares the two equivariant symbol classes after a compact character twist. The proof never identifies the two real group actions by that twist.

**Complex matrix groups in A-2.2.** Chapter 14 proves a line bound for the whole parameter range after chapter 12. The extra restriction at integral C and D parameters is a simultaneous substitution in the trace identity. The positive flag test covers the entirely bad B and D lists, mixed lists with the indicated principal middle and height inequalities, and two repeated odd height families. A remaining line in the bound need not occur. Chapters 20–23 bypass the need to classify the remaining lines by constructing positive actions on every actual simple.

**Real signature spin in A-2.2.** Chapter 15 uses a rotation in a primitive two-plane to exclude repetitions of one bottom sign at an odd length. With a single bad pair and empty good part, the odd chart is a square matrix space. In B the middle line supplies the extra row. Invertibility of the dual matrix forces the dense position onto a graded orbit. Compact conjugation by a simultaneous orientation reversal supplies the second class. The argument for arbitrary flags in chapter 19 uses a different upper bound.

**An analytic test for the upper bound.** Chapter 16 constructs the distribution on the pair module using the scalar functions in chapter 27. The estimate in (TR2) removes the need for an invariant norm. For the singular locus use the flat Casimir equation (TR4), the transverse Euler weights and the two nilpotent operators. The wall test checks a possible delta at the vertex separately. Subquotients and tensor products use finite isotypes and their traces.

**Testing a singular character.** For a given simple killed by the greatest ideal, use (NT3) on the module and on a highest weight witness. The weight rows isolate each exponential coefficient, even on a singular wall. Test every symmetric power of degree below the required order after a uniform lift on the wall cosets. Testing one vector in each degree would be insufficient.

**Finite groups in the spin bound.** Chapter 18 proves the required word and polynomial multiplicities by row and column averaging, then accounts for zero frequencies and both signs on a single grid. This test does not assume a classification of special Weyl representations.

**General real signature count.** For the [spin paper, Theorems 1–3](https://arxiv.org/pdf/2303.03571#page=3), restrict the characters on the whole preimage of the determinant-one group before taking the real fixed points. Chapter 19 combines the two degree tests. At equality the nonzero real phases must agree, and the two possible orientations with only quadruples occupy disjoint parities on a single grid. Positive flag inductions attain the bound by a central value test. This addresses the spin input for A-2.2. It leaves the separate question of identifying the precise decomposition of each entire induced representation outside this application.

**Removing an equal pair.** Chapter 20 uses a right action of the shortened quotient. The one-sided degree bound (PR4) makes every alternative choice of linear string impossible, even when the deleted size is smaller than other sizes of the same parity. The two opposite radicals in (PR6) give the compact induction map for the original simple. This reduces the remaining complex matrix argument to good lists with distinct positive sizes.

**The full complex rectangle.** Chapter 21 keeps the full orthogonal determinant throughout the algebraic argument. In the symplectic step with distinct sizes, each algebraic input produces one class. Adding the same size again on the orthogonal side also produces its determinant twist. All these classes must occur in the inductions of chapter 20 once the shorter classes have unitary realizations.

**From the polynomial action to the integral.** In chapter 22 the Gaussian is fixed by the entire compact symplectic group. This checks the component convention in (CR4). Prove (CI4) and (CI6) first, since the estimate for the absolute value is needed at the second integration. Only the first step on a distinct list uses the split (CI8).

**The last nonvanishing test for A-2.2.** Read [chapter 23](../src/chapters/written_complexdouble.tex) with the two open Gram sets in (CD5). Each component has the full Fourier image in closure. On the two components together the two orthogonal graphs give one untwisted term and one determinant term. The Gaussian computes the bound in (CD8). If either image vanished, the total length could not reach (CR8). Thus every required first step is nonzero. This gives the proposed local proof for the complex groups, including positivity for any given action by transfer. It does not establish the separate coherent continuation or wavefront comparisons in the two papers.

**Counting §4.** Use the pair category directly. Chapters 24–26 give finite length and finiteness for a fixed infinitesimal character. Form the Grothendieck space on those simple classes. The finite tensor action and the evaluation map require separate proofs.

**Length and fixed blocks.** In chapters 24–26 the compact subgroup is the prescribed full subgroup. The common finite list of (FT3) is uniform across the character block, while its detecting subspace depends on the given module. The separate argument (FT4) bounds the number of simples.

**Unitary representations.** Form the Hilbert completion only after the invariant positive form is available. Chapter 28 proves a differential word bound on the pair with a common convergence radius, descent to the specified group and uniqueness. For the mixed classification use (UH5) on concrete unitary inductions in chapter 7. This argument requires no equivalence of representation categories.

**Howe in SHEAF.** The [correspondence](../../../sheaf/dag/nodes/HoweCorrespondence.json) uses the two finite matrix ranks at the first surviving degree, after compact contraction on the actual polynomial oscillator. The [simple head](../../../sheaf/dag/nodes/HoweSimpleHead.json) follows for a nonzero lift and every nonzero positive quotient. Neither statement decides occurrence. In the recursion occurrence uses a surviving marked path and the independent three-cycle equality.

**Theorem 2.1, the two Howe implications.** [Chapter 29](../src/chapters/written_polyhowe.tex) proves both on the polynomial oscillator. For 10.9 first use the integral comparison and the signed history to obtain a nonzero quotient. The overconvergence test gives a positive form. Orthogonal splitting and (JH1) now prove simplicity. For 5.2 use the other projection after the marked cycle recovers the signature and twists. These implications require neither an equivalence of categories nor the classification of all possible theta lifts.

**Alternative by summation on the original space.** In [chapter 30](../src/chapters/written_givenform.tex) start with a single simple quotient of the compact-finite module. Compare the actual matrix coefficients using (UF2). The fixed projection estimate (UF3) and the compact summation (UF8) extend the map to the Hilbert completion. Irreducibility eliminates its kernel. This proves the final implication for the action that occurs in (2.2).

**Theorem 2.1, the positivity step.** [Chapter 31](../src/chapters/written_paintednorm.tex) proves positivity on the actual integral quotient, with a matrix convolution proof at the square-integrability boundary. The estimate propagates because the margin in (PI10) is at least two in ordinary type and four in starred type. Neither a positive semidefinite integral nor its propagated estimate suffices for nonvanishing.

**Occurrence for A-2.1.** Read chapters 31, 39 and 32 before the application of chapter 29. The positive form on a radical quotient does not show the quotient is nonzero. The two weak sums, detection of effective differences and a surviving painted path prove that separate assertion. The correspondence is used for simplicity and recovery of the source only.

**Good packets in A-2.1.** The pair argument in chapter 33 uses [PG1–PG3](ac/good-pairs.md) and [PC1–PC6](ac/exhaustion.md). [OD1](ac/ordinary.md#od1-multiplicities-including-repeated-pairs) and [GR2](ac/rotation.md#gr2-the-preceding-oscillator-on-the-two-row-blocks) now start at the pair results. This avoids importing any assertion on equivalence of representation categories into the finite-list induction.

**Linear rows of A-2.1.** [LG1–LG4](ac/linear-pairs.md) and chapter 34 only need one cyclic submodule in each scalar flag. The sign separation works on that submodule, and (LF2) compares its word growth directly with the lower bound at the given character. The quaternionic upper bound uses only the alternating self-adjoint case of LR1.

**Positive unitary lifts in A-2.1.** Chapter 35 uses [AH1–AH6](ac/hom.md), [AP1–AP5](ac/unitary-integral.md), [AD1–AD6](ac/unitary-double.md) and [UG1](ac/unitary-pairs.md) on test vectors. The open integral is bounded with absolute values inside the flag integral. This permits cutoff in (UT11). The two norms in (UT7) agree after the signature constants from (UT9), and the signed test (UT12) forces each prescribed first lift to survive. The argument concerns the compact-finite pair of this explicit unitary model.

**Counting the two unitary rows of A-2.1.** [UG1–UG4](ac/unitary-pairs.md) and chapters 35–36 give a pair proof for the two sectors. At (UC8) the injection open is open in a product of two fixed-rank loci. Comparing the differential modules there reduces the adjacent inequality to two individual rectangular bounds. The resulting diagram injection gives (UC10). The lower bound uses only trivial linear characters on the individual Levi blocks.

**The mixed upper bound in A-2.1.** [MB1–MB4](ac/mixed-bound.md) and chapter 37 apply the moving-plane proof through (P6) to the full groups. A nonzero section over the fibre is detected before using either rank estimate. Reflection bits are compared at a fixed table and its cost is charged at the first position of each connected string. This treats runs starting even and the absence of a final cut.

**Positive columns in Theorem 2.1.** After the arbitrary-pair bound in (MF1), [chapter 38](../src/chapters/written_mixedspan.tex) proves the lower bound for precisely the same groups. [MS1–MS4](ac/mixed-pairs.md) link compact induction, recovery of the starred good orbits and the trace computation of chapter 6. Only (S2)–(S6) and residual trace separation are needed there. Taking a composition factor of a positive column suffices for (U1).

**Smooth embedding.** [B1–B5](lifts/embedding.md) prove `JAMSLemma78` using finite detection in the given smooth action. The local elliptic estimate in B2 needs only monic central relations. In B3 each frequency test keeps the same translate through all differentiations. The norm comparison `SmoothEmbedding` gives the closed image needed also for the upper term in A-7.12(d).

**The open star quotient.** [O1–O6](lifts/open.md) prove A-6.7, A-7.1, A-7.3 and A-7.5–7 for the given smooth paired actions. The estimate on the open graph alone can lose part of the parameter interval. `JAMSLemma77` uses a uniform scalar bound before opening the two integrations. The inverse map of `JAMSTheorem75` has the compact expression (RB8), with all residual sizes including zero.

**Full scalar sequence.** [S1–S6](lifts/scalar.md) and [SQ1–SQ6](ac/scalar-image.md) prove A-7.9 and A-7.10 on the same Schwartz space. The nodes `ScalarUnitarySymbol` and `ScalarProductSymbol` bound the entire polynomial quotient. The two possible rank components have a common specialization when their preferred weights coincide. The estimates in `JAMSLemma79` give the continuous inverses and strictness from a single fixed compact projection. The application to the lower rank bound may go directly through `ACSQ6`.

**The good packet.** [F0–F4](lifts/classification.md) give both compact cosets, the actual isomorphism test and the packet and cycle bijections of [2.4](../../../sheaf/dag/nodes/JAMSTheorem24.json) and [2.6](../../../sheaf/dag/nodes/JAMSTheorem26.json). The [3.6 bound](../../../sheaf/dag/nodes/JAMSProposition36.json) uses the independent coherent count at the fixed form. In the other direction the proof first extracts the twists by 4.12–13, then recovers the simple source by the reverse Howe implication.

**The constructed pair at each row.** [R1–R4](lifts/tower.md) prove [10.9](../../../sheaf/dag/nodes/JAMSTheorem109.json), [5.1](../../../sheaf/dag/nodes/JAMSTheorem51.json) and [2.5](../../../sheaf/dag/nodes/JAMSTheorem25.json). The proof uses the actual nonzero class from 4.10 before the unique-head implication. It verifies the two numerical thresholds and the order of the next conjugate pairing. Full cycle equality and the central action on the source of each projection give zero kernels, including the closed kernel in the original quotient topology.

**Which terms survive.** [P1–P5](lifts/painted.md) compare (PT1)–(PT2) with each actual painting and prove the two-step formula. [Nonvanishing](../../../sheaf/dag/nodes/JAMSProposition410.json) and the two recovery tests use the separate witnesses of (PT3). Only [11.10](../../../sheaf/dag/nodes/JAMSLemma1110.json) uses the row condition A07. For [4.11](../../../sheaf/dag/nodes/JAMSProposition411.json) an inverse on all typed markings produces each admissible line at its own signature.

**Inverting the painted maps.** [G1–G9](counting/descent.md) reconstruct the cells, including both labels at a B boundary and the entire D interval of A01. The [two selected steps](../../../sheaf/dag/nodes/CountingSelectedDescent.json) transport the full tail at the unselected cut. The same inverse proves the signature exponents in 10.11. For the starred shapes the proof gives the signed diagrams, the geometric rule and the [real quaternionic orbits](../../../sheaf/dag/nodes/CountingProposition1015.json).

**Reading a lift.** [M1–M5](ac/marks.md) are split at the stabilizer trace, the test on the full kernel and the evaluations on generators. [The marked formula](../../../sheaf/dag/nodes/JAMSProposition94.json) uses the actual source character, retains the genuine root until it cancels and places the determinant operation on the symplectic side of each shift. It applies to every regular excess. [Iteration](../../../sheaf/dag/nodes/ACM5.json) keeps the two twists separate.

**Detection at a fixed central character.** [K1–K5](lifts/detection.md) match (M) with the good columns in 4.5 and prove A-4.6–7 and A-10.8. Equality of the two PBW zero sets bounds one filtered dimension by a fixed multiple of the other. Injection by a positive-order word into a nonzero stable kernel would force exponential growth. [O6](ac/oscillator.md#o6-scalar-action-on-all-three-lifts) proves A-10.7 on the source of each projection. The written node `ACN5` uses this to make both cycle-preserving projections isomorphisms before any simplicity argument.

**Arbitrary good descent.** [D1–D6](lifts/doubling.md) prove A-7.11–12 and A-10.2, A-10.6 with the given duals and growth hypothesis. `JAMSTheorem712` compares both radicals by transposing the upper inclusion. In the last row the entire sum of smaller full smooth lifts maps onto the cokernel. `ACRP4` kills its symbol at every signed top by a minor of order $N-1$. The two effective chains in `ACE5` then use `JAMSProposition95` and `JAMSProposition105` on the same blocks. `JAMSTheorem102` includes both central parts, multiplicities and the cases $N\le1$ by [T7](ac/doubling.md#t7-sizes-below-the-doubling-range). These are written proofs. The weaker bounds in the verified library retain their stated hypotheses.

**The scalar Rallis calculation in A-2.1.** [RP1–RP5](ac/rallis-pairs.md) use the compact image theorem [SQ1–SQ6](ac/scalar-image.md) for 7.9–7.10. The Haar radical is tested by integration on generic frames and the lower polynomial surjection comes from (RI11) of [chapter 42](../src/chapters/written_scalarimage.tex). The map in [chapter 39](../src/chapters/written_rallisbound.tex) goes from the second integral modules to the induced sum. Its cokernel misses the doubled top by (RB16). In [chapter 32](../src/chapters/written_paintedcycle.tex), (DC3) first gives a lower bound. It becomes equality only after comparison with (DC1) and (DC5). This route uses the two actual radical pairings and avoids the full smooth comparison after the product.

**The two cuts in A-2.1.** [PT1–PT6](ac/tail-tests.md) give a finite version of the good induction with ordered signatures and twists. At a repeated tie apply (PT5) to the symplectic output and (JH1) to the two occurrences. The general orthogonal tail inference excluded in the [published-edition corrections](../../../papers/BMSZ_JAMS_correction.tex) is never used.

**Ranks and the ideal.** [NC1–NC5](ac/rank-closure.md) give the constructive closure proof and the two directions of the symbol test used by chapter 8. The central lower estimate uses only the prescribed column list. The proof of the support and local ideal is separate.

**Spherical averaging.** In chapter 44 the exterior line of the positive-root spaces gives one negative moment on the compact group. Triangular multiplication factors the integral along the walls of a segment joining opposite chambers. The resulting bound is uniform up to the walls. At (PI8) and (RB12) insert a single compact average with probability measure. At (RI3) the density alone suffices.

## Find a proof

The 285 entries include 203 results and 82 other items. Use the [edition guide](../../../papers/README.md), [corrections](README.md#correction-index) and [status key](README.md#reading-the-evidence). Letters describe formal coverage. They do not grade the prose.

| Paper | Sections |
|---|---|
| JAMS | [2](routes/A-2.md) · [3](routes/A-3.md) · [4](routes/A-4.md) · [5](routes/A-5.md) · [6](routes/A-6.md) · [7](routes/A-7.md) · [8](routes/A-8.md) · [9](routes/A-9.md) · [10](routes/A-10.md) · [11](routes/A-11.md) · [12](routes/A-12.md) · [Appendix](routes/A-A.md) |
| Counting v4 | [2](routes/C-2.md) · [3](routes/C-3.md) · [4](routes/C-4.md) · [5](routes/C-5.md) · [6](routes/C-6.md) · [7](routes/C-7.md) · [8](routes/C-8.md) · [9](routes/C-9.md) · [10](routes/C-10.md) |

| Paper | Results | With a blueprint label | With a tagged step in the AC or graded index | Formal scope P or E |
|---|---:|---:|---:|---:|
| JAMS | 111 | 110 | 61 | 89 |
| Counting | 92 | 92 | 11 | 20 |

These columns overlap. The 72 results with tagged steps may use only a subsidiary calculation. For the others consult the chapter text and the companion sources below. The four items without labels are [A-2.2](https://github.com/jiajunma/unipotentrepn/issues/708), [C-2.3](https://github.com/jiajunma/unipotentrepn/issues/785), [C-2.22](https://github.com/jiajunma/unipotentrepn/issues/787) and C-3.7, a bibliographical remark on Soergel. The [task list](proof-tasks.md) covers 94 unfinished formal results and six comparisons. An open task may already have a written solution.

## Construction, exhaustion and unitarity

For A-9.5 begin with [the normalized section action](parabolic/sections.md).
[The joint specialization](../../../sheaf/dag/nodes/NormalizedInductionSpecialization.json)
works for any isotropic flag, with the trace-dual inclusion on every
linear block. [The given extension](../../../sheaf/dag/nodes/JAMSInducedPairSymbol.json)
uses the smaller filtration on the zero linear section. Its comparison
with the smooth model is local to these representations.

[The one-plane proof](parabolic/one-plane.md) uses the full parabolic
ideal for the bound and [divided minors](ac/minors.md) for the
coefficients. In SHEAF the [weak statement](../../../sheaf/dag/nodes/JAMSProposition95.json)
uses U3, which needs only the dimension over a path field. The
[stabilizer formula](../../../sheaf/dag/nodes/ParabolicPlaneCycle.json)
uses U5 to retain the action on each summand. Both allow arbitrary
insertion depth before specializing to the six corrected rows.

[The four type A pairs](parabolic/linear.md) use the
[full joint flag](../../../sheaf/dag/nodes/ACAI4.json) and its
[unitary sign test](../../../sheaf/dag/nodes/ACAI5.json).
The [integral column lifts](../../../sheaf/dag/nodes/ACLA4.json)
recover linear stabilizer classes on both orthogonal components.
The [support comparison](../../../sheaf/dag/nodes/PairSymbolSaturation.json)
uses the inner and compact images, including for a selected orientation.

For [arbitrary joint Levi symbols](parabolic/joint.md), real or
quaternionic, follow the [strong formula](../../../sheaf/dag/nodes/ACLA6.json)
and [ancestral ranks](../../../sheaf/dag/nodes/JointParabolicRanks.json).
For the [selected special group](../../../sheaf/dag/nodes/ACLA7.json)
read the middle coefficient at the transported oriented point, separately
on each retained branch.

[I1–I7](lifts/integrals.md) connect the real radial calculation to
[ordinary convergence](../../../sheaf/dag/nodes/JAMSProposition612.json)
and [the two orders of integration](../../../sheaf/dag/nodes/JAMSProposition74.json).
The independent [positivity step](../../../sheaf/dag/nodes/JAMSTheorem615.json)
uses the stricter threshold. [Simultaneous regular approximation](../../../sheaf/dag/nodes/WeakRegularApproximation.json)
uses a single multiplicity space for the whole matrix. In
[6.16](../../../sheaf/dag/nodes/JAMSLemma616.json)
only the second list of vectors has to be compact finite.

On the two actual projections [W1–W6](lifts/quotients.md) give
[8.2](../../../sheaf/dag/nodes/JAMSLemma82.json), the
[polynomial symbol map](../../../sheaf/dag/nodes/JAMSLemma84.json)
and the [two compact-finite surjections](../../../sheaf/dag/nodes/ACV6.json).
For [regular descent](ac/regular.md) use simultaneous lifting over
the truncated local rings before
[invariant evaluation](../../../sheaf/dag/nodes/JAMSLemma814.json).
The [four losses](../../../sheaf/dag/nodes/ACV7.json) are effective in
the full representation groups. This is the upper estimate in (10.2).

The [half-neutral trace](parabolic/trace.md) proves the
[dimension lower bound](../../../sheaf/dag/nodes/HalfNeutralDimension.json)
for any proper ideal over the invariant character. The stable
intersection and a selected central extension have the same
dimension. A separate upper bound is required to identify the orbit.

For good dual lists [one rectangular reduction](parabolic/reduction.md)
proves [the stable PBW identity](../../../sheaf/dag/nodes/GoodStablePBW.json)
and the actual ideal equality at every top. The argument starts with
a [finite moment formula](../../../sheaf/dag/nodes/FiniteWickMoment.json)
and proves survival of the unit before using a central character.

[Mixed columns](parabolic/mixed.md) derive the common power-rank
test for the two collapses and the [relevant plane](../../../sheaf/dag/nodes/MixedRealFlag.json).
For Counting 9.3 the [four-row table](../../../sheaf/dag/nodes/ACF6.json)
keeps every signed term. The [fine constituent](../../../sheaf/dag/nodes/BadParityFineType.json)
inherits the orbit bound. The test at these diagram bounds is
separate from identifying the dual by its maximal ideal or proving
exhaustion.

[The ideal comparison](parabolic/ideals.md) identifies the preceding
diagrams with the exact central labels of Counting §2.3.
[2.17](../../../sheaf/dag/nodes/CountingLemma217.json),
[2.19](../../../sheaf/dag/nodes/CountingProposition219.json)
and the [cycle at those labels](../../../sheaf/dag/nodes/CountingBadInductionCycle.json)
use the two Pfaffian values before imposing real relevance.

[The doubling argument](parabolic/doubling.md) applies the same
[9.5 proof](../../../sheaf/dag/nodes/JAMSProposition95.json) to
[10.5(a)–(d)](../../../sheaf/dag/nodes/JAMSProposition105.json).
It computes the second kernel on arbitrary fibres before counting the
members. [Lemma 10.4](../../../sheaf/dag/nodes/JAMSLemma104.json) then
uses the equality of ranks for a fixed intermediate signature.

1. **Keep the pair fixed.** Start with [chapter 8](../src/chapters/written_unitarity.tex). Check the full compact group, its components, the covering kernel and the infinitesimal action before using the packet count. For type A follow [real linear flags](ac/real-linear.md), [quaternionic rigidity](ac/linear-rigidity.md) and [unitary reduction](ac/unitary-reduction.md). Check the normalized positive form on the actual action in [#320](https://github.com/jiajunma/unipotentrepn/issues/320) and [#321](https://github.com/jiajunma/unipotentrepn/issues/321). For the six other rows the positive-rank application is [#322](https://github.com/jiajunma/unipotentrepn/issues/322). For [A-2.2](https://github.com/jiajunma/unipotentrepn/issues/708) start with (D2) and (D3) of chapter 11. Use (R1) of chapter 10 after proving positivity on the real product. The diagonal comparison (R2) uses a common finite generating space and two good filtrations. This avoids a general classification of simple bimodules. The flag comparison (R3) excludes extra scalar characters before passing to the matrix groups.
2. **Separate uniqueness from existence.** [Real Howe duality](HOWE.md) gives uniqueness and multiplicity one for occurring pairs. A zero joint space satisfies the uniqueness bound too. Obtain a nonzero class at the actual signature before applying the quotient argument. Use the [corrected estimates](../../../papers/BMSZ_estimate_proofs.tex) for the two integrations with the first loss retained. Ordinary convergence alone does not justify the overconvergent positivity step. Follow [HC1–HC3](ac/identification.md) at A-10.9 and [the tensor conventions](../../../papers/BMSZ_unitary_12_5.md) at A-12.5.
3. **Identify the ideal and compare cycles.** For A-4.6 use [the single reduction](ac/single-reduction.md) and [mixed PBW calculation](ac/mixed-pbw.md) before [top detection](ac/detection.md). A dimension bound alone does not identify the ideal. In [AC01–AC21](AC.md), the two surjections give upper bounds. To force equality, match the same weak total with [the four inductions](ac/doubling.md) and [the two sums](ac/equality.md). If effective defects add to zero in the orbit basis, each coefficient of each defect vanishes. This inference requires effectivity and matching orbit labels. Preserve both determinant terms, the smaller quaternionic summand and the low-dimensional cases. The [direct induction formula](ac/induction-proof.md) for A-9.5 does not by itself give the real wavefront assertion [A-A.3](https://github.com/jiajunma/unipotentrepn/issues/709).
4. **Exhaust the good packet.** [HC5](ac/identification.md#hc5-what-remains-of-a-counting-argument) asks for an upper bound on every finite list of distinct simples. [PC1–PC6](ac/exhaustion.md) give the written route to that bound. At fixed parameter and ordered signature let the constructed list have size n. Once occurrence and source recovery give n distinct classes, any omitted class would give a list of size n+1. This also works at n=0. Use the factor two for B and nonempty D only as specified in PC6. Check the [corrected descent](../../../papers/BMSZ_combinatorial_corrections.md) and [Section 11](../../docs/blueprints/BMSZ_section11.md) before counting distinct labels. This argument bypasses the general weighted equality for this application only.
5. **Pass to mixed parity.** [FS3](ac/one-bad-pair.md) treats one block. The flag method [FL5](ac/flag-lift.md), [FR3–FR4](ac/flag-refinement.md), [FW1–FW3](ac/largest-string.md) and [FK4](ac/plane-kernel.md) is an alternative approach to the upper bound. In the SHEAF proof [C-8.7](../../../sheaf/dag/nodes/CountingCorollary87.json) gives the independent count. [C-9.3](counting/bad.md) compares the actual entirely bad induction. For [#802](https://github.com/jiajunma/unipotentrepn/issues/802) follow [S1–S7](counting/mixed.md) through [separation](../src/chapters/written_separation.tex) and [the support test](../src/chapters/written_overlap.tex). The groups of columns can overlap in signed orbits. Equality of the residual supports inside each group, invertibility and detection give the bijection. [U5–U8](lifts/full.md#u5-a-nonzero-orthogonal-remainder) pass to the full groups and the two unitary sectors.

## Counting and reduction

[Highest weight matrices](joseph/weights.md) treats the integral
root subsystem, the two stabilizers and generalized blocks. In
[SHEAF, C-3.6](../../../sheaf/dag/nodes/CountingLemma36.json) the
root calculation gives the direct matrix and equality of annihilators
even at a singular parameter. Block inversion at a regular dominant
point gives (3.9). The comparison of unrelated Coxeter realizations
in Remark 3.7 is stronger and is unnecessary for this implication.

[The cone and the Verma quotient](joseph/cone.md) supplies the
invariant equations, their reducedness and the multiplicity comparison
for [the finite endomorphism step](../../../sheaf/dag/nodes/JosephFiniteEnd.json).
[The primitive ideal step](../../../sheaf/dag/nodes/JosephDuflo.json)
uses the quotient by the action of an arbitrary ideal over the exact
character. It gives a highest weight witness at singular and nonintegral
characters. The [pair application](../../../sheaf/dag/nodes/JosephPairPrimitive.json)
retains all compact components. Equality tests between different
witnesses use the subsequent projection and polynomial arguments.

[Projected tensor tests](joseph/tests.md) give
[real evaluation](../../../sheaf/dag/nodes/CountingTheorem41.json)
on the specified tensor lattice. [The wall columns](../../../sheaf/dag/nodes/JosephWallColumn.json)
and [the ideal order](../../../sheaf/dag/nodes/CountingLemma319.json)
use the sign of the transported root first. On the full weight
coset the one-wall test is available even when the original coset
misses that wall. The equality of polynomial lines is a separate
step after the ideal comparison.

[Casian’s map on all pair classes](casian/README.md) proves C-4.11 directly.
The [polynomial cochains](casian/torsion.md) preserve every annihilating
ideal. [One Borel per Cartan](casian/borels.md) suffices for the
[flag tests](casian/detection.md), whose global Euler class is $|W|$
times the input. The [SHEAF proof](../../../sheaf/dag/nodes/CountingLemma411.json)
includes singular blocks. For C-4.10, the subsequent left-span
comparison uses C-3.19 and matching in addition to this injection.

[Matching and both embeddings](casian/families.md) prove C-4.6–4.10
and C-4.12 for the full pair classes. The [SHEAF proof of C-4.10](../../../sheaf/dag/nodes/CountingProposition410.json)
uses the ideal inclusion on each surviving Cartan coordinate. The
action before (4.13) is the corrected twist by $w\beta$. The
same injection without a cutoff gives finiteness of every block.
This argument identifies the simple basis by evaluation, independently
of any proposed list of standard module parameters.

[Flag coordinates](casian/coordinates.md) and [the cross action](casian/cross.md)
prove [C-4.5](../../../sheaf/dag/nodes/CountingTheorem45.json)
for [#735](https://github.com/jiajunma/unipotentrepn/issues/735).
Sections at a regular antidominant weight give independent classes
on the actual Cartans. For a real simple root, [a finite window](../../../sheaf/dag/nodes/CasianFiniteWindow.json)
computes both traces of the real index. Keeping the two exponents
separate gives (23) even on components reversing the compact circle.
A single exponent at each flag now suffices, and the filtration by
split dimension gives the full coset action with stabilizer sign (4.6).
The proof also restricts to the prescribed central character.

[Individual harmonic lines](joseph/lines.md) prove
[C-3.8](../../../sheaf/dag/nodes/CountingLemma38.json) and the
[singular ideal criterion](../../../sheaf/dag/nodes/CountingProposition316.json).
The input from primitive quotients is the size of a projected
column space. Orthant generating functions give the first
coefficient without analytic continuation. L7 proves simultaneous
independence. L9 controls edges of equal degree even between
different cells. [The inverse conjugacy proof](joseph/duality.md)
removes the dual in [C-3.22(c)](../../../sheaf/dag/nodes/JosephCellBimodule.json)
for every crystallographic type.

[Connected orbits and orbital slices](joseph/orbits.md) prove
[the primitive support assertion](../../../sheaf/dag/nodes/JosephSingleOrbit.json)
and [the half-dimension formula](../../../sheaf/dag/nodes/JosephSliceDimension.json)
on the actual complex dual. The [cyclic numerator](../../../sheaf/dag/nodes/JosephCyclicTerms.json)
uses generic lengths at each top component and supplies a
[common nonzero vector](../../../sheaf/dag/nodes/JosephCommonVector.json)
at the given character, including a singular one. The polynomial
Springer comparison then concerns the orbital spaces alone.

[Flag pairs and fixed point values](joseph/flags.md) and
[the two simple operators](joseph/operators.md) give the
regular bimodule on top cycles. [The orbit filtration](joseph/springer.md)
then identifies the literal span of the coordinate moments with
the invariant part of the top of the fibre. This proves
[PolynomialSpringer](../../../sheaf/dag/nodes/PolynomialSpringer.json)
and gives [the support orbit in C-3.26](../../../sheaf/dag/nodes/CountingProposition326Intrinsic.json)
using the first-degree label of (3.19).

[Deforming the projective tests](joseph/deformation.md)
computes the [Verma column](../../../sheaf/dag/nodes/SoergelCompletedColumn.json)
on each reduced word, including a nonintegral block. The argument
uses the one-wall shifts individually and the full set of integral
mirrors, so it does not require a parameter on every wall at once.

[Ordered graph flags](joseph/hecke.md) give the Hom calculation.
[The graded summands](joseph/lefschetz.md) are constructed by
one map to shorter summands and the two coordinates of the last
letter. The resulting [multiplicity formula](../../../sheaf/dag/nodes/JosephGradedColumn.json)
determines both bases. The proof of [C-3.21](../../../sheaf/dag/nodes/CountingProposition321.json)
uses duality of the two bases and the coefficient of the longest
index, with the right action convention of C-3.20.

[The local sign argument](joseph/local.md) tests the new
orthogonal subspaces at a single regular point. It proves
[nonvanishing of the pairing](../../../sheaf/dag/nodes/SoergelFirstPairing.json)
of a lowest degree map on the identity graph with its adjoint.

[The relative calculation](joseph/relative.md) cancels the
unneeded terms of a reduced word complex explicitly. It yields
[the isomorphisms on opposite multiplicities](../../../sheaf/dag/nodes/SoergelRelativeHodge.json)
for multiplication by a power of a dominant polynomial between
two graded summands.

[The leading algebra and the generic degree](joseph/leading.md)
fix the sign convention. [Closing the two outside variables](joseph/special.md)
computes the first polynomial degree on an individual label.
This identifies the special member of [C-3.22](../../../sheaf/dag/nodes/CountingProposition322.json)
by an independent test, including the longest-element shift.
It gives [the Goldie rank label](../../../sheaf/dag/nodes/CountingDefinition325.json)
and [the associated variety at the given parameter](../../../sheaf/dag/nodes/CountingProposition326.json).

[Closed sets](joseph/cutoff.md) give [the highest weight bimodule](../../../sheaf/dag/nodes/CountingProposition332.json)
and [evaluation with support](../../../sheaf/dag/nodes/CountingBoundEvaluation.json).
[Right parabolic invariants](joseph/maximal.md) single out
the maximal ideal and give [the weighted C-3.33](../../../sheaf/dag/nodes/CountingProposition333.json),
[the corrected maximality test](../../../sheaf/dag/nodes/CountingLemma335.json)
and [the descent sets](../../../sheaf/dag/nodes/CountingLemma336.json).

[Recovering column partitions](joseph/signatures.md)
gives [classical separation by descent sets](../../../sheaf/dag/nodes/CountingClassicalDescent.json)
on all irreducibles. The two chains in type D record which
half occurs at an equal pair.

[Exact character and generic degree calculations](joseph/exceptional.md)
finish [C-3.37](../../../sheaf/dag/nodes/CountingProposition337.json)
and [C-3.38](../../../sheaf/dag/nodes/CountingProposition338.json)
for arbitrary factors. The [finite verifier](joseph/exceptional.py)
also treats all exceptional parabolics. A polynomial rank obstruction
excludes the four exceptional cases of C01 and C02 at
[half a neutral element](../../../sheaf/dag/nodes/ExceptionalNeutralParabolic.json).

[Classical truncation](joseph/classical.md) gives a uniform
degree comparison under sign and a strict quadratic inequality
for a nonextremal coloring. This proves [both simplifications](../../../sheaf/dag/nodes/CountingNeutralSimplification.json)
for arbitrary classical integral groups and for all groups at
half a neutral element, including the actual weighted support.

[N1–N8](casian/counts.md) give the actual support, [C-5.1](../../../sheaf/dag/nodes/CountingProposition51.json),
[the independent upper bound](../../../sheaf/dag/nodes/CountingWeightedBound.json),
[equality in C-5.3](../../../sheaf/dag/nodes/CountingTheorem53.json)
and the specializations [C-2.1](../../../sheaf/dag/nodes/CountingTheorem21.json),
[C-2.2](../../../sheaf/dag/nodes/CountingCorollary22.json) and
[C-5.5](../../../sheaf/dag/nodes/CountingProposition55.json).
[Equation (7.2)](../../../sheaf/dag/nodes/CountingEquation72.json)
uses the actual integral group and the required covering character.
This supplies the counting input to C-8.7 separately from its painting calculation.

[Parity blocks and markings](counting/blocks.md) complete
[the relevant-plane test](../../../sheaf/dag/nodes/CountingLemma63.json)
and the [inverse on parameters](../../../sheaf/dag/nodes/CountingProposition613.json)
in the marked Cartan chapter. Apply the sign formula at each factor
and at the ambient group. This proves [C-6.15](../../../sheaf/dag/nodes/CountingCorollary615.json)
directly for [#759](https://github.com/jiajunma/unipotentrepn/issues/759),
including the two translates when the quaternionic index is two.
The proof of this representation identity needs no identification
of individual standard vectors.

For [#758](https://github.com/jiajunma/unipotentrepn/issues/758) use [projective covers](klv/domination.md) to obtain a smooth projective source with crossing boundary. The [cohomology tests](klv/sheaves.md) give [affine vanishing](../../../sheaf/dag/nodes/KLVAffine.json) and [weak Lefschetz](../../../sheaf/dag/nodes/KLVWeakLefschetz.json). [Splitting the layers](../../../sheaf/dag/nodes/KLVLayerSplitting.json) requires the relative power isomorphisms.

[H1–H7](klv/weights.md) prove the [projective signs](../../../sheaf/dag/nodes/KLVProjectiveSigns.json), [compact weight bounds](../../../sheaf/dag/nodes/KLVCompactWeights.json) and [restriction identity](../../../sheaf/dag/nodes/KLVProjectiveImage.json) used on the fibres. They include the support and product maps and [refined intersection](../../../sheaf/dag/nodes/KLVDiagonal.json) over a singular base.

[P1–P8](klv/splitting.md) prove [projective splitting](../../../sheaf/dag/nodes/KLVDecomposition.json) for the covers. The universal hyperplane gives the [relative powers](../../../sheaf/dag/nodes/KLVRelativePower.json), the rescaled filtration gives the [two primitive signs](../../../sheaf/dag/nodes/KLVDoublePrimitive.json), and [(K4)](klv/weights.md#h7-a-restriction-identity) gives the [point summands](../../../sheaf/dag/nodes/KLVPointSplitting.json).

[M1–M5](klv/graded.md) prove that maps of projective images preserve the [decreasing filtration on compact tests](../../../sheaf/dag/nodes/KLVGradedTests.json). This gives the [normalized basis](../../../sheaf/dag/nodes/KLVNormalizedBasis.json) with a strict degree bound at the boundary, retaining components even when the ordinary splitting has no chosen equivariance.

[Frames and integral lines](klv/frames.md) derive the stabilizer action, descent and the [bar-compatible operator](../../../sheaf/dag/nodes/KLVIntegralOperator.json) for [#758](https://github.com/jiajunma/unipotentrepn/issues/758). The [dimension formula](../../../sheaf/dag/nodes/KLVOrbitDimension.json) uses the involution of the marked roots.

[Nonintegral changes](klv/nonintegral.md) compute [the determinant correspondence](../../../sheaf/dag/nodes/KLVNonintegralOperator.json) on the primed symbols for [#758](https://github.com/jiajunma/unipotentrepn/issues/758), including the two rotation periods and the action of an inverting component.

[Matching the operators](klv/matching.md) proves [the block comparison](../../../sheaf/dag/nodes/KLVBlockOperators.json) by starting the rotation calculation at every labelled endpoint. It includes the form replacement and the two orientation translates in [#758](https://github.com/jiajunma/unipotentrepn/issues/758).

[The bar comparison](klv/uniqueness.md) proves the [normalized product columns](../../../sheaf/dag/nodes/KLVProductColumns.json) for [#758](https://github.com/jiajunma/unipotentrepn/issues/758) by ambient orbit dimension and simultaneous restrictions to punctured lines.

[The operator model](klv/operators.md) proves [descent to the scalar ring](../../../sheaf/dag/nodes/KLVFrameDescent.json) and [exact duality](../../../sheaf/dag/nodes/KLVOperatorDuality.json) for the finite orbit spaces of [#758](https://github.com/jiajunma/unipotentrepn/issues/758).

[Direct images of operators](klv/image.md) give the [analytic comparison](../../../sheaf/dag/nodes/KLVProjectiveTest.json), [trace summand](../../../sheaf/dag/nodes/KLVTraceSummand.json) and [crossing calculation](../../../sheaf/dag/nodes/KLVCrossingTest.json) for [#758](https://github.com/jiajunma/unipotentrepn/issues/758).

[The two regular bases](klv/extensions.md) identify [the simple operators](../../../sheaf/dag/nodes/KLVSimpleComparison.json) with middle extensions and give [the regular pair comparison](../../../sheaf/dag/nodes/KLVRegularPairs.json) for [#758](https://github.com/jiajunma/unipotentrepn/issues/758).

[Coherent action](klv/families.md) proves the [based map on flag families](../../../sheaf/dag/nodes/KLVBasedFamilies.json) for [#758](https://github.com/jiajunma/unipotentrepn/issues/758) using the relative two-term complex and the two right derivatives of the determinant correspondence.

[Compact Cartan induction](klv/compact.md) proves the [moving point calculation](../../../sheaf/dag/nodes/KLVMovingPoint.json) and [full lowest compact type](../../../sheaf/dag/nodes/KLVLowestCompact.json) in the standard of [#758](https://github.com/jiajunma/unipotentrepn/issues/758).

[Real parabolic flags](klv/standards.md) give the [actual standard induction](../../../sheaf/dag/nodes/KLVStandardInduction.json), including its split character. The sign condition (3.3) only controls integral roots. Normalize at a strict real marking and keep that marking for (4.4). This proves the [based injection C-6.14](../../../sheaf/dag/nodes/CountingProposition614.json) and the [specialization C-6.16](../../../sheaf/dag/nodes/CountingProposition616.json) for [#758](https://github.com/jiajunma/unipotentrepn/issues/758) and [#760](https://github.com/jiajunma/unipotentrepn/issues/760).

[The left-cell labels](counting/labels.md) prove [C-8.3](../../../sheaf/dag/nodes/CountingProposition83.json)
and [C-8.4](../../../sheaf/dag/nodes/CountingLemma84.json) for
[#775](https://github.com/jiajunma/unipotentrepn/issues/775).
Every retained strip raises largest entries, so the only choices are
the primitive pairs. The diagonal exchange sign is computed separately
on the polynomial copy, the paired subgroup and the wall line.
The special member gives (8.11) by C-3.26, preserving the Pfaffian.
The two copies of the bad columns in (8.12) come from M3 and P9–P11.

1. [R1–R7](counting/cartans.md) give the terms in [C-7.1](../../../sheaf/dag/nodes/CountingProposition71.json), [7.2](../../../sheaf/dag/nodes/CountingProposition72.json), [7.3](../../../sheaf/dag/nodes/CountingProposition73.json), [8.1](../../../sheaf/dag/nodes/CountingProposition81.json) and [8.2](../../../sheaf/dag/nodes/CountingProposition82.json) from the cross action. Distinguish restriction of the entire signed induction in real even orthogonal type from induction inside the even group on compatible frames in quaternionic orthogonal type.
1. [U1–U10](counting/paintings.md) prove the [coherent multiplicity sum](../../../sheaf/dag/nodes/CountingProposition86.json), [mixed-parity count](../../../sheaf/dag/nodes/CountingCorollary87.json) and [good-parity count](../../../sheaf/dag/nodes/CountingTheorem227.json) in the six isometry rows. The bad coefficient retains the actual half on the even group. The proof uses fixed-signature column bijections independently of tail recursions.
1. [A1–A5](counting/type-a.md) derive (7.7), (7.10), (7.14) and the two linear and unitary counts. [J1–J5](counting/linear.md) apply normalized induction, a rank-one test and [the exterior operators](../../../sheaf/dag/nodes/ACFT4m.json) to the [linear classification](../../../sheaf/dag/nodes/CountingTheorem212.json) and [the bad Levi](../../../sheaf/dag/nodes/CountingLemma92.json). [Equation (7.11)](../../../sheaf/dag/nodes/CountingEquation711.json) includes the real-orbit cardinality independently of a wavefront comparison.
1. [B1–B3](counting/bad.md) prove [C-9.3](../../../sheaf/dag/nodes/CountingProposition93.json) by applying the rank bound to every factor, separating the [fine constituents](../../../sheaf/dag/nodes/CountingFineConstituent.json) and using their exhaustion to recover length one. The argument keeps all top orbits.
1. For [C-9.4](../../../sheaf/dag/nodes/CountingLemma94.json) the [Levi identification](../src/chapters/written_induction.tex#L402) uses the selected plane. In even orthogonal type a change of component reverses one sign in both pullbacks. The [standard comparison](../../../sheaf/dag/nodes/CountingStandardStages.json) and [specialization at the linear strings](../../../sheaf/dag/nodes/CountingPacketSquare.json) use the same transport.

1. [G1–G4](counting/gluing.md) prove the product of [cell quotients](../../../sheaf/dag/nodes/CountingGluedCell.json) and [special labels](../../../sheaf/dag/nodes/CountingGluedSpecial.json). [C-9.1](../../../sheaf/dag/nodes/CountingProposition91.json) gives both directions of the packet test. With C-9.3 and (9.5), [the composite on pairs](../../../sheaf/dag/nodes/CountingBasedReduction.json) proves C-9.5 and C-2.20 by equality to a single simple class. This route uses no real trace or overlap argument in mixed parity.

1. [S0–S4](counting/mixed.md) specialize the count to [C-2.28](../../../sheaf/dag/nodes/CountingExample228.json), then compare the [two sizes](../../../sheaf/dag/nodes/CountingMixedSize.json) and the [top coefficients](../../../sheaf/dag/nodes/CountingColumnSupport.json) in C-9.5. In the [two starred rows](../../../sheaf/dag/nodes/CountingStarInduction.json), signed recovery gives disjointness between columns and proves the bijection without a trace test.
1. The [separated-axis argument](../src/chapters/written_separation.tex) gives [the induction trace](../../../sheaf/dag/nodes/PositiveInductionTrace.json), [the distributional axis equation](../../../sheaf/dag/nodes/CountingAxisEquation.json) and [the internal determinant](../../../sheaf/dag/nodes/CountingAxisDensity.json). An extra free frame justifies [restriction of singular coefficients](../../../sheaf/dag/nodes/CountingAxisCoefficient.json). When the retained axis uses the whole good plane, use the two [ordered frames](../../../sheaf/dag/nodes/CountingFrameRestriction.json) separately. The determinant of a smaller flag transporter dictates the order. Inverting the split parameter preserves its density and the even differential equation. [Signed recovery](../../../sheaf/dag/nodes/CountingSignedString.json) and [finite projection interpolation](../../../sheaf/dag/nodes/PositiveTraceSeparation.json) give [linear independence](../../../sheaf/dag/nodes/CountingIndependentColumns.json). In type D a zero residual uses C-9.3 instead.
1. [S5–S7](counting/mixed.md#s5-length-one-and-the-actual-inducing-pair) give [C-9.5](../../../sheaf/dag/nodes/CountingProposition95.json) and [C-2.20](../../../sheaf/dag/nodes/CountingTheorem220.json). A common factor supplies an actual [map at a flag](../../../sheaf/dag/nodes/CountingCommonMap.json). Its [leading jet](../../../sheaf/dag/nodes/CountingJetPairing.json) and the [line weight test](../../../sheaf/dag/nodes/CountingNoCrossing.json) force [equal residual supports](../../../sheaf/dag/nodes/CountingCommonSupport.json). The [finite matrix argument](../../../sheaf/dag/nodes/CountingOrdinaryPermutation.json) then gives length one even with overlapping supports. The [smooth flag comparison](../../../sheaf/dag/nodes/CountingGivenFlagAction.json) uses the actual compact-finite fibres.
1. [H1–H8](counting/unitary.md) prove [C-7.7](../../../sheaf/dag/nodes/CountingTheorem77.json) and [C-2.16](../../../sheaf/dag/nodes/CountingTheorem216.json) for pairs. The [rectangle](../../../sheaf/dag/nodes/UnitaryRectangleLine.json) preserves the actual line. Equal counts force simplicity because each factor contributes to a top and different inputs have disjoint top supports. [H6](counting/unitary.md#h6-the-second-action-and-duality) distinguishes the Hom action from the ordinary tensor and records where duality uses the positive form.
1. [D1–D6](counting/positive.md) and [the two integrals](../src/chapters/written_unitarylift.tex) prove [A-12.5](../../../sheaf/dag/nodes/JAMSTheorem125.json) and the [four type A rows](../../../sheaf/dag/nodes/JAMSTypeAUnitarity.json) of A-2.1. The [positivity test](../../../sheaf/dag/nodes/ACAP5.json) allows zero. [A single doubled diagram](../../../sheaf/dag/nodes/ACAD8.json) forces nonvanishing independently of exhaustion. D6 compares the completed tensor, algebraic and integral pairs in the prescribed models.
1. [E1–E7](joseph/edges.md) and [E8–E14](joseph/branching.md) give a separate proof of [C-4.18](../../../sheaf/dag/nodes/CountingProposition418.json) for [#743](https://github.com/jiajunma/unipotentrepn/issues/743). On each parabolic layer the right matrices separate by coset. The two-way label incidences yield a trace identity on a permutation chain. In the signed induction two deletions with equal shifted content belong to one family by integrality at two. The transposition traces then force a common choice across the two colors.
1. For [#800](https://github.com/jiajunma/unipotentrepn/issues/800) the passage from a [whole span](../../../papers/BMSZ_annihilator_varieties.tex#L1523) to [individual lines](../../../papers/BMSZ_annihilator_varieties.tex#L1714) requires a rank and an independence argument. [L5–L8](joseph/lines.md) compare projected growth inside the same primitive quotient, prove strictness and separate the individual lines before identifying their representation. L9–L10 extend across cosets and compute the unique copy in first degree. [X3–X4](joseph/special.md) then give [C-3.24](../../../sheaf/dag/nodes/CountingProposition324.json). This route includes the nonintegral case without using the orbit label to deduce line independence.
2. [The bound for one ideal](../../../papers/BMSZ_annihilator_varieties.tex#L1444) is enough for some exhaustion arguments. At a singular parameter a constituent contributes the dimension of its stabilizer invariants. A bound on the total leaves room for strict inequality in a fibre. The [tensor chapter](../src/chapters/written_cells.tex) proves additivity at fixed annihilator degree, the family inclusion and the weighted count for the specified pair data. It also gives a two-test proof of the comparison of τ sets. [V1–V4](casian/tensor.md) check these hypotheses and prove [the family assertion of C-4.14](../../../sheaf/dag/nodes/CountingFamilyInclusion.json) on pairs. [V5–V8](casian/tensor.md) treat simultaneous walls, the [two-test path](../../../sheaf/dag/nodes/CountingProposition417.json) and the [weak-dual implication](../../../sheaf/dag/nodes/CountingTheorem423.json) separately. The direct proof of [C-4.24](../../../sheaf/dag/nodes/CountingCorollary424.json) needs no dual. X3 and X5 supply the special and orbit identifications. [#801](https://github.com/jiajunma/unipotentrepn/issues/801) separates this route from the good packet argument.
3. [C-6.10](cartan-6-10.md) tests a plane on the original block. The replacement can change dimension or form. The [marked Cartan chapter](../src/chapters/written_cartans.tex) corrects the uniqueness claim in [#755](https://github.com/jiajunma/unipotentrepn/issues/755), constructs the matched parameters and separates the two index cases. For [type D](../../../papers/BMSZ_counting_D.tex) keep the two Weyl groups and the corrected wall calculation. The [painting recursions](../../docs/blueprints/INDEX.md#counting) then count labels. [The direct count](../src/chapters/written_counts.tex) uses the full-group upper bound first. Restriction removes exactly the determinant bit at the good orthogonal end. The common-dot correspondence counts the bad factor. The independent induction classes then give C-8.7 and the fixed-signature exchanges give C-2.27 without using coherent continuation to count packet members. The Cartan modules and cell multiplicities remain necessary for the separate claims of C-8.1–C-8.6. C-9.5 concerns packet membership and irreducibility. A-9.5 concerns weak cycles.

## Distributional character limits

[T1–T7](wavefront/trace.md) construct the [character of the given action](../../../sheaf/dag/nodes/CharacterWeightedNorm.json). The local product expansion gives [the symbol bound](../../../sheaf/dag/nodes/CharacterParametrix.json), [positivity of each leading limit](../../../sheaf/dag/nodes/CharacterLeadingPositive.json) and [the ordinary wavefront test](../../../sheaf/dag/nodes/CharacterFrequencySupport.json) on the same coefficients.

[L1–L6](wavefront/limit.md) prove [ambient compact finiteness of each orbital measure](../../../sheaf/dag/nodes/RealOrbitTempered.json) and [the single-group character limit](../../../sheaf/dag/nodes/CharacterSingleLimit.json) on Schwartz tests. The isolated-orbit calculation works to all orders on its chart. The global limit retains the largest dimension.

[P1–P8](wavefront/dimension.md) address components of smaller dimension. A [rank bound](../../../sheaf/dag/nodes/CharacterFibreRank.json) for the form in (P4) gives a [proper enveloping quotient](../../../sheaf/dag/nodes/CharacterOrbitDimension.json) with growth bounded by the dimension of each relatively open real wavefront orbit. [At the prescribed half-neutral bound](../../../sheaf/dag/nodes/CharacterHalfNeutralSupport.json) this leaves only the top shape.

For A-A.1–3 see [the real degree and section trace](wavefront/induction.md) ([#709](https://github.com/jiajunma/unipotentrepn/issues/709), [#286](https://github.com/jiajunma/unipotentrepn/issues/286)). The coefficient in the general real reductive setting counts the full flag fibre. In (M4) sum over the parabolic orbits of the intersection. The one-index version of A.2 requires a single orbit. M7–M8 give a family with two fixed flags, both indices one and the actual induced character coefficient two. The coset correction on p. 92 is still needed separately. M4–M6 use the given Levi action and the compact sections, with probability compact measures, the tangent Haar density and the divided Kirillov densities of (L2). No regular character formula is needed.

For A-A.4–7 and A-9.1 see [real planes and primitive signs](wavefront/planes.md) ([#8](https://github.com/jiajunma/unipotentrepn/issues/8), [#709](https://github.com/jiajunma/unipotentrepn/issues/709)). W5 handles every point of the flag fibre and realizes its possible second flag by a real reflection. This proves the one-index condition in these groups. W7–W8 apply the string normalization and give the corrected signed lists in (9.36)–(9.37). This real cycle calculation is independent of the algebraic section proof of (9.38).

For the analytic part of [#765](https://github.com/jiajunma/unipotentrepn/issues/765), [D1–D6](wavefront/quotient.md) give the Hilbert space estimate (D4) for the single and double integrals and the character identity (D9) on each integral quotient. The argument applies to the covers and to equal adjacent widths. The operator test (D8) and the real orbit it detects are separate steps.

The analytic comparison in [#765](https://github.com/jiajunma/unipotentrepn/issues/765) continues in [E1–E7](wavefront/weyl.md). The polynomial factor in (E6) preserves the support of the frequency test and realizes (D8) exactly. The two tails are estimated in (E10) and (E11). Equation (E14) uses the actual tensor convention on both groups with all sheets. The two exponents there are computed independently.

[F1–F5](wavefront/unitary.md) finish the written proof of C-7.5 ([#765](https://github.com/jiajunma/unipotentrepn/issues/765)). Quotient by the kernel preserves the primitive sign on every shortened real chain. Symplectic densities give (F3) with the full Haar factor. Thus (E14) gives precisely one real orbit with coefficient one at every step. The independent exclusion (P11) gives its entire closure as the wavefront set. F4 shows that the test depends only on the simple pair among the given actions. CountingTheorem75 proves (7.11) and (7.12) in both sectors.

[R1–R3](wavefront/mixed.md) prove the assertion of Remark 7.8 and give the exact number of maximal real orbits. The top flag at each zero-linear step is intrinsic by equality in two rank losses. Refinement gives disjoint real lists for the different residual members in C-7.7 ([#765](https://github.com/jiajunma/unipotentrepn/issues/765), [#767](https://github.com/jiajunma/unipotentrepn/issues/767)). The independent proof of (7.16) in H8 uses the algebraic symbol.

[Principal triples and analytic parity](counting/parity.md) puts
C-2.4–7 under their paper IDs. P1 constructs the exponential chart
and the generating principal triple and proves minimality and
uniqueness on every connected complex reductive group. P2 makes
the comparison for all choices. P3–4 identify both directions
of the principal-row test, including the orthogonal and toral
boundaries, then take the central quotient in the covered unitary
case. Keep (2.2) separate from the weaker test on that quotient.

[Simple reflection moves at constant annihilator dimension](joseph/equal-degree.md)
prove an extension for C-4.19. Q2–3 rule out arrows between
different real cells over the same double cell by positivity
and the spectral radius. Q4 uses the two projected tests on each
simple letter to prove (4.16) and connectivity for these extra
moves. C-4.18 still uses only its prescribed smaller list.

[The comparisons in Counting §§2, 3 and 6](counting/conventions.md)
give C-2.9, C-2.25, C-3.7, C-3.25 and C-6.1, 2, 4, 8 under their
numbered IDs. F3 obtains (3.9) from the integral Coxeter systems
without using C-3.6. K1 needs just the root-sign test at one wall
at a time. F5–8 use the corrected reversed top pairing in every
dimension.

[C-4.3](../../../sheaf/dag/nodes/C-4.3.json) needs a sign convention. The [final-character proof](casian/final.md) gives the map printed on p. 29 at ordered weights and for linear groups. At every other weight satisfying (3.3) first reindex the simple family by (H2). H6–H10 recover the precise surviving labels by a projective line calculation, including nonabelian Cartans. H12 gives the obstruction on the genuine metaplectic compact Cartan and checks the applications.

[CountingSignedString](../../../sheaf/dag/nodes/CountingSignedString.json) uses the [quadratic path](../src/chapters/written_separation.tex#L838) on every signed block at once. The differential test takes place on the open chamber before restricting to the path. Compact residual tests justify the limit for distributions even with zero or repeated absolute exponents.

## Which external results does a route actually use?

Open issues can describe alternative proofs. Counting them all as prerequisites would put the character argument back into the direct doubling proof.

| Use | Local argument | Boundary to verify |
|---|---|---|
| Integrate a positive pair | [The unitary construction](../src/chapters/written_hilbert.tex) gives a common analytic radius and uses compact contraction for every loop. | Check the full compact action. The partial isometry used for (O1) acts on the concrete unitary flag models by (UH5). |
| Apply the Rallis decomposition | [E1–E3](ac/equality.md#e3-the-analytic-result-used-from-the-project) specialize [the prescribed blocks](../../CombUnipotent/Analysis/NativeRallisAllBlocks.lean) before taking cycles. [The comparison index](issues.md#the-rallis-decomposition-and-the-independent-character-question) identifies the compact-type proof. | Use the same paired spaces and deck character, the sign-reversed first summand, and the split residual with even parameter in quaternionic type. Match the signature and Boolean index by total size only. [#513](https://github.com/jiajunma/unipotentrepn/issues/513) tracks application to the rows. [#37](https://github.com/jiajunma/unipotentrepn/issues/37) concerns the separate character proof. |
| Read a real wavefront cycle | [The direct calculation](ac/induction-proof.md) gives weak associated cycles with signed multiplicities. | The passage to real character limits and orbit measures still requires an identification if using the distribution argument. See [#286](https://github.com/jiajunma/unipotentrepn/issues/286) and [#709](https://github.com/jiajunma/unipotentrepn/issues/709). |
| Identify the maximal ideal variety | [SR1–SR5](ac/single-reduction.md) and [PB1–PB3](ac/mixed-pbw.md) give direct written arguments. | Check the full-group ideal, central phase and both components before substituting for the registered ordinary and metaplectic claims [#222](https://github.com/jiajunma/unipotentrepn/issues/222) and [#223](https://github.com/jiajunma/unipotentrepn/issues/223). |
| Recover the unitary row | [The signed comparison](ac/unitary-reduction.md) and [the first-step detection](ac/unitary-double.md) treat different implications. | A nonzero smooth integral class [#410](https://github.com/jiajunma/unipotentrepn/issues/410) must give the specified compact-finite cycle [#411](https://github.com/jiajunma/unipotentrepn/issues/411). Preserve the second tensor convention in A-12.5. |

### Why the weak sum gives the individual equalities

In the notation of [E5–E6](ac/equality.md#e5-two-sums-in-a-single-weak-cycle-group), use the same finite signature list on both sides. The geometric upper bound makes each difference $D_i=L_i P_i-I_i^{(2)}$ an actual class. For the smaller quaternionic quotient, [E4](ac/equality.md#e4-the-smaller-quotient-has-zero-top-class) uses the last moment through dimension $N-2$. All minors of order $N-1$ vanish there. Use this argument only when the smaller term occurs. Its top contribution drops out before taking the sum.

Fix a doubled orbit. The sum of the ranks of the $D_i$ there is zero by the matched lower calculation in E5. Each rank is a nonnegative integer, so each is zero. Repeat on every orbit. An actual bundle of rank zero on every orbit has all fibres zero. Thus $D_i=0$ for each index, including an empty prediction. This reasoning would fail for a virtual difference of equal-rank bundles without the effectivity premise.

Every intervening difference in the second chain is effective and their sum is $D_i$. The same rank argument makes each vanish. In particular $L_i(P_i-I_i)=0$. The first chain gives $0\preceq P_i-I_i\preceq P_i$, precisely the interval where [T5](ac/doubling.md#t5-the-second-kernel-and-detection) detects vanishing. Therefore $P_i=I_i$. Applying the argument to the first chain gives $I_i=S_i=A_i=P_i$. This deduction uses no global injectivity of $L_i$. The remaining model checks for the application are listed in [the E6 checklist](ac/equality.md#dependency-checks-for-the-next-implementation) and [#3](https://github.com/jiajunma/unipotentrepn/issues/3).

## Reproduce the index

Run `python3 tools/written_proofs.py` at the repository root. Use `--write` to refresh section pages and `--export FILE` for the reader data. The generator checks the chapter list, label destinations, declared dependencies and paper identifiers against [the concordance](entries.tsv), [the companion](ac/nodes.tsv) and [the graded comparison](ac_steps.tsv). Prerequisite issue links describe planned work. They are separate from proof dependencies. An absent dependency annotation gives no assurance of self-containment.

The public snapshot includes 6,588 definition and statement labels from 721 chapter files and 14,131 declared dependency edges. The second graph contains 576 companion steps and 21 graded comparisons. Select a statement or step to see its prerequisites in reading order and its direct users. Search by label to find material outside the paper tags. The graphs are acyclic within their annotations. They omit implicit appeals made in prose.

## Counting v4 Remark 2.22

In [Definition 2.21 and Remark 2.22](../../../papers/BMSZ_counting_reduction_v4.pdf#page=12)
use the good parity of §2.8 and omit the metaplectic label.
The [corner calculation](../../../sheaf/dag/nodes/CountingPrimitiveCorners.json)
compares the starting index with the height of a strict drop.
For dual C all selected corners occur. For dual B and D the bottom
corner of a nonempty diagram is missing because the last drop is odd.
The [isomorphism](../../../sheaf/dag/nodes/CountingRemark222.json)
uses that corner to make the product have determinant one. Deleting
it recovers the input even when the primitive set is empty.

This proves the comparison in [#787](https://github.com/jiajunma/unipotentrepn/issues/787)
using the [corner theorem](../../../sheaf/dag/nodes/SommersCornersBCD.json)
at the end of [Sommers §5](https://arxiv.org/pdf/math/0104162).
The Lean status remains X.

[One-box restrictions and the two traces](sommers/degrees.md)
give the [generic order](../../../sheaf/dag/nodes/SommersGenericOrder.json)
for every classical signed label and both halves in type D.

[Restriction on complete isotropic flags](sommers/restriction.md)
tracks [each stabilizer character](../../../sheaf/dag/nodes/SommersBitRestriction.json)
through the strata of the first line, including the two flag components in even orthogonal type.

For [#842](https://github.com/jiajunma/unipotentrepn/issues/842)
the [column calculation](../../../sheaf/dag/nodes/SommersPrefixDefect.json)
reduces equality of Sommers values to vanishing of prefix sums modulo two.
Taking consecutive differences gives the unique representative on selected
corners. [P1–P6](sommers/split.md) prove the [split formula](../../../sheaf/dag/nodes/SommersClassicalSplitValue.json)
for [#844](https://github.com/jiajunma/unipotentrepn/issues/844), including the actual component group, the D-collapse and independence of the semisimple lift.

[K1–K5](sommers/kernel.md) prove the [kernel criterion](../../../sheaf/dag/nodes/SommersKernelCriterion.json)
for [#843](https://github.com/jiajunma/unipotentrepn/issues/843).
The [ordinary correspondence](../../../sheaf/dag/nodes/SommersOrdinaryCorrespondence.json)
is derived for arbitrary admissible partitions during restriction.
On the good partitions of C-2.22, generic orders coincide precisely for
the paired colors. Their [characters](../../../sheaf/dag/nodes/SommersPrefixCharacters.json)
are generated by the selected prefixes on the actual component group.
This supplies the last implication in the corner theorem, including the
determinant relation in B and D.
