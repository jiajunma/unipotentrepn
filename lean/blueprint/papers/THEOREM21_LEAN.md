# JAMS 2.1 · From the written argument to the existing Lean proofs

[Argument by family](THEOREM21.md) · [Use of each declaration](jams21-calls.tsv) · [Formal target #707](https://github.com/jiajunma/unipotentrepn/issues/707)

**Where to start.** Prove [`BMSZ.Theory.Paper.Theorem21`](../../CombUnipotent/Theory/JAMSUnitarity.lean#L20-L21). Take the group, action and membership in (2.2) as given. Keep the sector in the two covered cases. [`form_iff`](../../CombUnipotent/Theory/JAMSUnitarity.lean#L55-L61) asks for a continuous positive definite invariant form on the original space. The proof of that equivalence is reflexivity. The difficult direction in the mathematics is to *construct* this form.

**Status.** The existing library proves reductions, special cases and many of the steps used inside the argument. The complete theorem `BMSZ.Theory.Paper.JAMS.theorem_2_1_full` was absent from the checked environment. The written argument is under review. A link, a verified conditional implication and a proof that meets its hypotheses at this particular use give three different kinds of information. Only the last two together justify the inference.

## Reduce the quantifiers first

Apply [`theorem21_without_minimal`](../../CombUnipotent/Theory/JAMSMinimalUnitarity.lean#L41-L44) backwards. On the first conjunct apply [`remaining_linear_iff_without_quaternion_minimal`](../../CombUnipotent/Theory/JAMSQuaternionRemaining.lean#L15-L27) backwards. On the last, pass through [`classical_iff_positive_rank`](../../CombUnipotent/Theory/JAMSClassicalCompact.lean) and use [`classical_iff_infinite`](../../CombUnipotent/Theory/JAMSPieceReduction.lean). Retain the special action hypothesis in every row. Write $d$ for the matrix size over the indicated division ring, $N=p+q$ and $x$ for the dual partition.

| Remaining application | Extra restrictions after the proved reductions | Written construction and bound |
|---|---|---|
| [Real general linear](https://github.com/jiajunma/unipotentrepn/issues/320) | $d\ge 3$, at least two parts | [34](../src/chapters/written_linearform.tex) and [LG1–LG3](ac/linear-pairs.md) |
| [Quaternionic general linear](https://github.com/jiajunma/unipotentrepn/issues/320) | $d\ge 2$, at least two parts, $x\ne[2d-1,1]$ | The same proof uses complex size $2d$ and the quaternionic exclusion test. |
| [Both unitary rows](https://github.com/jiajunma/unipotentrepn/issues/321) | $p,q>0$, $N\ge 3$, even $N$ for the cover, at least two parts, $x\ne[N-1,1]$ | [35](../src/chapters/written_unitarylift.tex) constructs the quotient. [36](../src/chapters/written_unitarycount.tex) bounds the competing pairs. |
| [Six classical rows](https://github.com/jiajunma/unipotentrepn/issues/322) | Positive rank and infinite-dimensional original space | [43, (JP2)](../src/chapters/written_finitepair.tex) retains the principal parameter for a positive-dimensional metaplectic group. Use [32](../src/chapters/written_paintedcycle.tex) and [33](../src/chapters/written_goodcount.tex) for good parity, [37](../src/chapters/written_mixedbound.tex) and [38](../src/chapters/written_mixedspan.tex) for mixed parity. |

The small and compact cases eliminated by these equivalences remain part of the conclusion. Do not impose any exclusions when stating the final theorem. In particular the [unitary hypotheses](../../CombUnipotent/Theory/JAMSNonminimalUnitary.lean) use an implication in the cover variable.

## What still has to meet at the application

1. **On the given action** take a nonzero compact-finite vector, restrict the differential, keep the central character and full invariant ideal and pass to a simple quotient. [Chapter 43](../src/chapters/written_finitepair.tex) distinguishes the actual compact map, the auxiliary cover and the shared cover used for a dual pair. Use [#806](https://github.com/jiajunma/unipotentrepn/issues/806) for the classical groups and [#807](https://github.com/jiajunma/unipotentrepn/issues/807) for the four type A rows. The first formal task here is the comparison on this very compact-finite module, including the sheet and differential. The statement about an arbitrary finite module cannot supply that comparison.
2. **On the simple pairs** prove the upper bound for arbitrary competitors and construct enough independent positive classes. The argument in [chapter 8](../src/chapters/written_unitarity.tex) needs spanning and splitting on compact types. It does not require simplicity of each mixed induction. Count and classify in the $(\mathfrak g,K)$ category. [Chapter 41](../src/chapters/written_rankclosure.tex) is where both directions of the ideal and symbol test have to be justified, including the lower bound for *any* simple competitor. See [#386](https://github.com/jiajunma/unipotentrepn/issues/386) and [#694](https://github.com/jiajunma/unipotentrepn/issues/694).
3. **For the good-parity lift** [the polynomial Howe theorem](../../CombUnipotent/Howe/AlgebraicHowe.lean) gives uniqueness and recovery in case of occurrence. It allows the zero lift. The lower bound on the top cycle in (DC1)–(DC5) needs the actual two maps, the common projection and the upper bound on its kernel. See [#3](https://github.com/jiajunma/unipotentrepn/issues/3). The [positive form calculation](../../CombUnipotent/Analysis/NativePositive.lean) uses the specified integral, its normalization, the dense antilinear comparison and the two inequalities. Identify its radical quotient with the nonzero simple just obtained.
4. **Back on the original space** integrate the positive pair for the specified group by [28 through (UH4)](../src/chapters/written_hilbert.tex) and [#808](https://github.com/jiajunma/unipotentrepn/issues/808). Prove the bound for a single compact projection in [#809](https://github.com/jiajunma/unipotentrepn/issues/809). Use it in [30, (UF1)–(UF9)](../src/chapters/written_givenform.tex) to extend the map, check the group law on the dense subspace and remove the kernel by irreducibility of the original action. This is [#810](https://github.com/jiajunma/unipotentrepn/issues/810). No equivalence of representation categories enters this route.

### At the two open tests and the finite unitary count

In [I63–66](lifts/arrow-opens.md) keep the flag variables
independent until the last **linear** substitution. The
stabilizer identity is applied only on images by constant
words. For the lower bound use [I39](lifts/packet-growth.md)
on the actual Lie summand. In [I70](lifts/arrow-rank.md)
take the inverse image of the given simple in a module
generated by normal determinants. This supplies independent
changes of the two domain copies in (UC8) without constructing
a simple object for each separate rank.

[The injection I76](lifts/unitary-upper.md) is the step from
competitors to the signed index set. Give the original sorted
list to [unitaryList_split and thm_2_15](../../CombUnipotent/CountingProof/ACount.lean).
The good-first reordering is for the Weyl operators only.
These Lean statements identify the finite set. They supply
no conclusion about the number of simple pairs in its absence.

### The real upper bound and the multiplicity product

Use [I77–80](lifts/real-cut.md) with (LF4) and (LF5).
Keep the two position supports separate after the cut
and make the normal-basis factor explicit in the vector.
Use the subquotient normal determinant sequence for the
signs. At [RW4](ac/marked-walks.md) encode the signed
length of the final rise by I80. This gives an injection
into a product of finite intervals. The interval for
size $b$ has $m_b+1$ elements. Reuse
[BMSZ.TypeA.eq_7_8 and prop_7_4_real](../../CombUnipotent/CountingProof/AGeneralLinear.lean)
on the **sorted** rows, choosing the same cutoff on the
two filtered lists. The Lean product counts finite indices.
The injection from actual pairs and the realization of
distinct classes by [I51](lifts/linear-columns.md) are
separate steps.

### Comparing the quaternionic and unitary fibres

[I42–48](lifts/open-fibre.md) separate scalar differential from
the numerical half trace. For quaternionic uniqueness the first
suffices. In I46 match the two denominator powers with
[CoordinateExtension](../../CombUnipotent/AC/CoordinateExtension.lean)
and use [injective_extension](../../CombUnipotent/AC/CoordinateInjective.lean)
on the union of section images. The specific inputs are a
single finite free embedding of the first image and cancellation
by each nonzero polynomial on every component. For the unitary
cover compute the half trace with the actual sheet. The tests
in [I52–53](lifts/signature-obstruction.md) lead to
[Paired and split_iff](../../CombUnipotent/CountingProof/AParity.lean)
only after the stabilizer and jump calculation.
The [linear flag spans](lifts/linear-columns.md) use the
following ring argument directly on their chart operators.

### The ring lemmas in the packet test

Use [I38–41](lifts/packet-growth.md) for [J2](counting/linear.md).
The new input for [drop](../../CombUnipotent/Theory/MixedBoundGrowthDrop.lean)
is properness of the sum with an **ordinary prime** over the
annihilator. The finite intersection of its conjugates proves it.
Then apply [power_of_primes](../../CombUnipotent/Theory/MixedBoundPower.lean).
The exponent estimate uses [symbol_growth](../../CombUnipotent/AC/LinearDetection.lean)
in its matrix-cover domain. I40 gives the commutator proof for
products and type A too. The orbit identity for the greatest
ideal and the upper estimate on the constructed symbol have
separate proofs. Neither follows from this ring calculation.

In [I178–179](lifts/finite-projection.md) use
[DualSpace.Dense](../../CombUnipotent/Annihilator/ProjectionDimension.lean)
on the actual symbol support. The polynomial subring
acts faithfully on the entire finite graded module.
This gives the same exponent as [growth_iff_dimension](../../CombUnipotent/Theory/MixedBoundNormalGrowth.lean)
for two-sided quotients. On a cyclic vector use
[cyclic_growth](../../CombUnipotent/Annihilator/CyclicGrowth.lean).
For a native cover [hilbert](../../CombUnipotent/AC/HilbertGrowth.lean)
supplies the layer bound. In I46 the first two
normalizing variables lie in the boundary ideal.
Their relative primality in the polynomial subring
is the input to [extend_value](../../CombUnipotent/AC/CoordinateExtension.lean).
None of these uses requires the Koszul assertion of D3.

Use [I180–181](lifts/center-values.md) to check the
fixed central test. The invariant of degree $2k$ in
the ordinary skew trace coordinates needs multiplier
$2^{2k-1}$, whereas in half-trace coordinates it needs
$1/2$. The separate alternant calculation at (NR8t)
enters the lower bound, after identifying this character.

### The two local calculations in the PBW bound

Use [I172–177](ac/coordinate-derivations.md) at
[U2](ac/euler.md) and [SR2, SR5](ac/single-reduction.md).
With the determinant inverted take
[dual_apply](../../CombUnipotent/AC/JacobianLift.lean) on the
local ring as both algebras. In characteristic zero a
Noetherian module with a Leibniz operator for $\partial t=1$
has no $t$-torsion. The remaining operators descend one
coordinate at a time. At [I191–194](lifts/rank-euler.md)
take the same dual operators at a point of maximum bracket
rank. The first target is [Dense](../../CombUnipotent/Annihilator/ProjectionDimension.lean)
for the resulting linear forms, followed by the last radical
layer at that point. This gives U4 directly. This proves both the intersection
with a stable ideal used in U2 and the pair relations of SR2.

For the actual source differential use
[SourceMoment.line](../../CombUnipotent/AC/SmallExcess.lean)
and [SourceMoment.lift](../../CombUnipotent/AC/DifferentialImage.lean)
with the two kernels computed in I176. Take the derivative of
$z-ff^*/2$ in $f$ only and reuse
[AC38](VERIFICATION.md) on the filtered cokernel after
checking the maps, action, degrees and filtration of SR2.
For SR5 impose the smaller orbit equations after substitution
and use I174 on the independent differentials. This leaves
the local ring arguments and their actual instantiations to
formalize in [#384](https://github.com/jiajunma/unipotentrepn/issues/384)
and [#534](https://github.com/jiajunma/unipotentrepn/issues/534).

### A smaller target at (UT12)

The [symbol estimate](../../../sheaf/dag/nodes/UnitaryLeadingRank.json)
needs the Hom operators and leading relations of (UT1)–(UT3).
Keep the surjection in H3. On the invertible minor, (I34)
makes the map to the smaller matrix a projection in independent
variables and computes all its reduced layers. This suffices
for both inequalities in [I34](lifts/unitary-columns.md)
after (UT7). Use the polynomial image on compact types and
the group sum over **all** signatures before extracting one.
The exact graded isomorphism on the open set can be proved
separately. It need not obstruct the positivity proof.
See [#321](https://github.com/jiajunma/unipotentrepn/issues/321)
and [#410](https://github.com/jiajunma/unipotentrepn/issues/410).

### The scalar block on both sides of the double

[I81](lifts/scalar-ranks.md) gives the rank at a signed
top of the actual induced pair on the compact flag.
For the combinatorial comparison use the singleton list
in [signed_support_iff](../../CombUnipotent/Unitary/Saturation.lean).
The two coordinates of [powers](../../CombUnipotent/Unitary/Profile.lean)
count the two **domain** signs of a matrix power. The
threshold in I82 is the number of old columns strictly
higher than the inserted height, as in
[Levi.cut](../../CombUnipotent/Orbit/LeviMerge.lean).
The first and second tests are both equalities there.
This avoids the full annihilator comparison at the uses
in I34 and I36.

### A rank inequality sufficient for the lower bound

For [I83–87](lifts/doubled-pairs.md) use the actual
row problem in [RallisRange.decomposition](../../CombUnipotent/Analysis/NativeRallisComplete.lean)
with the prescribed lifts as in the last section of
[chapter 42](../src/chapters/written_scalarimage.tex).
The existential choice of rows in the accompanying
`lemma_7_9_all` does not by itself identify this problem.
For (RB12) use the two-sided radial estimate before taking
the compact-type limits. For (RB15) apply the continuous
scalar test on the translated Schwartz wave. The pairing
identity first on compact types alone would leave that
application open.

At (RB16) prove the surjection onto the algebraic cokernel
and use the last moment minors on its symbol. In particular
the hypotheses on closed subspaces and the separate family
bounds in [Rallis.of_howe](../../CombUnipotent/Analysis/IntegralCycleFamilyLowerRallis.lean)
and [Rallis.of_diagrams](../../CombUnipotent/Analysis/IntegralCycleFamilyWeakRallis.lean)
belong to their stronger interfaces. The weak rank comparison
here needs neither an embedding on completed spaces nor
a bound on the lower orbit beyond the indicated minors.
For the projection itself the whole source must have the
central scalar before applying the rank test.

For [I88–90](lifts/good-records.md) and (PT3)–(PT5)
first implement the cuts at a **fixed** ordered signature.
Keep both tests as existentials on a set of terms.
For [I164–167](lifts/record-lines.md) take the actual preceding
symbol or its zeroth layer at a surviving signed orbit. Form
[Line](../../CombUnipotent/Analysis/IntegralMarkLine.lean)
using the ordinary fibre and the scalar on its stabilizer.
Use [Survives](../../CombUnipotent/Analysis/IntegralMarkSurvival.lean)
on the full preimage of the complementary group. At excess one
evaluate its generator after the input twist. The vacuum in
this test is on the source. Then use Line.survives_iff and
[Line.action](../../CombUnipotent/Analysis/IntegralMarkOutput.lean)
on the partner extending by the identity. In $M$ divide by the
target root in [the vacuum formula](../../CombUnipotent/Analysis/IntegralMarkVacuum.lean)
before testing the sign. The first two lengths suffice for
I167. This route requires neither the whole integral power
array of [Reading](../../CombUnipotent/Analysis/IntegralMarkReading.lean)
nor the half-trace comparison on arbitrary lines. The longer
route remains available in [M1–M5](ac/marks.md). The use on
the actual recursive symbols remains to be formalized.

When starting from a painting, use the
[alternating inverse](../../CombUnipotent/MYD/CMDescentTotal.lean),
[selection on descent](../../CombUnipotent/MYD/Primitive.lean)
and [two-step image](../../CombUnipotent/MYD/BDImage.lean)
for (PT1)–(PT2). At the output
[labelClass_recovery and labelClass_descended](../../CombUnipotent/Homogeneous/LabelRecovery.lean)
operate on equality of the indicated geometric classes,
with the realization, orbit input and branch conditions
in their statements. They do not extract an isomorphism
of the two preceding pairs. For that step specialize
the reverse polynomial graph after the signature and
characters have been identified.

In starred type use the [I91–92](lifts/good-records.md)
dimension loss with even power deficits. Apply
[coordinate extension](../../CombUnipotent/AC/CoordinateExtension.lean)
only after constructing the two independent denominators
on this orbit. Require the scalar calculation on the
direct sum for every new filtration. The pointwise
identity of differential actions alone would leave both
the grading and the diagonal lift open.

For [I93–102](lifts/ordinary-descent.md) use
[PacketDescent.Pair, Same, Member and ListBound](../../CombUnipotent/AC/PacketObjects.lean).
The condition on the annihilator is inclusion of the
specified ideal. Use I94a before passing to the
equivariant simple. The [homogeneous operator lift](../../CombUnipotent/AC/FilteredOperators.lean)
models the use of actual operators before taking symbols.
Keep the two degrees on coefficients explicit. In I97
compare the full stabilizer classes using the Rees
interval calculation before reading [a geometric rank](../../CombUnipotent/AC/GeometricRanks.lean).
The rank alone is insensitive to the reflection.

With labels as indices, transport the injection via
(PT1)–(PT2) to the conclusion of
[list_bound_of_label_injections](../../CombUnipotent/AC/PacketFiniteInjection.lean).
Then [good_packet_exhaustion](../../CombUnipotent/AC/PacketExhaustion.lean)
takes that bound, the membership from I87 and separation
from (PT5). With records alone the same finite argument
adjoins one missing simple to a separated list. The
recursion must also output the upper estimates in I102
for the counting injection. An existence theorem for a
label of each simple would discard these data.

### Orthogonal step in the existing packet library

Use [I103–109](lifts/orthogonal-return.md) with the actual
arguments of [orthogonal_packet_inequality](../../CombUnipotent/AC/PacketListBound.lean).
Here the type $T$ of the Lean theorem can be the finite set of
shorter **counting records**, including their ordered signatures.
The symbol $T$ in the proof of I104 denotes the actual smaller
pair. First assign its counting record by I102.

| Arguments | Required values and proofs |
|---|---|
| $p,q,m,j,r,u,v$ | Use the ordered signature, half the smaller size, $j=(x-y)/2$, the Boolean for $\beta$ and the two precursor counts of I108. Use [column_total_weight](../../CombUnipotent/AC/PacketColumnTotal.lean) with $x,y$ the leading dual rows. |
| $f,x,y$ | Take the counting record of the smaller pair and the two bits of GW3. Equal records recover isomorphic smaller pairs by I102. Apply GD1 for the same two bits, as in [index_separation_of_gd](../../CombUnipotent/AC/PacketFromGD.lean). |
| $s_1,s_2,d_1,d_2$ | Take the two values at the chosen joint point and the two maxima $s_i^*$ on the coordinate support. Keep these pairs distinct through I106. |
| $h_x,h_y$ | Use GW1, I104–105, I106 at equality, and the zero bit in GW3 in that order. Use [determinant_bit_bound](../../CombUnipotent/AC/PacketBitValue.lean) and [balanced_axis_bit](../../CombUnipotent/AC/PacketBalancedOne.lean) with the corrected second-axis bound $u-\beta$. |
| $g,h_c$ | In the painting version forget the outer choice via (PT1)–(PT2). The fibre of complete records over the shorter one has size $\mathrm{choices}(a)\mathrm{choices}(b-\beta)$ by I88. For $a,b\ge0$ this is exactly the number of tails with a bit by [orthogonal_tail_capacity](../../CombUnipotent/AC/PacketCapacity.lean). A finite bijection into this fibre suffices, also when $b<\beta$. |

For [orthogonal_packet_exhaustion](../../CombUnipotent/AC/PacketOrthogonalExhaustion.lean)
supply the constructed family and membership and separation
as above. Alternatively use the table in I108 directly with
the finite-list argument. Only the translation to the existing
painting index needs the record-to-label equivalence.
The packet inequalities in Lean still take the geometric
descent and the rank controls as hypotheses.

### The one-pair injection

For [I110–117](lifts/mixed-operators.md) start with the
quotient word filtration on the global image. The symbol
on a chart uses the local order filtration. Identify them
at a top prime by I111. In I112 evaluation at the finite
right generators is the same map as in the chapter 37
row of [the declaration table](jams21-calls.tsv).
One can use support inclusion here. The [Noetherian
symbol result](../../CombUnipotent/Theory/MixedBoundFilteredSymbol.lean)
applies after constructing the filtration and its symbol
action. Compare the induced lattice with the quotient word
lattice before taking the support of the image.

For I117 supply the actual section, parabolic covariance,
flag determinant and Haar data to [the integral
comparison](../../CombUnipotent/Theory/InducedUnitaryPicture.lean)
as in the chapter 38 rows. For a pair proof restrict its
invariant norm to the explicitly injected compact-finite
vectors. Prove invariance for the real Lie algebra by
differentiation on those smooth vectors. This use requires
neither surjectivity of evaluation nor simplicity of the
induced representation. The flag lift, fibre comparison
and realization of the induction data are written inputs
still to be constructed in Lean.

### The finite-list target for mixed parity

The right interface for [I118–131](lifts/mixed-plane.md)
is [ListBound](../../CombUnipotent/AC/PacketObjects.lean)
at $bh$. Its inputs are exactly an arbitrary family on
$\mathrm{Fin}\,m$ of members with the implication from
pair isomorphism to equality of indices. To construct
the required injection first apply [the two relative
tests](lifts/mixed-cuts.md), then store the good label
and the codes from I130. The target is a product of
the residual index with one $\mathrm{Fin}(n_a+1)$ per
height in the ordinary rows, just the residual index
in the starred rows. Use the finite injection argument
of [list_bound_of_label_injections](../../CombUnipotent/AC/PacketFiniteInjection.lean)
with that product replacing its particular label type.
No equivalence of parameter sets is needed.

For the growth part in I120 use the independent
coordinates of [projection_count](../../CombUnipotent/Theory/MixedBoundProjectedCount.lean)
on the word quotient. Retain the extra commuting
right module in I127 until after applying I39. The
Rees comparison in I126 reduces the reverse inclusion
to a bounded kernel of powers of the central parameter
on a single finite module.

The columns of I132 are positive finite sums. The
[finite exhaustion lemma](../../CombUnipotent/AC/MixedIndexFiniteExhaustion.lean)
expects a family already consisting of separated
simple members. For I133 first use a matrix on the
classes of the constituents. Adjoining one missing
class contradicts the same finite-list bound.
The geometric and operator arguments remain written.

### From the positive columns to traces

Read [I134–145](lifts/full-axes.md) after I133. Start I135 from
[the compact kernel](../../CombUnipotent/Theory/WavefrontColumnKernel.lean),
[its diagonal](../../CombUnipotent/Theory/WavefrontColumnTrace.lean)
and [bifinite_formula](../../CombUnipotent/Theory/WavefrontColumnCharacter.lean)
in `BMSZ.Theory.WavefrontRow.Incidence.Germs.Column`. For those
coordinates the theorem takes the product measure, the genuine
action and natural scalar, the vector section model, continuity
of the two orbit actions, admissibility of the sections and both
finite trace rules. Its test is left smooth and compact bifinite.
For each flag of I132 construct these data or repeat the finite
kernel proof in I135. Identify the product Haar scale before
extending to all smooth compact tests by the trace norm bound.

I136–144 use only the resulting identity and traces on positive
modules. Keep the projection to constants on every quaternionic
unit factor before applying the one-variable equation. Finish I145
with the same quantifiers as [ListBound](../../CombUnipotent/AC/PacketObjects.lean)
on the actual packet. A trace of an arbitrary competitor, a
regular character density and a comparison of wavefront and
associated cycles play no role. The full-group restriction,
projected equations and separation on these models still need
formal proofs.

### The conjugate at each positive step

For [I154–159](lifts/same-integral.md), the corresponding
entries of [the declaration table](jams21-calls.tsv)
are PI3, PI5, PI6 and PI10 of chapter 31. Use [Bar.toBar](../../CombUnipotent/Analysis/IntegralCycleFamilyBar.lean)
and [conjugatePair](../../CombUnipotent/Analysis/NativeConjugate.lean)
with the invariant form on the preceding **actual** test
space. Supply this surjective antilinear map to
[SchrödingerPair.positive](../../CombUnipotent/Analysis/NativePositive.lean).
For the stored Haar measure the declaration
[ClassicalGroup.theorem_6_15](../../CombUnipotent/Analysis/IntegralTenPositive.lean)
provides the integral and the bound together. For an existing
integral retain it in [prescribed_bound](../../CombUnipotent/Analysis/NativeLift.lean)
with the incoming exponent from (PI10). Compare the
conjugate homeomorphism with [conjMap_pure](../../CombUnipotent/Analysis/PositiveRealTensor.lean)
on all pure tensors and extend both inverse identities by density.

The next input needs this bound on the reduced pairing,
its order after transporting the right factor, continuity
of the descended action and the projection of the polynomial
pair onto all the finite types. I157 checks these separately.
The second pairing in (RB15) uses just
[ordinary convergence](../../CombUnipotent/Analysis/NativeFirst.lean).
The independent dual comparison in [#76](https://github.com/jiajunma/unipotentrepn/issues/76)
is outside this route. The identifications on the actual
recursive inputs remain to be formalized.

### Actual compact factors and the section derivative

In [Decomposition](../../CombUnipotent/Theory/InducedUnitaryParabolic.lean)
take the functions $q,c$ of [J53](parabolic/compact-factors.md)
on $P K$. The field jac tests an arbitrary continuous function
on the entire compact group. J5 gives the differential on
the fibre and on its quotient separately. Use the resulting
section model on smooth coefficient vectors in J57. After
inversion, supply the real matrices (J64), the three limits
and joint continuity to [invertedValue_half_trace](../../CombUnipotent/LeviExtension/InducedTraceFormula.lean).
Only the half trace of that real matrix enters the derivative
in addition to the compact and coefficient terms.

In type $M$ use (J180) for the projection and (J182) for
the chosen factors. [J145–147 and J27](parabolic/mp-projection.md)
give the operator identities of [LeviLaw](../../CombUnipotent/LeviExtension/CompactModelOverlap.lean)
after the common central quotient. In [central_parts](../../CombUnipotent/AC/ReesPartsTheorem.lean)
the false index descends and the true index is genuine.
Equation (J31) identifies this involution on every section.
This supplies the inputs in words. Their instantiation in
the models of A-2.1 remains a Lean task.

### Which modules go into (DC3)

In [chapter 32](../src/chapters/written_paintedcycle.tex) use
the added rows of the [declaration table](jams21-calls.tsv) in
the following order.

* Apply [I160](lifts/doubled-ranks.md) to identify the recipient of
  (RB11) with the compact-finite pair at zero, including the scalar
  derivative. For the [affine family](../../CombUnipotent/LeviExtension/CycleOfAffineFamily.lean)
  use **the entire symbol** at $(t,s)=(0,1)$.
  Extract the isotypic coordinates before evaluating the shifts.
  The other line $(1,z)$ uses ordinary coordinates over
  $\mathbf C[z]_{(z)}$. A finite union of whole compact types
  contains each specified constant section.
* For the [local rank](../../CombUnipotent/LeviExtension/PencilRankFormula.lean)
  use **one reduced source layer**. Take the inclusion (DC3e),
  check annihilation before the quotient (DC3f), then use the
  ideal of the reduced target orbit at parameter zero.
  (DC3g) provides [bases](../../CombUnipotent/Orbit/Eigenflag/AffineLayerBasis.lean)
  for the coordinates supplied by the theorem itself. (DC3h)
  also follows by comparison with the enlarged lattice.
* [Add over the layers](../../CombUnipotent/LeviExtension/PencilSpecialRank.lean)
  only after the calculation at every fitted orbit. The
  [two reductions](../../CombUnipotent/AC/ReesCycleOperators.lean)
  in (DC3j) identify that sum with the weak coefficient of each
  induced module.

The shortest connection in the current library is
[weak_of_affine_family](../../CombUnipotent/AC/ReesWeakAffine.lean)
with exactly the same hypotheses and lattice. Keep its two
[parameter operators](../../CombUnipotent/AC/ReesFirstLattice.lean)
in order. With $p=t$ and $q=s$ the first displayed
[finalFibre](../../CombUnipotent/AC/ReesFibreClass.lean) is
$Q_*/tQ_*$. The second is $P_*/sP_*$. In I163 first obtain
the shape bound on the latter by the intersections. Transfer
it by equality of symbol supports. The
[weakAgreement](../../CombUnipotent/AC/ReesWeakAxes.lean)
for that shape now supplies the equality on the same modules.
For a direct proof with lengths, I161 gives the element $b$
and the open test of [generic_length](../../CombUnipotent/AC/OrbitGenericLength.lean)
for [same_length](../../CombUnipotent/AC/OrbitLengthReading.lean).
In [punctured_fibre_rank](../../CombUnipotent/LeviExtension/PuncturedFibreRank.lean)
use the path field enlarged in I162, the transporter for the
full group, evaluation at one on the middle group and the
constant representative for the nilpotent matrix.
The applications to the actual sections remain
formalization tasks in [#689](https://github.com/jiajunma/unipotentrepn/issues/689)
and [#793](https://github.com/jiajunma/unipotentrepn/issues/793).

### The first output and the continuous form

In [I146](lifts/one-coordinate.md) keep the operator
$P w=(w,u)u$ on the complete Hilbert space. It is
nonzero and contractive. Apply [column_common_test_alternative](../../CombUnipotent/Unitary/UFCommonAlternative.lean)
with [F14–16 and I168–169](lifts/common-observation.md).
[FiniteTypes](../../CombUnipotent/Analysis/ThetaCompactTypes.lean)
quantifies over abstract tests on the completed space.
Quotient the test by the common kernel and take finite
compact spans on the dense pair as in F14. Use the
faithful compact matrix, the uniform displacement by
one quarter and the real-linear inclusion of the smooth
vectors with inherited norm. These supply the
[common image](../src/chapters/uf_common_image.tex) needed in
[compactTestNorm_dyadic](../../CombUnipotent/Unitary/UFAppliedAlternative.lean). The maximum of the norms of the real basis
derivatives is nonnegative and positively homogeneous.
The Hilbert action is irreducible by I5.

For the native rows use [frequency_path_bound](../../CombUnipotent/Unitary/UFCompactPathBound.lean)
directly by [I171](lifts/common-observation.md). Use the
squared operator norm height of F8 since the compact value of
$H$ in I146 can exceed one. Use $F(z,t)=\exp(t\sum z_iY_i)$
on the actual group, with the two-sided derivative also at
the endpoints. Supply the family at **all** scales $2^{-n}$
and the expectation on **all** eligible units. The factor
$(1+2n_0)^\alpha$ for frame size $n_0$ converts the resulting
estimate to the height of I146. With I169 one can also use
[frequency_polynomial_bound](../../CombUnipotent/Unitary/UFPolynomialBound.lean)
at the original height.

Inside this implication use [frequency_sample_exclude](../../CombUnipotent/Unitary/UFSampleExclude.lean)
with [I170](lifts/common-observation.md). The seminorm estimate
uses $H(gh)\le H(g)H(h)$ so that the negative power of $H(g)$
has the required upper bound. The operator at the extra
index is the even bump. Each remaining one is $\mathrm i$
times a first partial test. Use the constants before
selection, with one starting index for every word. This
reduces the application to [frequency_output_exclude](../../CombUnipotent/Unitary/UFOutputExclude.lean)
as in [I148](lifts/one-coordinate.md). Use the same inclusion
over the complex numbers. Match $x_n=A v_n$ and $z_{jn}=B_jv_n$
**before** normalizing the first output. The entire domain
test, the word bounds on $x_n$ and the unscaled scalar
identities for every smooth input are distinct requirements.
The [formal reduction](../src/chapters/uf_output.tex) uses a
single common tail. Its hypotheses still need to be supplied
on the actual actions. For the other matrix models the written
proof gives the same contraction in their defining coordinates.

For [I149–151](lifts/one-coordinate.md) work in each finite
compact span. Use the rational functions of its Hermitian
matrix $D$ and maximize $t^b\|(1+tD)^{-m}D^m v\|^2$ for
$b>0$. The derivative from the left at one has the needed
sign. This gives one constant for all spans. I152 then needs
only density, the translated scalar identity, separation and
the full group action. The sum over isotypes of chapter 30
can be skipped.

### How the inputs of the frequency lemmas meet

Use [I30–32](lifts/frequency-application.md) in the fourth step.
The order of the rows matters. Each Lean implication still requires
its data on the specified action.

| Written argument | Existing implication | Data at the call |
|---|---|---|
| [F5–6](lifts/fixed-operator.md), [P2a](lifts/projection.md) | [Fixed radii](../../CombUnipotent/Unitary/UFFixedRadii.lean), [dyadic alternative](../../CombUnipotent/Unitary/UFDyadicAlternative.lean) | Work on the smooth subspace with the inherited norm. Use the projection on one line of one compact type as in I146. |
| [S1–5](lifts/one-frequency.md), I30 | [Selection](../../CombUnipotent/Unitary/UFIndexSequence.lean), [normalization](lifts/frequency-sequence.md) | Use the real inner product and the single test with its imaginary first derivatives. Preserve the first expectation and smooth the selected vectors once. |
| [S6](lifts/one-frequency.md), I31 | [Ordered words](../../CombUnipotent/Unitary/UFWordLimit.lean), [trace through the matrix size](../../CombUnipotent/Unitary/UFTraceThrough.lean) | Use the complex smooth space, the real trace-dual matrix basis and the unscaled derived operators. Control scaled words of length strictly less than the matrix size. |
| [S7](lifts/one-frequency.md), I32 | [One lower bound for every conjugation](lifts/frequency-conjugates.md), [exclusion](../../CombUnipotent/Unitary/UFConjugateExclude.lean) | Include the vector values in the completed Hilbert space. Use the derivative of the translated smooth vectors and one conjugation from the real orbit in P5. |

On a native cover use the checked [word implication](../../CombUnipotent/Unitary/UFContractWords.lean)
on the smooth domain and [exclusion](../../CombUnipotent/Unitary/UFContractExclude.lean)
in the completion, as in I32. Their common datum is the
same matrix trace list. [The shrinking step](lifts/frequency-contraction.md)
uses one element of the specified cover. The actual witnesses
and central equations still require their own proofs in Lean.

[I149–152](lifts/one-coordinate.md) apply the result to the
original seminorm and height. [L8–9](lifts/compact-sum.md)
give an alternative. No end-to-end Lean verification is claimed.

## Which proofs can be selected safely?

Use one row of [the declaration table](jams21-calls.tsv) per written chapter and directly cited local label. The place is an equation or section at which to inspect the application. The last column specifies which part to use and what the caller has to supply. A single label often collects several propositions.

* At [29, §6](../src/chapters/written_polyhowe.tex) take [`Model.finite_on_realization`](../../CombUnipotent/AC/RealizedLength.lean). The adjacent `lemma_8_5_full` explicitly requires [`DenseWitness`](../../CombUnipotent/AC/DenseWitness.lean).
* At [42, (RI1)](../src/chapters/written_scalarimage.tex) take [`Rows.problem` and its actual blocks](../../CombUnipotent/Analysis/NativeRallisFamily.lean) and the data of `Family.SiegelProblem`. [`RallisRange.decomposition`](../../CombUnipotent/Analysis/NativeRallisComplete.lean) applies to this problem directly. [`GoodParabolic.Base.rallis` and `rallis_strict`](../../CombUnipotent/Theory/GoodSiegelChart.lean) preserve the chosen factors, including the size-two quaternionic endpoint. [`Flag.native_rallis`](../../CombUnipotent/Theory/GoodIntegralActualFlag.lean) uses the normalized factors of the specified flag. A size-only existence statement still requires a comparison with the chosen row.
* [`HC.comparison_of_witness`](../../CombUnipotent/AC/SupportInduction.lean) consumes the density witness. The [route through bounds](../../CombUnipotent/AC/WitnessDimension.lean) supplies it under the `PrimitiveOrbit` hypothesis. Inspect that hypothesis separately when using [the dimension argument](../src/chapters/written_rankclosure.tex).

* In [28, §1](../src/chapters/written_hilbert.tex) apply [the completion construction](../../CombUnipotent/Analysis/PositiveCompletion.lean) to the compact action and the norm of the given form. The [finite vector lemma](../../CombUnipotent/Theory/JAMSFiniteCompactPiece.lean) applied to a closed orthogonal complement proves density in each closed compact-invariant subspace. The two series bounds in §2 supply the separate argument for local multiplication. They control differentiated words and the reordered sum independently.

* In [41, (NR8a)](../src/chapters/written_rankclosure.tex) the ring argument applies to any two-sided ideal over the invariant central kernel with the prescribed growth bound. Use [the fixed filtration](../../CombUnipotent/Theory/MixedBoundFilteredGrowth.lean), [strict drop](../../CombUnipotent/Theory/MixedBoundGrowthDrop.lean) and [the ring lemma about powers](../../CombUnipotent/Theory/MixedBoundPower.lean). This avoids having to supply a `Duflo` structure to [the older criterion](../../CombUnipotent/Theory/MixedBoundGrowthCriterion.lean). The proof of the lower bound on the specified stable quotient in (NR8) remains essential. In [34](../src/chapters/written_linearform.tex) apply this to the annihilator of the span of one compact type. In [37](../src/chapters/written_mixedbound.tex) apply it to the left annihilator detected by the right generators.

* In [35](../src/chapters/written_unitarylift.tex) use the first conclusion of [`compact_character`](../../CombUnipotent/AC/HomCompactPainting.lean) on the Hom quotient. The module of the tail enters with its given action. Negate the right oscillator action for its symbol. [Rotation](../../CombUnipotent/AC/HomPolynomialRotation.lean) uses pure substitution, keeping the vacuum twist with the coefficients. Finiteness, the local rank and survival in the positive quotient require separate arguments. In [36](../src/chapters/written_unitarycount.tex), [`thm_2_15`](../../CombUnipotent/CountingProof/ACount.lean) identifies a number of paintings after the parity split. To get the number of simple modules apply (UC10) and the disjoint rank calculation after insertion.

* At [3, (P6)](../src/chapters/written_planes.tex) and [38, (MS1)](../src/chapters/written_mixedspan.tex) use the same list of heights, one per bad pair. The upper bound uses an injection. The lower construction fixes the character order once. For (MS2) invert the argument for [the section convention](../../CombUnipotent/Theory/InducedUnitaryParabolic.lean) and use [the full compact change of variables](../../CombUnipotent/Theory/InducedUnitaryHaar.lean). In [6, (S2)](../src/chapters/written_separation.tex) use [the product measure formula](../../CombUnipotent/Theory/WavefrontGermScale.lean) and [the finite trace identity](../../CombUnipotent/Theory/WavefrontColumnAverages.lean). Supply the covariant Banach space of continuous sections to the point evaluations. Only the integrated functionals extend to the Hilbert space by the displayed bound.

### An internally supplied basis at (NR8t)

In [chapter 41](../src/chapters/written_rankclosure.tex) first form the stable core. The two [list theorems](../../CombUnipotent/Howe/WeylListTrace.lean#L66-L74) require the length, the relevant size condition in skew type and `Family.Over` on this core. They give vanishing there and the coefficient of the numerator on the same line through the singular weight. No division by the vanishing product at that weight is required. See [#382](https://github.com/jiajunma/unipotentrepn/issues/382) and batches THBU, THBV and TWC in the [ledger](VERIFICATION.md).

Continue with [I182–185](lifts/confluent-trace.md). Divide each
identity in `listFormula` by the factorial of the moment degree.
Use [the coefficient of the line moment](../../CombUnipotent/Howe/WeylContinuation.lean)
at [the wall order](../../CombUnipotent/Howe/WeylResidue.lean).
Keep the original direction through signed reordering. The product
of the slope determinants cancels against the residual product
at zero. This gives the exact constants even at opposite entries
with the same absolute value. For [#385](https://github.com/jiajunma/unipotentrepn/issues/385)
the next targets are one specified dilation monomial and separate
degree bounds for each translation. Use the first nonzero
coefficient at or below the exhibited degree. The list theorem
alone does not extract this coefficient.

For [#383](https://github.com/jiajunma/unipotentrepn/issues/383)
use [I186–190](lifts/inserted-trace.md) and (NR8w). Start with
`normalized` and [`cyclic`](../../CombUnipotent/Howe/CentralFunctional.lean),
together with vanishing on the **same** ideal from
`listFormula`. The next identity on words follows by commuting
one root letter through each power of the diagonal element.
The coefficient proof first takes place over the rational
function field in independent Cartan variables. It uses only
one series variable. The symbol map kills the lower filtration
and maps every multiple of an initial equation to zero.
On the dual space implement (6) by precomposition and scalar
multiplication. Check the Weyl relations before specializing
(7) to the identity and adjoint endomorphisms. This supplies
the hypotheses of [U4](ac/euler.md) with the given trace
normalization. [Q1–4](ac/shift.md) give the older route via
a regular chart. Their field and chart comparison is optional
for this application. These are written reductions.

The name `BMSZ.Counting.Continuation.AV.OrdinaryBasis` occurs inside the proof of [the diagonal formula](../../CombUnipotent/Howe/WeylAlternant.lean#L52-L65). Its [only field](../../CombUnipotent/Annihilator/VermaWords.lean#L64-L65) is `R.VermaPBW`. In [`numerator_support`](../../CombUnipotent/Howe/WeylSupport.lean#L19-L39) the constructor takes [`R.verma_pbw`](../../CombUnipotent/Annihilator/VermaMonomials.lean#L83-L88). This theorem proves the basis for a cyclic generator with exactly the Verma relations. The three uses in [the eigenbasis](../../CombUnipotent/Annihilator/VermaEigen.lean#L33-L36) and [the two profile lemmas](../../CombUnipotent/Annihilator/ClassProfile.lean#L36-L49) therefore require no assumption from the caller. For a proof term avoiding the record, pass the same word basis to `of_words`, [`profile_of_words` and `delta_of_words`](../../CombUnipotent/Annihilator/VermaProfile.lean#L37-L54) as explained in (NR8t).

Before the namespace move in [ee69e84fd](https://github.com/jiajunma/unipotentrepn/commit/ee69e84fd09b7db565120507b99d274801a49351), job 4923803 followed the types and bodies of the seven selected results in this calculation that touch the former namespace, across 7,299 project constants on the same compiled snapshot. The only three names there were `OrdinaryBasis`, its constructor and its projection. No type of the seven requires that class. This comparison does not remove the need for [#383](https://github.com/jiajunma/unipotentrepn/issues/383), [#384](https://github.com/jiajunma/unipotentrepn/issues/384) and [#385](https://github.com/jiajunma/unipotentrepn/issues/385) in a formal proof of the growth bound [#386](https://github.com/jiajunma/unipotentrepn/issues/386).

## Historical evidence before the migration

For current applications, check [the explicit inputs](../../../sheaf/INPUTS.md). The counts below describe the former class and do not apply to the migrated library.

The comparison uses [the selections at 5210bc5e4](https://github.com/jiajunma/unipotentrepn/blob/5210bc5e4a3918162f700bbcc63379c046b405f9/lean/blueprint/papers/jams21-calls.tsv) and the [Lean sources at 6c0e21476](https://github.com/jiajunma/unipotentrepn/tree/6c0e21476d3e7b2136ede3dc834bcd842cae8601/lean). None of the local modules reached below changed between those revisions. These are snapshot counts. Rerun [the extractor](../../../tools/jams21.py) to see the current selection.

| Set examined | Distinct names | Names with some path into `BMSZ.LocalAssumptions` | Names found in the historical replay ledger |
|---|---:|---:|---:|
| Chosen in 180 chapter and label pairs | 430 | 0 | 215 |
| All names in the 152 directly cited local labels | 1,642 | 9 | 780 |
| All local names in the 3,574 labels reached by also following the prerequisite links | 36,408 | 1,067 | 11,388 |

The two additional names in those labels are Mathlib's [`YoungDiagram`](https://github.com/leanprover-community/mathlib4/blob/b5d6a12f76ab981adb878bb0dd9067d254ee5ece/Mathlib/Combinatorics/Young/YoungDiagram.lean#L67) and [`YoungDiagram.colLen`](https://github.com/leanprover-community/mathlib4/blob/b5d6a12f76ab981adb878bb0dd9067d254ee5ece/Mathlib/Combinatorics/Young/YoungDiagram.lean#L325). The last column counts names, without claiming validity of an old check for a new use. For example, three names in the last row have changed owner module. No selected name with a record had that mismatch.

The selection consists of **268 theorems, 127 definitions and 35 inductive declarations** in all twenty chapters or extracts. It reaches 40,773 project constants in 4,280 modules when we follow all project constants in both types and bodies, including the starting names. No path from these roots reached that namespace. The nine hits in the second row consist of one in `thm:ac_full_length`, two in `def:sg_rallis` and six in `thm:native_rallis_nine`. The larger sets include alternatives and consequences. They overestimate the actual proof requirements.

The two occurrences of 430 count different things. The selected **Lean names** can be looked up at their uses. Another 430 **companion steps** form the written dependency graph, of which 324 are linked directly and 106 enter through prerequisites. They include new deductions, applicability checks and entire arguments that use several definitions. There is no one-to-one pairing of the sets. The name check cannot certify the mathematical content of these deductions, a choice of model, the hypotheses of an implication or a comparison map. For instance the two finite contractions in (S2b) do not construct the relevant continuous covariant sections. The construction and extension by the norm bound are written in chapter 6.

### Check the older applications independently

For each root below, follow project names in compiled bodies only, stopping a branch at the first projection of the main [`LocalAssumptions`](https://github.com/jiajunma/unipotentrepn/blob/6c0e21476d3e7b2136ede3dc834bcd842cae8601/lean/CombUnipotent/LocalAssumptions.lean) class. Count distinct fields among its 49 projections. This second test can miss a premise in a type, a smaller class, a choice of model or an explicit hypothesis. A positive count describes the proof term at that revision. Other proofs might avoid those fields.

| Root in its source module | Fields reached | What to do at the call |
|---|---:|---|
| [`Paper.theorem_2_1`](https://github.com/jiajunma/unipotentrepn/blob/6c0e21476d3e7b2136ede3dc834bcd842cae8601/lean/CombUnipotent/Theory/PaperTheorem.lean#L49-L53) | 15 | It requires a `Row D P n` and the class on `D`. Start from `Special xs X`. |
| [`ConstructionModel.theorem_2_1`](https://github.com/jiajunma/unipotentrepn/blob/6c0e21476d3e7b2136ede3dc834bcd842cae8601/lean/CombUnipotent/Theory/FullPacket.lean#L77) | 12 | Check the concrete packet before using any classification on a model. |
| [`GoodRows.theorem_2_1_good_real`](https://github.com/jiajunma/unipotentrepn/blob/6c0e21476d3e7b2136ede3dc834bcd842cae8601/lean/CombUnipotent/Howe/CombinedApplication.lean#L25-L31) and [`ClassicalBridge.theorem_2_1`](https://github.com/jiajunma/unipotentrepn/blob/6c0e21476d3e7b2136ede3dc834bcd842cae8601/lean/CombUnipotent/Theory/ClassicalBridge.lean#L104-L109) | 49 each | Keep the polynomial correspondence separate from occurrence, cycles and positivity. |
| [`form_iff`, `by_family`](https://github.com/jiajunma/unipotentrepn/blob/6c0e21476d3e7b2136ede3dc834bcd842cae8601/lean/CombUnipotent/Theory/JAMSUnitarity.lean), [`theorem21_ideal_iff`](https://github.com/jiajunma/unipotentrepn/blob/6c0e21476d3e7b2136ede3dc834bcd842cae8601/lean/CombUnipotent/Theory/JAMSTheoremIdeal.lean), [`theorem21_without_minimal`](https://github.com/jiajunma/unipotentrepn/blob/6c0e21476d3e7b2136ede3dc834bcd842cae8601/lean/CombUnipotent/Theory/JAMSMinimalUnitarity.lean), [`remaining_linear_iff_without_quaternion_minimal`](https://github.com/jiajunma/unipotentrepn/blob/6c0e21476d3e7b2136ede3dc834bcd842cae8601/lean/CombUnipotent/Theory/JAMSQuaternionRemaining.lean) | 0 each | Prove the residual statements above. |
| [`unitary_minimal`](https://github.com/jiajunma/unipotentrepn/blob/6c0e21476d3e7b2136ede3dc834bcd842cae8601/lean/CombUnipotent/Theory/JAMSMinimalUnitarity.lean), [`real_two`](https://github.com/jiajunma/unipotentrepn/blob/6c0e21476d3e7b2136ede3dc834bcd842cae8601/lean/CombUnipotent/Theory/JAMSRealTwo.lean), [`compact_classical`](https://github.com/jiajunma/unipotentrepn/blob/6c0e21476d3e7b2136ede3dc834bcd842cae8601/lean/CombUnipotent/Theory/JAMSClassicalCompact.lean) | 0 each | Use the stated range of each special case. |
| [`lemma_7_9_all`](https://github.com/jiajunma/unipotentrepn/blob/6c0e21476d3e7b2136ede3dc834bcd842cae8601/lean/CombUnipotent/Analysis/NativeRallisComplete.lean), [`lemma_6_3` and `lemma_6_4`](https://github.com/jiajunma/unipotentrepn/blob/6c0e21476d3e7b2136ede3dc834bcd842cae8601/lean/CombUnipotent/Analysis/NativeRadial.lean) | 0 each | Check the rows, the cover and the particular radial data. |

**Checks.** Offline XMU job 4922005 built the pinned root with Lean 4.37.1 and ran [the project audit](../Audit.lean). All 14,995 local modules were imported. Of 160,316 module table entries, 117,692 were theorems. All passed the check for axioms outside `propext`, `Classical.choice` and `Quot.sound`. The table includes repeated generated names. There were 159,714 distinct local names. Job 4923712 compared the graph with the fifteen independent `lean4hpc field-paths` queries above. Each reached the same fields and distances. The graph used the union of outgoing references for repeated names. None of the four names with different outgoing sets was reached from the indexed labels. Each selected name has a unique owner and source range. Job 4923704 checked the chapter selections, their negative tests and the two PDF builds. These checks provide no new kernel replay receipts. Keep the [ledger](VERIFICATION.md) and the open proof issues separate.
