# Real local Howe duality

Use the [verification ledger](VERIFICATION.md) to distinguish the real correspondence,
proved in [#27](https://github.com/jiajunma/unipotentrepn/issues/27), from its paper applications.
The following entries locate the existing proofs and the hypotheses at their use sites.

| Claim | Lean entry and replay | What the application still needs |
|---|---|---|
| The graph and multiplicity one | [`SchrödingerPair.howe`](../../CombUnipotent/Howe/RealDuality.lean), HWK1 | A nonzero joint map witnesses occurrence. Both uniqueness directions hold on every normalized pair. |
| The head and a positive quotient | [`simple_head` and `positive_quotient`](../../CombUnipotent/Howe/Consequences.lean), HWK1 | A simple Casselman–Wallach source, a nonzero lift for the head, and the actual joint quotient with invariant positive form for irreducibility. |
| Corrected descent in 5.2 | [`classification`](../../CombUnipotent/Howe/SmoothClassification.lean), HWL4 | The row identities, packet identification and size bound in [#315](https://github.com/jiajunma/unipotentrepn/issues/315). |
| Infinitesimal character in 10.7 | [`lemma_10_7` and `representative_character`](../../CombUnipotent/Howe/HarishPaper.lean), HT107 | The signed history, with no nonvanishing requirement for the scalar identity. |
| The projection in 10.9 | [`integral_projection`](../../CombUnipotent/Howe/ProjectionIntegral.lean), THAW | The positivity and growth range, the nonzero integral class, the cycle comparison and detection on the specified kernel. See [#316](https://github.com/jiajunma/unipotentrepn/issues/316). |
| Unitary Hom action for 12.5 | [The two homomorphisms](../../CombUnipotent/AC/HomOperators.lean), [change of polarization](../../CombUnipotent/AC/HomModel.lean), [AH5, (21)–(22)](../../CombUnipotent/AC/HomIdentity.lean) and [both central characters on the joint quotient](../../CombUnipotent/AC/HomPainting.lean), AHH1 and AHH2, with [compact covariance on both joint quotients](../../CombUnipotent/AC/HomCompactPainting.lean) in AHK1. AHK2 verifies [the target](../../CombUnipotent/AC/HomTargetTop.lean) and [negative source symbols](../../CombUnipotent/AC/HomSourceTop.lean) and [the compact rotation](../../CombUnipotent/AC/HomPolynomialRotation.lean). | The [graded quotient](https://github.com/jiajunma/unipotentrepn/issues/687) and [finite generation](https://github.com/jiajunma/unipotentrepn/issues/688) in (17) remain open. The input character is required. Any scalar twist works here. The specific [vacuum character](https://github.com/jiajunma/unipotentrepn/issues/677), smooth comparison, nonvanishing and cycles remain with [#407](https://github.com/jiajunma/unipotentrepn/issues/407). |

## Domain of the graph theorem

The [six labels](../../CombUnipotent/Analysis/Parameters.lean) in
`Kind.dual` give exactly three families, in both directions.

| Labels | Groups |
|---|---|
| B and M | The full orthogonal group of odd dimension and the real metaplectic group |
| D and C | The full orthogonal group of even dimension and the real symplectic group |
| C* and D* | The quaternionic symplectic group and the quaternionic orthogonal group |

The [signature conditions](../../CombUnipotent/Analysis/RootDensity.lean)
impose the indicated parities and no relative rank bound.
[The matrix model](../../CombUnipotent/Analysis/BalancedVacuumGeometry.lean)
uses all real isometries. The [cover data](../../CombUnipotent/Analysis/IntegralTenGroups.lean)
specify the compact square root in the metaplectic case.
[`standardPair`](../../CombUnipotent/Analysis/NativeOscillator.lean)
constructs a normalized pair for every pair of compatible signatures.
The theorem applies to every normalized realization, including valid
zero ranks. The [relation](../../CombUnipotent/Theory/GoodCoinvariantHowe.lean)
requires simple smooth objects and a nonzero continuous joint map.
The [finite-length theorem](../../CombUnipotent/Analysis/NativeClosure.lean)
also applies to a zero lift. The unique simple head requires a nonzero lift.

These labels do not cover unitary pairs, complex orthogonal and symplectic
pairs viewed as real groups, or general linear pairs of type II. The unitary
Hom model below has separate comparison tasks.

## Characters of the ordinary quotient

The [filtered projection proof](../../CombUnipotent/Theory/DistributionFiltered.lean)
in [#453](https://github.com/jiajunma/unipotentrepn/issues/453) uses just the given
filtration, stability under pullback, additivity and the two values of the
projector on simple factor characters. The principal and single-ideal branches
use this proof. For the oriented section [the flag argument](../../CombUnipotent/Howe/CharacterHalf.lean)
gives the required series for the particular quotient, even if the entire
character space has no known length theorem.

For a full-group family, [the label comparison](../../CombUnipotent/Howe/SeriesMembership.lean)
in [#468](https://github.com/jiajunma/unipotentrepn/issues/468) retains each
short exact sequence when every labelled object belongs to the comparison
category. The [standard family](../../CombUnipotent/Theory/StandardFamily.lean)
takes the series from its induction block at a valid signature and
uses the equality of the two actions on those labels. Character additivity
and independence remain explicit. On the special orthogonal subgroup,
[the two chain conditions](#restricting-a-smooth-representation-to-a-sign-kernel)
hold for the restricted action and all its closed subrepresentations.
The [comparison below](#finite-length-of-character-spaces-on-the-full-and-special-groups)
identifies the smooth objects and proves the required closure properties.
In the simple ordinary case [the matching argument](../../CombUnipotent/Theory/FinePaperPacket.lean)
already gives the label and character on the matched action.

## Finite length of character spaces on the full and special groups

The [length comparison](https://github.com/jiajunma/unipotentrepn/issues/439) applies to the standard characters
in [Construction and unitarity](../../../papers/README.md), JAMS §2,
and to the bad group in [Counting and reduction](../../../papers/BMSZ_counting_reduction_v4.pdf),
v4, Proposition 9.3. See also the [corrections](../../../papers/BMSZ_correction.tex).
We keep the distribution, the block and the label
maps fixed. A character space specifies a set of actions, a space of tests
and a trace assignment. The test space and trace alone do not imply
finite length of the actions. In particular the comparison of sets of smooth
objects is an actual hypothesis when applying the result to another
character space.

### Full groups

In the [full chart criterion](../../CombUnipotent/Howe/CharacterSteps.lean),
suppose the smooth objects of A on H are exactly the actions whose pullback
by a given isomorphism i from the real cover G to H is Casselman–Wallach
for the given cover data. The native series exists for the pullback of
each member, by the full smooth theorem. Pull back each term and map by
the inverse of i. The top action recovers the given action on H. Every
term belongs to the original set of smooth objects by the reverse direction
of the comparison. Short exact sequences are unchanged on vector spaces,
so the embedding stays closed and the surjective map open. Equivariance
follows by evaluation at the image of a group element. The inverse chart
is onto, so simplicity is unchanged. This proves finite length in A.category.
The [specializations](../../CombUnipotent/Howe/CharacterSeries.lean)
apply to every actual classical cover with its cover data by the
identity chart, and to the complete catalog on each valid signature by
its proved two-way object comparison. Neither construction requires
positive rank.

The same hypothesis gives closure under both end terms of a short exact
sequence. In the native coordinates the open quotient is Casselman–Wallach
by the smooth quotient theorem. For a closed equivariant embedding
f from U into the middle action V, its range is a closed invariant subspace
of V. The corresponding subaction is Casselman–Wallach by the smooth
submodule theorem. The canonical bijection from U to the range is
continuous and has continuous inverse since f is an embedding. Its inverse
is equivariant by injectivity and equivariance of f. It is an open surjection,
so another use of the smooth quotient theorem gives the result for U
itself, with its own topology. Transport both facts back to the given
objects by the chart equivalence.

### Series on the group of the action

Let X be an action in a character space A on any group. Assume the two end
terms of every strict short exact sequence with middle term in A belong
to A. It suffices for the closed invariant subspaces of X to satisfy both
chain conditions. For every closed equivariant embedding Y into X,
taking images strictly preserves inclusions and gives the same two
conditions on Y. We prove existence of a series for each such Y in A by
descending induction on its image in X. A zero action has the empty series.
Otherwise the set of proper closed invariant subspaces is nonempty since
it contains zero. The ascending chain condition supplies a maximal one M.
Take the [restricted action and quotient](../../CombUnipotent/Howe/CharacterCuts.lean)
on M and Y/M with
the quotient topology. The former is a closed embedding, the latter an
open surjection with that kernel, and the quotient is Hausdorff since M
is closed. Both actions are in A. The quotient is nonzero because M is
proper. The inverse image of any closed invariant subspace in Y/M is a
closed invariant subspace containing M. It is M or Y by maximality, so
the subspace downstairs is zero or the whole quotient. Thus the quotient
is simple. Composing the inclusion of M with the embedding of Y strictly
decreases the image, so the induction hypothesis gives the series on M.
Adjoin this quotient. At the identity embedding this gives the required
series on X. No group action on X beyond the given action is used here.

### Special groups

For a stage S of type B or D use the actual determinant character δ of
its defining action and H = ker δ. Use the [finite coset induction](../../CombUnipotent/Howe/CharacterInduction.lean)
I defined by FineCW.induced. In coordinates indexed by the image of δ, the action
is a permutation of coordinates followed in each coordinate by the given
action of the subgroup cocycle. For an equivariant continuous linear map
on H take its product over the coordinates. This map is continuous and
equivariant, since it commutes with every cocycle action and the common
permutation. In a short exact sequence the product inclusion is a closed
embedding. The product projection is an open surjection since each factor
is open and onto. A tuple lies in its kernel exactly when every coordinate
lies in the image of the inclusion, equivalently when the tuple lifts
coordinate by coordinate. Thus the induced sequence is topologically
short exact with the original choice of representatives.

Take the [category on H](../../CombUnipotent/Howe/CharacterSpecial.lean)
of all Y with I(Y) Casselman–Wallach in the full
cover data. End terms stay in this category by the previous two paragraphs.
For each Y, restriction of I(Y) to H satisfies both chain conditions by
[#527](https://github.com/jiajunma/unipotentrepn/issues/527). Inclusion at the identity coordinate is equivariant since the shift
fixes that coordinate and the chosen section sends $1$ to $1$, so the
cocycle there is the original element of H.
It has a continuous left inverse given by evaluation at that coordinate.
It is therefore a closed embedding, and both chain conditions descend to
Y. The preceding construction gives a series on H. This includes the empty
D stage, where δ is trivial and the coordinate set is a singleton. In the
ordinary bad factor the ambient types B, C and D give B, D and D respectively.
The full chart version is the same criterion since pulling FineCW.extension
back along the chart recovers I(Y). For a prescribed subcategory with the
two closure properties the forward implication on smooth objects suffices
to transfer the chain conditions and construct the series within that
subcategory. In particular no extension of each closed H-submodule to a
closed G-submodule has been assumed.

### Why the special category describes actual subrepresentations

The [embedding criterion](../../CombUnipotent/Howe/CharacterRestriction.lean)
gives an independent description on the determinant kernel H. A representation of H has smooth finite coset
induction on the full cover if and only if it embeds as a closed
subrepresentation of the restriction of a full Casselman–Wallach
representation. This identification uses no length claim for H.

First a product of two full Casselman–Wallach representations is
Casselman–Wallach. The product is smooth of moderate growth. Take its
smooth differential. The two coordinate inclusions are injective
intertwiners. The theorem on images of Harish-Chandra modules of finite
length gives finite length on each of their compact finite images.
The sum of these submodules has finite length. This sum lies in the
compact finite space and exhausts it, since the projections of a compact
finite vector are compact finite and the vector is the sum of their
coordinate inclusions. This gives the required algebraic length on the
full compact finite space.

Take the restriction of such an X to H. Its induced action is a strict
quotient of the product of X with its twist by δ. Use the given coset
representative s(c) for each c in the image of δ. The quotient map on
pairs is

$$
T(x,y)(c)=\pi(s(c)^{-1})(x+c\,y).
$$

The shift sends $c$ to $\delta(g)^{-1}c=\delta(g)c$ since the values square to one.
The defining cocycle is $s(c)^{-1}g\,s(\delta(g)^{-1}c)$. In its action on
the shifted coordinate the two adjacent factors cancel. This gives
exactly T applied to (π(g)x,δ(g)π(g)y). The formula is continuous
linear in every coordinate. For v in the induction write
$a=\pi(s(1))v(1)$ and take $b=\pi(s(-1))v(-1)$ when $-1$ occurs.
Otherwise set $b=a$. A continuous right inverse sends $v$ to
$((a+b)/2,(a-b)/2)$. At $c=1$ the sum is $a$. At $c=-1$ the difference
is $b$. Thus the quotient map is surjective. It is open as well.
Through a point p use the continuous section q ↦ p + S(q-Tp),
where S is this linear right inverse. The smooth quotient theorem
applies. For a closed embedding of Y into the restriction of X,
the coordinatewise map embeds I(Y) as a closed subrepresentation of
this induced restriction. The closed embedding comparison then gives
the smoothness of I(Y). The converse uses the inclusion at the
identity coordinate of I(Y). This also proves membership of every
prescribed summand in the resulting special category.

Consequently the special category is exactly the closed subrepresentations
of restrictions. It is closed under open quotients as well as closed
subobjects by induction of exact sequences. The embedding characterization
shows that the original full action and the induced action used to prove
membership need not coincide, including when the sign is trivial.

### Reading the trace on a subgroup

For a full chart with a complete smooth atlas, the [character reading](../../CombUnipotent/Howe/CharacterReading.lean)
already contains the restriction of every representative and
is closed under subobjects. A closed equivariant embedding is the left
map of a strict sequence by using the quotient by its closed image.
Consequently the reading contains the pullback of every atlas object.
Indeed match the latter to a representative and pull back that
isomorphism. This works for any subgroup map. At a full stage the chart
and inverse cancel. At the determinant kernel include Y at the identity
coordinate in the restriction of its smooth induction, placed in the
atlas by its native chart. The resulting closed embedding puts Y in the
reading on the actual subgroup.

Thus the native special category is included in the reading on that
subgroup. If extension of each member lies in the full atlas, this
is the missing reverse comparison and proves closure under quotients
and length for the entire character space. Without a forward test, a
series in the included category is still a series in the reading,
since its maps, simplicity and all term memberships persist. In the
two-orbit case the stage has type D. The full label is smooth by the
atlas comparison. Inducing the exact sequence for its maximal flag
gives native smoothness of the single quotient. Use the inclusion to
transfer its series into the reading. This needs neither an ambient
length assumption nor closure under quotients of the whole reading.

### From trace laws to the actual block filtration

The [trace argument](../../CombUnipotent/Howe/CharacterTraces.lean)
assumes additivity for strict short exact sequences (including the vanishing
on zero objects) and independence on inequivalent simple actions in this
particular category. If two simple actions have the same trace and admit
no match, they give a family indexed by the two truth values. They are
inequivalent in both directions since the inverse of an intertwining
isomorphism intertwines. Independence makes the traces distinct, a
contradiction. For a match between members the sequence with left term
zero and quotient map the match is strict. Closure under subobjects puts
its zero term in the category, so additivity gives equal traces.

For the [block comparison](../../CombUnipotent/Howe/CharacterMultiplicity.lean)
choose one representative for each trace in the spectrum of simple objects.
The preceding invariance shows that any two equivalent choices
have equal indices. Thus the family of all such traces is independent.
Its finite linear combination map is injective. Compose a linear left
inverse with the linear combination of the values zero on the chosen
block and one elsewhere. This functional vanishes on a block expansion.
Along a series the functional counts simple quotients outside the block
by additivity. When the count is zero, each simple quotient matches a
chosen representative by equality of traces. Transport the quotient map
along this match. Induction on the series now gives an actual filtration
with factors the specified representatives. Summing by additivity along
that filtration gives the expansion with coefficients the complex images
of the integer multiplicities. Independence gives their uniqueness. The
zero count of a middle object forces zero counts at both ends of a short
exact sequence because both are natural numbers.

At a normalized parabolic use its formula on the designated pair of
models. Evaluation on each target test gives the transfer of the source
trace. Substitute the source character expansion and the independently
established transfer equality on that expansion. This gives the target
expansion. It suffices for the preceding argument, and requires no
separate expansion for the kernel or for the quotient. For an oriented
quotient keep the given projection. Induct on its block filtration and
the pullback sequence, fixing each chosen factor and killing its
conjugate. Apply the projection to the original short exact sequence to
identify the quotient trace.

### Where the character comparison enters

For [ordinary virtual inductions](../../CombUnipotent/Howe/CharacterTransfer.lean)
the two filtrations give the two trace
records by additivity. On each specified pair of actions the normalized
formula identifies the transfer of the first with the second. Preservation
of sums and scalar multiples extends this to the entire virtual pair.
For induction in stages apply this calculation to both pairs with common
bottom data, then use the equality of constant terms on the same test
functions. Additivity is required only on the bottom, middle and top
spaces, and the two normalized formulas only on the small and direct
parabolics. This gives precisely the identities tested on standards.

For the small induction suppose these tests hold on the evaluated
standard basis. Independence on the target makes the block expansion
injective. Applying its linear left inverse to each test identifies the
given transfer on the evaluated basis. Compare the two linear maps on
the full space of standards, then descend by surjectivity of evaluation.
Thus the identity holds at the given inducing expansion. In the mixed
case the existing tensor basis and surjective evaluation argument in
Langlands.Tests.induced gives the same transfer equality. Apply the
normalized formula at the actual pair to get the mixed trace. These
arguments leave the standard comparisons as separate inputs if the
ordinary or staged models have yet to be constructed.

For the [split series](../../CombUnipotent/Howe/CharacterPrincipal.lean)
take the actual open quotient supplied by induction
in stages on the indicated group. Realize the full series in the exact
block just constructed using the source expansion. The kernel and
quotient belong to the block by exactness. The series proof applied to
the quotient gives its filtration. The existing principal comparison
uses the full and kernel filtrations with the given compact model. Its
total degree one supplies a unique positive-degree fine constituent.
Matching its parameter still requires the separate Vogan condition.
For the genuine cover use the full chart with its specified phase and
the same quotient comparison. In the quaternionic case
there is a single designated inducing object, so use its singleton
expansion and the native full stage directly.

In the [oriented mixed case](../../CombUnipotent/Howe/CharacterStandards.lean)
the middle action is the restriction of the
full tower action to the determinant kernel. It belongs to the native
special category by the identity embedding of the restriction. Apply
finite coset induction to the exact sequence obtained from the maximal
isotropic flag. The induced middle term is smooth, so the native quotient
theorem gives smoothness of the induced quotient. Hence the original
quotient has a series in the special category. The inclusion proved above transfers
that series into the specified character space. Only membership of the
restricted representatives and closure under subobjects are needed here.
Use the target expansion and the outside count to get the quotient
filtration. Apply the filtered projection above. This argument also
applies to the original reading with its specified projection whenever
that projection agrees on the chosen simple factors and their conjugates.
For the principal half, the existing filtered quotient already suffices.

### Inputs to the packet calculation

The comparison proves length directly for the native categories and for
the complete catalog at valid signatures. A separate character space on
the same group still needs the stated object comparisons. The principal
constructions require the inducing geometry and model membership, the
specified source expansion, normalized trace formula, standard tests
and trace laws. The fine parameter requires the Vogan condition.
The coherent classification, support and counting arguments in
[Counting 9.3](entries.tsv) remain separate. The independence problem
for the generated category on the doubled group has its own scope in [#37](https://github.com/jiajunma/unipotentrepn/issues/37).

## Shared work on main

| Work | Common mathematical object | Responsibility |
|---|---|---|
| [#7](https://github.com/jiajunma/unipotentrepn/issues/7) | The normalized Schwartz action and its vacuum | Construct and identify the oscillator. Use its actual compact action and derivatives. |
| [#26](https://github.com/jiajunma/unipotentrepn/issues/26) | [SchrödingerPair.howePair](../../CombUnipotent/Analysis/NativePair.lean) and [the smooth category](../../CombUnipotent/Analysis/NativeCategory.lean) | [Full closure](../../CombUnipotent/Analysis/NativeClosure.lean) is proved for every finite-length input and every quotient presentation. The [good filtration](../../CombUnipotent/Analysis/ThetaGood.lean) and [finite length criterion](../../CombUnipotent/Analysis/ThetaLength.lean) include zero and both covering characters. |
| [#27](https://github.com/jiajunma/unipotentrepn/issues/27) | [Pair.Joint and Pair.Howe](../../CombUnipotent/Theory/GoodCoinvariantHowe.lean) on that same pair | [Real duality](../../CombUnipotent/Howe/RealDuality.lean) proves both directions of uniqueness and multiplicity one on every normalized pair. The [projection](../../CombUnipotent/Theory/GoodCoinvariantJoint.lean) compares joint maps with the full quotient. |
| [#2](https://github.com/jiajunma/unipotentrepn/issues/2) and [#3](https://github.com/jiajunma/unipotentrepn/issues/3) | The two radical maps and the doubled models | The [paired integral radicals](../../CombUnipotent/Analysis/NativeFirstLift.lean) belong to the category by separation. See also [integral duality](../../CombUnipotent/Analysis/ThetaRadical.lean). The simple head concerns uniqueness. Convergence and positivity have their own hypotheses. |
| [#19](https://github.com/jiajunma/unipotentrepn/issues/19) | The quotient graph in §5 and the actual joint maps in §10 | Use both directions on faithful labels. Apply the unique-kernel statement to the positive quotient in Theorem 10.9. |

Keep these interfaces on the same source revision. Use the shared checkout
for edits and the common Lean queue for tests. Freeze only the verification
inputs if an imported file is changing. Keep the dependency of each theorem
visible in its statement and record accepted checks in the verification ledger.

## Proof order and source comparison

1. In [JAMS §3.4](../../../papers/BMSZ_construction_unitarity.pdf#page=20)
   the tensor is the oscillator with the given source. Thus a continuous
   joint map has the form \(X\times W\to Y\). In the quotient-of-oscillator
   convention of [Howe, Theorems 1 and 1A](https://doi.org/10.2307/1990942)
   the first label is the contragredient. No occurrence at a prescribed
   level follows from the graph.
2. Start with the compact finite degree spaces and the actual two commuting
   actions. Follow Howe §§3–5 and the
   [real proof in realreductivegroups](https://github.com/jiajunma/realreductivegroups/blob/main/blueprint/src/chapters/howe-proof.tex),
   especially Tpf-single, Tpf-blocks, Tpf-harmonics and Tpf-survival.
   Prove the separate projections to creation operators for each family.
   Retain the full orthogonal compact groups, the two signatures of the
   unitary partner and the vacuum twists. Include zero dimensions.
3. At the least degree surviving in a common quotient, use both cyclic
   actions on a compact matrix coefficient. Compare kernels also for two
   maps into isomorphic simple representations. The argument must prove
   proportionality of maps, as uniqueness of a label alone permits repeated
   copies. Compare Tpf-cyclic, Tpf-commutant and Tpf-algebraic.
4. Use dense polynomial vectors and continuous compact projections. Check
   strictness wherever an intertwiner has only dense image. Compare
   Tpf-closed and Tpf-smooth. Keep the separate automatic continuity
   question for one-sided occurrence out of the proof.
5. Pass to [the actual tower](../../CombUnipotent/Theory/GoodCoinvariantScoped.lean)
   and [joint quotients](../../CombUnipotent/Analysis/IntegralTenDuality.lean).
   Preserve both open surjectivity and the Hausdorff kernel. Check every
   use of the bilinear and closure fields on the specified model.
   [The selected row](../../CombUnipotent/Howe/SelectedRow.lean)
   now supplies the open joint conclusion from the preceding series.
   The [positive quotient argument](../../CombUnipotent/Analysis/IntegralTenHowe.lean)
   already takes the unique maximal kernel as a separate hypothesis.

The [source review](https://github.com/jiajunma/realreductivegroups/blob/main/docs/HOWE-DUALITY-SOURCES.md)
distinguishes a manuscript proof from a checked Lean result. The source
project uses Lean 4.38.0-rc2 and this project uses 4.37.1. The checked arguments use this project's definitions of the actions,
compact subgroups, quotient topology and Schwartz space.

## First degree and the graph

[The chapter](../src/chapters/real_howe.tex) gives the joint map
convention and the hypotheses of each implication. The
[first degree](../../CombUnipotent/Howe/FirstDegree.lean) may depend on
both maps under comparison. The finite rank of the surviving column
allows the [multiplicity proof](../../CombUnipotent/Howe/Multiplicity.lean)
to use an eigenvalue on its image. The
[graph construction](../../CombUnipotent/Howe/Graph.lean) gives a closed
relation, with dense projections in both directions. For arbitrary simple
labels, [DegreeSpaces.howe](../../CombUnipotent/Howe/Quotients.lean)
uses strictness of projections. For two open surjections from the same
completed tensor, OpenJoint.compare uses those surjections themselves.
[Pair.howe_of_line](../../CombUnipotent/Howe/Line.lean) covers the
one-dimensional oscillator independently of either condition.

## Real coordinates and the two categories

[Issue #389](https://github.com/jiajunma/unipotentrepn/issues/389) separates
the [model comparison](../../CombUnipotent/Howe/RealModel.lean) from the
[proof of closure and duality](../../CombUnipotent/Howe/RealTransport.lean).
The comparison consists of the two group charts, a continuous linear
equivalence intertwining the oscillator and the pullback conditions on
objects. It contains no assertion about quotients or simple objects.
The [smooth tower](../../CombUnipotent/Howe/SmoothTower.lean) uses identity
coordinates at every allowed pair, including zero ranks. For a general
[catalog](../../CombUnipotent/Howe/RealCatalog.lean) the two validity proofs
select the covers. The atlas hypothesis identifies the objects in the
chosen charts. This step still needs a comparison for any independently
constructed catalog used to prove the packet theorem.

[Issue #436](https://github.com/jiajunma/unipotentrepn/issues/436) uses
the target equivalence to obtain a [real chart](../../CombUnipotent/Howe/RealChart.lean).
The [length argument](../../CombUnipotent/Howe/RealLength.lean) transports an
actual series through the chart in both directions. On each valid entry of
a catalog with the given atlas comparison, [the representative series](../../CombUnipotent/Howe/ChartLength.lean)
keeps the chosen top representative. The [identity chart](../../CombUnipotent/Howe/AtlasChart.lean)
also works at the auxiliary entries of the normalized tower. This does
not extend the domain of the correspondence. General character spaces
and the larger generated ambient category still need their own arguments.

## Results on the native pair

For either defining dimension zero,
[howe_zero](../../CombUnipotent/Howe/Zero.lean) proves the graph and
multiplicity on the normalized oscillator.
[closure_zero](../../CombUnipotent/Howe/Finite.lean) proves the other
registered property on all finite length inputs of this pair, allowing a
zero lift. The two results use no local assumptions.

In arbitrary dimension the image of the source at one compact finite
Schwartz vector has finite dimension. The space spanned by all such
images can be infinite-dimensional. The [full lift](../../CombUnipotent/Analysis/NativeClosure.lean)
has finite length on its compact finite vectors. The common
[chain theorem](../../CombUnipotent/Analysis/NativeRallisLength.lean)
used in [the simple head proof](../../CombUnipotent/Howe/Chains.lean)
transfers that length to the closed invariant lattice. A nonzero lift
therefore has a simple quotient. For a simple source, the [joint quotient
comparison](../../CombUnipotent/Howe/Consequences.lean) supplies uniqueness
of the maximal kernel and irreducibility of the positive quotient.

## Positive scalar quotients

The [vacuum criterion](../../CombUnipotent/Analysis/ThetaScalarLift.lean)
proves irreducibility for a scalar quotient on which the vacuum survives,
provided the quotient has an invariant positive definite form. In the
two Fock actions, compact averaging after removal of the vacuum character
reduces to invariants in a fixed degree. The leading quadratic terms of
the opposite infinitesimal action generate these invariants. One direction
gives cyclicity, the other gives compact multiplicity at most one.
The [application](../../CombUnipotent/Analysis/NativeRallisAll.lean)
proves JAMS 7.9(e) for every scalar size, including the zero lower row
([#93](https://github.com/jiajunma/unipotentrepn/issues/93)). Neither
a general simple head nor a bilinear graph is used in this argument.

## Simple sources containing the inverse vacuum character

For every normalized pair, [the vacuum column](../../CombUnipotent/Howe/VacuumNative.lean)
detects continuous joint maps whenever the simple source contains
the inverse source vacuum character. On any nonzero open image, including
the full or integral lift, [evaluation](../../CombUnipotent/Howe/VacuumOpenEquiv.lean)
identifies this entire space with the target vacuum character space.
The isomorphism sends a vector to the class of its tensor with the vacuum.
It holds for reducible targets as well.

[Multiplicity and the two relations](../../CombUnipotent/Howe/VacuumGraph.lean)
hold on the original smooth pair. For a finite-dimensional object on
one side of a relation the two objects are isomorphic. Turning an arbitrary
closed relation into an isomorphism still uses the corresponding
projection hypothesis. [Open quotients](../../CombUnipotent/Howe/VacuumOpen.lean)
give kernel equality, the unique simple head of the nonzero full lift
and simplicity of positive quotients without that hypothesis.
[The integral test](../../CombUnipotent/Howe/VacuumPrescribed.lean)
applies under JAMS 6.15 with the prescribed contragredient.
This proves [#105](https://github.com/jiajunma/unipotentrepn/issues/105).
For a source missing this type, [joint harmonics](../../CombUnipotent/Howe/Harmonics.lean)
provide the higher-degree argument.

## Comparison of integral lifts

In [#115](https://github.com/jiajunma/unipotentrepn/issues/115),
[matching compact finite functionals](../../CombUnipotent/Analysis/ThetaCompactDual.lean)
gives equality of the left radicals for any two smooth duals and Haar
normalizations with fixed source and oscillator. This comparison needs
no simplicity assumption. [The integral head](../../CombUnipotent/Analysis/ThetaIntegralHead.lean)
uses the all-rank open quotient result to identify the kernel of the
projection for a simple source with a nonzero positive integral lift.
[The creation word test](../../CombUnipotent/Analysis/ThetaDiagonal.lean)
allows a prescribed invariant source form and a prescribed nonzero
compact finite vector. Finding a strictly positive coefficient for a
particular row of the tower is a further nonvanishing problem.

## Compact averages and closed relations

[Coefficient](../../CombUnipotent/Howe/Coefficient.lean) produces a
reproducing coefficient with a prescribed vector. [Intertwiner](../../CombUnipotent/Howe/Intertwiner.lean)
turns the finite degree tests into the compact operator required by the
graph argument. [Commuting](../../CombUnipotent/Howe/Commuting.lean)
proves the diagonal test if the two commutants commute on the chosen
finite space. The joint lowest spaces below supply the off-diagonal
tests and identify the harmonic spaces.

[Average](../../CombUnipotent/Howe/Average.lean) and
[Strict](../../CombUnipotent/Howe/Strict.lean) lift compact finite vectors
through a dense projection of a closed invariant relation. For moderate
Fréchet representations, generation by rapid integrals of those vectors
then gives an open surjection. The direct proof of strict projections
below needs no rapid generation hypothesis.

## Reuse from realreductivegroups

The source is [jiajunma/realreductivegroups](https://github.com/jiajunma/realreductivegroups)
at local base revision 390ae3c249448f964a9d0c80b5f0516d99f9f72f.
The following working files include unpublished work, so the SHA-256
digests identify the actual inputs. The checkout has no general license
file or license notice on these files. The separate Lean Lie Groups
license covers that dependency.

| Source | SHA-256 | Use here |
|---|---|---|
| blueprint/src/chapters/howe-proof.tex | 01864b67a73e29dfb67ae74bc949349f4104f5209ed4078ec7950f268991b44f | Manuscript comparison for the compact argument and passage to smooth objects. |
| RealCoveringGroup/Representations/CompactGroupFinite.lean | 6e32409c2c44a14a2ea213c89e3f467f23b46abe686c9098ed43165dc51b80fe | Adapt the span induction of orbitSpan_stable to orbit_stable for continuous operators. |
| RealCoveringGroup/Representations/FiniteIntertwiners.lean | 2ce74408345f3852e841a52ff74f69122287a0bd6f0aad74b0d8f1fc5e9c656f | Compare the compact averaging argument. The present maps land in the ambient Fréchet representation. |
| RealCoveringGroup/Representations/Strictness.lean | 1624d791176bfe48585b89ab8f8cc37d2b02c41fc4cea42864a131f1e9415c37 | Compare the lifting step with inverse_of_finite. Here the input is a closed relation and the remaining hypothesis is rapid generation. |

## Application in the tower

[Tower](../../CombUnipotent/Howe/Tower.lean) works on the stable
coinvariant models and their actual occurrence relation. Open quotient
maps give target recovery and multiplicity under the column conditions.
Source recovery also uses strictness on the source category. No
strictness hypothesis on the target is needed for this application.
The conclusions apply to every allowed pair once these hypotheses
are supplied.

The [construction on the standard groups](../../CombUnipotent/Howe/SmoothTower.lean)
in [#145](https://github.com/jiajunma/unipotentrepn/issues/145)
takes all six series. [Finite families of translates](../../CombUnipotent/Howe/SmoothTests.lean)
separate vectors, and recording the images of all open sets gives
[small faithful labels](../../CombUnipotent/Howe/SmoothLabels.lean).
The [projection](../../CombUnipotent/Howe/SmoothComparison.lean) agrees on all
completed tensor classes with any normalized model. [Occurrence](../../CombUnipotent/Howe/SmoothOccurrence.lean)
for a simple source is equivalent to nonvanishing at that level.
Both [composition series](../../CombUnipotent/Howe/SmoothFinite.lean) and
multiplicity one are proved on the actual tower.

[Strict projections](../../CombUnipotent/Howe/ClosedImages.lean) give the
[reverse direction and graph bijection](../../CombUnipotent/Howe/SmoothDuality.lean)
on the occurring labels. [Each choice of native pairs](../../CombUnipotent/Howe/SmoothScope.lean)
gives a quotient tower in real coordinates with finite length
on every chosen cover. For [#154](https://github.com/jiajunma/unipotentrepn/issues/154)
the [two signs](../../CombUnipotent/Howe/SmoothCharacters.lean) have the
compact values prescribed in (3.16). The [initial lines](../../CombUnipotent/Howe/SmoothLine.lean)
are simple, unitary and genuine where required.
The [actual row recursion](../../CombUnipotent/Howe/SmoothRows.lean)
is closed in the smooth category and independent of the normalized
oscillator choices. Its [projection](../../CombUnipotent/Howe/SmoothProjection.lean)
is an open surjection with the exact closed kernel prescribed by the
input character. For a simple preceding row,
[every nonzero unitarizable quotient is simple](../../CombUnipotent/Howe/SmoothRowHead.lean).
The latter result is the Howe implication in the proof on JAMS p. 74.

## Compact source and the row bound

For [#170](https://github.com/jiajunma/unipotentrepn/issues/170)
the [Haar section](../../CombUnipotent/Howe/CompactSourceSplit.lean)
identifies the full lift with the fixed tensors. Interpolation in
the given contragredient shows that these tensors are separated by
the [integral pairing](../../CombUnipotent/Howe/CompactSourceKernel.lean).
All choices of Haar measure give the same kernel. A compact smooth source
is finite dimensional, including when it is reducible. Summing the
inner products of the oscillator coordinates gives a continuous
[positive invariant form](../../CombUnipotent/Howe/CompactSourceUnitary.lean)
on the full quotient.

Compactness is equivalent to [real rank zero](../../CombUnipotent/Howe/CompactRank.lean).
All real exponents work on the source. A sufficiently large one makes
the loss in the corrected Proposition 6.12 vanish. Thus the
[actual twisted row](../../CombUnipotent/Howe/CompactRow.lean) is
unitarizable and has the order of Theorem 10.9 whenever its source
is compact. For a simple predecessor, a [nonzero fixed vector](../../CombUnipotent/Howe/CompactFixed.lean)
suffices for simplicity. The application to one row is tracked in
[#179](https://github.com/jiajunma/unipotentrepn/issues/179).

## The first actual row

The [nonvanishing proof](../../CombUnipotent/Howe/OneTensor.lean) uses
the source action on the completed tensor product. At dimension zero
the two covering signs cancel. At dimension one, a nonidentity element
implements reflection on phase space. The [momentum relation](../../CombUnipotent/Howe/OneParity.lean)
excludes a scalar operator. In particular [both characters](../../CombUnipotent/Howe/OneBoth.lean)
occur. A single coordinate in a basis of the source rules out a
negative identity on the whole tensor product. This also proves
nonvanishing for a reducible nonzero source with the indicated genuine
action when the defining dimension is at most one and the target is
nonzero in the line case.

For every [one-row painting](../../CombUnipotent/Howe/OneRow.lean)
the source falls in this range. The proof gives simplicity,
unitarizability, the genuine action and the growth bound on the actual
full quotient. Its [section into the oscillator](../../CombUnipotent/Howe/OneSpace.lean)
specifies the effect of both signs, including the determinant on the
negative initial line. See [#179](https://github.com/jiajunma/unipotentrepn/issues/179).
Orbit bounds and cycle calculations are separate parts of
[#19](https://github.com/jiajunma/unipotentrepn/issues/19).

## Maps and quotients of smooth lifts

The [map on the full lift](../../CombUnipotent/Howe/FullTensor.lean)
sends the class of a tensor to the class of its image under the
source map tensored with the identity. A [continuous functional](../../CombUnipotent/Howe/FullDescend.lean)
descends along a lifted quotient precisely when it vanishes on pure
classes from the original kernel. Those classes generate the kernel
after closure. The [right exactness theorem](../../CombUnipotent/Howe/FullExact.lean)
uses closedness of the preceding image. [Compact sources](../../CombUnipotent/Howe/FullCompact.lean)
also preserve injections by the fixed vector realization.

The [twisted functor](../../CombUnipotent/Howe/FullRows.lean) has the
same properties. This supplies the preceding quotient map when
comparing successive full and integral lifts. See [#184](https://github.com/jiajunma/unipotentrepn/issues/184)
and [#185](https://github.com/jiajunma/unipotentrepn/issues/185).

## Integral steps on smooth rows

The [actual margins](../../CombUnipotent/Howe/StepRange.lean)
include equal lengths. For [any choice of the smooth dual](../../CombUnipotent/Howe/StepPositive.lean)
the outputs have the predicted coefficient order, and are
unitarizable for unitary input. The [twisted map](../../CombUnipotent/Howe/StepComparison.lean)
is evaluated on every completed tensor. The [two tests](../../CombUnipotent/Howe/StepTest.lean)
distinguish a nonzero integral on pure tensors from detection of
every nonzero full class. For [two rows](../../CombUnipotent/Howe/StepTwo.lean)
the predecessor is simple and unitarizable with the required
bound. The tests remain separate obligations for the full
simplicity assertion of Theorem 10.9. See [#185](https://github.com/jiajunma/unipotentrepn/issues/185).

For [#243](https://github.com/jiajunma/unipotentrepn/issues/243), a
[common polynomial moment](../../CombUnipotent/Howe/CompactMoment.lean)
and the [Fock evaluation](../../CombUnipotent/Howe/CompactFock.lean)
give a [continuous left inverse](../../CombUnipotent/Howe/CompactSurjection.lean)
on a single column of pure tensors, compatible with the
[integral quotient](../../CombUnipotent/Howe/CompactIntegralColumn.lean).
The exact [polarization test](../../CombUnipotent/Howe/CompactPolarization.lean)
is sufficient for nonvanishing. For a
[painted compact step](../../CombUnipotent/Howe/CompactStep.lean)
this gives the tests when the tail already passes.
[Two rows](../../CombUnipotent/Howe/CompactTwo.lean) with compact source
satisfy this size condition except for equal rows with target of type M.

For [#255](https://github.com/jiajunma/unipotentrepn/issues/255), the
[positive truncation](../../CombUnipotent/Howe/CompactTie.lean)
forces a positive definite source at a compact tie.
The [negative determinant](../../CombUnipotent/Howe/CompactVacuum.lean)
and the [first-row model](../../CombUnipotent/Howe/CompactFirst.lean)
give a fixed input. Its tensor with the next vacuum survives
[both quotient maps](../../CombUnipotent/Howe/CompactMetaplectic.lean)
for every integral datum. This completes the
[compact two-row analytic assertions](../../CombUnipotent/Howe/CompactAll.lean).

For [#259](https://github.com/jiajunma/unipotentrepn/issues/259), the
[signed diagram](../../CombUnipotent/Howe/CompactDiagram.lean) forces
[zero preceding dimension](../../CombUnipotent/Howe/CompactPredecessor.lean)
at every compact target. For compact source the
[exact size calculation](../../CombUnipotent/Howe/CompactSizes.lean)
reduces the remaining cases to ordinary symplectic ties.
A [split vacuum column](../../CombUnipotent/Howe/CompactTieColumn.lean)
then completes the [full](../../CombUnipotent/Howe/CompactRecovery.lean)
and [integral](../../CombUnipotent/Howe/CompactRecoverIntegral.lean)
arguments. This proves the
[analytic assertions](../../CombUnipotent/Howe/CompactTowerAll.lean)
with [smooth vectors](../../CombUnipotent/Howe/CompactCompletions.lean)
for every compact step of (3.16), without assuming tests on its tail.

## Iterated integral quotients

The auxiliary [iteration](../../CombUnipotent/Howe/IterateRelation.lean)
starts at the same line as (3.16) and uses the preceding integral
quotient as its next source. The [projection from the full iteration](../../CombUnipotent/Howe/IterateProperties.lean)
uses right exactness. The [tensor comparison](../../CombUnipotent/Howe/IterateTransport.lean)
allows an equivalent source, an independent smooth dual, a different
Haar measure and a different normalized frame. It gives
[unique labels](../../CombUnipotent/Howe/IterateUnique.lean), including
zero outputs. [Agreement](../../CombUnipotent/Howe/IterateAgreement.lean)
holds through one row. The [tests on all suffixes](../../CombUnipotent/Howe/IterateAll.lean)
reduce the full analytic assertions to nonvanishing and injectivity.
See [#185](https://github.com/jiajunma/unipotentrepn/issues/185) and
the further comparisons in [#197](https://github.com/jiajunma/unipotentrepn/issues/197)
and [#198](https://github.com/jiajunma/unipotentrepn/issues/198).

### Nonvanishing by the vacuum coefficient

For [#292](https://github.com/jiajunma/unipotentrepn/issues/292)
the [polar product](../../CombUnipotent/Howe/PolarVacuum.lean)
keeps a fixed complex phase under the source integral.
The [two vacuum classes](../../CombUnipotent/Howe/PolarIntegral.lean)
give a coefficient with the target phase. The
[recursive condition](../../CombUnipotent/Howe/PolarTest.lean)
uses only the initial line, the compact vacuum characters and the
restrictions of the two printed twists. The
[iteration](../../CombUnipotent/Howe/PolarIteration.lean) gives a
[nonzero full row and a simple integral quotient](../../CombUnipotent/Howe/PolarTower.lean)
for every passing painting. Agreement of the labels requires an
additional argument.

The [first row](../../CombUnipotent/Howe/PolarStart.lean) and
[adjacent exponents](../../CombUnipotent/Howe/PolarAdjacent.lean)
reduce the test to signatures and compact signs. It holds on
[all two-row D* paintings](../../CombUnipotent/Howe/PolarTwo.lean).
For example, [the explicit family](../../CombUnipotent/Howe/PolarFamily.lean)
with odd rows $2(r+s+t)+1$ and $2(r+s)+1$ has source signature
$(2r,2s)$ and target signature $(d,d)$ with $d=2(r+s)+t+1$.
[Both real ranks are positive](../../CombUnipotent/Howe/PolarNoncompact.lean)
when $r,s$ are positive, for every nonnegative $t$.

## Smooth duals and prescribed forms

The [compact interpolation argument](../../CombUnipotent/Howe/DualFinite.lean)
and [strict projection](../../CombUnipotent/Howe/DualGraph.lean)
give a continuous [transpose](../../CombUnipotent/Howe/DualTranspose.lean).
Its [range and exactness](../../CombUnipotent/Howe/DualExact.lean)
apply to all smooth contragredients in the category. With an invariant
inner product the [conjugate](../../CombUnipotent/Howe/DualConjugate.lean)
identifies the prescribed smooth dual. The [metric formula](../../CombUnipotent/Howe/DualMetric.lean)
keeps this inner product, both quotient spaces and the Haar normalization
fixed. See [#197](https://github.com/jiajunma/unipotentrepn/issues/197).

## Maps of integral lifts

The [matrix identity](../../CombUnipotent/Howe/IntegralTranspose.lean)
constructs the [induced map](../../CombUnipotent/Howe/IntegralInduced.lean)
and determines its [transpose](../../CombUnipotent/Howe/IntegralStrict.lean).
The [adjoint formula](../../CombUnipotent/Howe/IntegralAdjointLift.lean)
and [isometry calculation](../../CombUnipotent/Howe/IntegralIsometry.lean)
keep track of the two Haar choices. The [smooth splitting](../../CombUnipotent/Howe/IntegralSplit.lean)
gives [exactness for a unitarizable middle term](../../CombUnipotent/Howe/IntegralExact.lean).
See the [row maps](../../CombUnipotent/Howe/IntegralRowMap.lean)
and [twisted metric and dual](../../CombUnipotent/Howe/IntegralRowMetric.lean)
for the application to extended paintings.

## Compact Sobolev topology on unitary actions

For [#198](https://github.com/jiajunma/unipotentrepn/issues/198) use the
[trace Casimir](../../CombUnipotent/Howe/SobolevCasimir.lean) and the
[energy equality](../../CombUnipotent/Howe/SobolevEnergy.lean) to
[reduce derivatives to compact words](../../CombUnipotent/Howe/SobolevCommutation.lean).
The [smoothing estimate](../../CombUnipotent/Howe/SobolevMoment.lean)
retains an explicit derivative seminorm. The [comparison](../../CombUnipotent/Howe/SobolevComparison.lean)
applied to the identity gives the [original smooth topology](../../CombUnipotent/Howe/SobolevTopology.lean)
for the norm of any continuous invariant inner product. The argument
requires a Casselman–Wallach action.

The [dual comparison](../../CombUnipotent/Howe/SobolevInverse.lean)
gives the [smooth pair](../../CombUnipotent/Howe/SobolevPair.lean) on a
specified contragredient. See the [stage](../../CombUnipotent/Howe/SobolevStage.lean),
[integral rows](../../CombUnipotent/Howe/SobolevRows.lean),
[Theorem 7.5](../../CombUnipotent/Howe/SobolevInduction.lean) and
[Theorem 7.12 and Lemma 10.6](../../CombUnipotent/Howe/SobolevDoubling.lean).
The source must be genuine and unitarizable in the doubled applications.
The set of all smooth vectors in the Hilbert completion is treated in
[#215](https://github.com/jiajunma/unipotentrepn/issues/215).

In [the strengthened unitary comparison](../../CombUnipotent/Howe/SobolevResidual.lean)
the closed upper image gives Theorem 7.12(d) without a generation
assumption. For [#215](https://github.com/jiajunma/unipotentrepn/issues/215)
the [projection argument](../../CombUnipotent/Howe/CompactJetProjection.lean)
approximates all compact derivatives together. The resulting
[range theorem](../../CombUnipotent/Howe/CompactJetRange.lean)
recovers even weak jets for a unitarizable Casselman–Wallach action.

The [strong derivative equations](../../CombUnipotent/Howe/CompactJetStrong.lean)
and [all mixed real directions](../../CombUnipotent/Howe/CompactJetDirections.lean)
give the same space. This proves
[the stage assertion for Casselman–Wallach actions](../../CombUnipotent/Howe/CompactJetStage.lean).
It applies to the actual [matrix integral forms](../../CombUnipotent/Howe/CompactJetMetrics.lean)
and [rows](../../CombUnipotent/Howe/CompactJetRows.lean). The conditional stage predicate quantifies over all regular
sources. For [#831](https://github.com/jiajunma/unipotentrepn/issues/831),
specialize to the actual witnesses and check their derivatives in their
own Hilbert completions. The wider assertion does not follow from #215.
The topology for nonunitary sources is tracked in
[#219](https://github.com/jiajunma/unipotentrepn/issues/219).

For [#219](https://github.com/jiajunma/unipotentrepn/issues/219),
the [first derivative estimate](../../CombUnipotent/Howe/ModerateFamily.lean)
uses the monic relation and [propagation along its powers](../../CombUnipotent/Howe/ModeratePropagation.lean).
It proves the [original topology](../../CombUnipotent/Howe/ModerateTopology.lean)
for every prescribed exact-cost Hilbert norm, also on nonunitary
Casselman–Wallach actions. The [common realization](../../CombUnipotent/Howe/ModeratePair.lean)
requires density of both embeddings and the exact estimate on the first.
The construction of the second embedding for a prescribed first one
is tracked in [#224](https://github.com/jiajunma/unipotentrepn/issues/224).

For [#224](https://github.com/jiajunma/unipotentrepn/issues/224),
[powers of the shifted compact Laplacian](../../CombUnipotent/Howe/PrescribedBound.lean)
have [dense image](../../CombUnipotent/Howe/PrescribedDensity.lean).
Their [adjoint identity](../../CombUnipotent/Howe/PrescribedEstimate.lean)
proves the missing estimate on the pairing. The
[unique dual map](../../CombUnipotent/Howe/PrescribedDual.lean)
uses exactly the prescribed completion. Its Hilbert coefficient
occurs in [normalized induction](../../CombUnipotent/Howe/PrescribedInduction.lean),
[doubling and the marked calculation](../../CombUnipotent/Howe/PrescribedDoubling.lean)
and the [actual integral steps](../../CombUnipotent/Howe/PrescribedRows.lean).

For [#270](https://github.com/jiajunma/unipotentrepn/issues/270),
[bounded extensions](../../CombUnipotent/Howe/HilbertOrbit.lean)
are [jointly continuous](../../CombUnipotent/Howe/HilbertJoint.lean).
The [inverse adjoint](../../CombUnipotent/Howe/HilbertAdjoint.lean)
realizes the action on the prescribed dual image. The
[Riesz comparison](../../CombUnipotent/Howe/HilbertRiesz.lean)
transports the real mixed derivatives. The resulting
[two linear models](../../CombUnipotent/Howe/HilbertModel.lean)
satisfy the same local hypotheses.

### Smooth vectors in prescribed completions

The [compact jet homeomorphism](../../CombUnipotent/Howe/HilbertDomain.lean)
and [strong derivative equations](../../CombUnipotent/Howe/HilbertCompact.lean)
give [recovery along all lines](../../CombUnipotent/Howe/HilbertReal.lean)
for [#270](https://github.com/jiajunma/unipotentrepn/issues/270).
The [two smooth loci](../../CombUnipotent/Howe/HilbertPair.lean) recover
the source and contragredient on [each completion](../../CombUnipotent/Howe/HilbertCompletion.lean).
This applies to [both full lifts](../../CombUnipotent/Howe/HilbertFull.lean),
[all painted iterates](../../CombUnipotent/Howe/HilbertRows.lean)
and the [reduced integral pairing](../../CombUnipotent/Howe/HilbertIntegral.lean).

The following proof bodies in `BMSZ.Howe.HilbertOrbit` were translated
from supplied arguments in Formal Geyser. The hashes and nonblank
proof line counts use `proof_record` in
[the authorship checker](../../../tools/formal_geyser/authors.py).
The Git attribution was verified with `check_git`.
These four declarations are outside the analytic counting series.

| Theorem | Route | Author | Lines | Commit | Proof SHA-256 |
| --- | --- | --- | ---: | --- | --- |
| [`compact_word_bound`](../../CombUnipotent/Howe/HilbertInputs.lean) | kimi | Kimi | 5 | [`a6fae41750`](https://github.com/jiajunma/unipotentrepn/commit/a6fae41750512942c93b9382bc7b9cd01921fe70) | `543e317661c7fecc77f752609c39df6eabd3c5e5068c35cbe1cedfa27ae956e2` |
| [`embedded_direction`](../../CombUnipotent/Howe/HilbertInputs.lean) | kimi | Kimi | 5 | [`a6fae41750`](https://github.com/jiajunma/unipotentrepn/commit/a6fae41750512942c93b9382bc7b9cd01921fe70) | `a02b691fef708acc00f51116c6bf82e76b68c4875d9d3628ff58ed0081fa949b` |
| [`finite_jet_closure`](../../CombUnipotent/Howe/HilbertInputs.lean) | kimi | Kimi | 7 | [`a6fae41750`](https://github.com/jiajunma/unipotentrepn/commit/a6fae41750512942c93b9382bc7b9cd01921fe70) | `7fed0594a472e2d4108c61bb5b3c940ba553239443b2c64581f264681a157c8a` |
| [`cofinal_completion`](../../CombUnipotent/Howe/HilbertCofinal.lean) | kimi to codex | GPT | 9 | [`4d19dda2cc`](https://github.com/jiajunma/unipotentrepn/commit/4d19dda2cc7f430cc239936ceed71cfc6eda3e90) | `76533c617b7721b47d12a09d622452dd32c82ee9893cdb4549f7907d9e346add` |

### The actual projection in Theorem 10.9

For [#316](https://github.com/jiajunma/unipotentrepn/issues/316)
the [simple head](../../CombUnipotent/Howe/ProjectionHead.lean) uses
the native theorem on a normalized pair. The [kernel argument](../../CombUnipotent/Howe/ProjectionCycle.lean)
uses only the ascending chain condition and detection on its simple
quotients, with exactness in the common orbit bound. The
[integral projection](../../CombUnipotent/Howe/ProjectionIntegral.lean)
and its [twisted version](../../CombUnipotent/Howe/ProjectionRow.lean)
send the class of a tensor to the class of that tensor.
[Positivity and the reduced pairing](../../CombUnipotent/Howe/ProjectionGrowth.lean)
are transported along this very map.
[Compact steps](../../CombUnipotent/Howe/ProjectionCompact.lean) require no
cycle comparison. The matching vacuum argument in
[#292](https://github.com/jiajunma/unipotentrepn/issues/292)
supplies nonvanishing in its stated range.

The [marked statement](../../CombUnipotent/Howe/ProjectionCharacter.lean)
uses the stabilizer lines for the painted orbit and the half-neutral
character on the actual row. The [induction](../../CombUnipotent/Howe/ProjectionInduction.lean)
takes the estimates at noncompact steps with a verified predecessor.
The remaining geometric comparisons for the lower bound
([#16](https://github.com/jiajunma/unipotentrepn/issues/16),
[#17](https://github.com/jiajunma/unipotentrepn/issues/17),
[#307](https://github.com/jiajunma/unipotentrepn/issues/307)),
and the primitive ideal and open-support hypotheses of 10.8
([#12](https://github.com/jiajunma/unipotentrepn/issues/12),
[#151](https://github.com/jiajunma/unipotentrepn/issues/151),
[#313](https://github.com/jiajunma/unipotentrepn/issues/313))
remain separate. The [character in 10.7](../../CombUnipotent/Howe/HarishPaper.lean)
is supplied by [#658](https://github.com/jiajunma/unipotentrepn/issues/658).
The full paper assertion stays open in
[#19](https://github.com/jiajunma/unipotentrepn/issues/19).

### The upper estimate along an entire history

[Full and integral upper bounds](../../CombUnipotent/Howe/ProjectionEstimate.lean)
now hold for every painting. The proof starts at the [actual character
line](../../CombUnipotent/Howe/ProjectionOrigin.lean) and includes
[nonempty small targets](../../CombUnipotent/Howe/ProjectionTiny.lean).
For each larger target it uses the [normalized geometric
bound](../../CombUnipotent/Howe/ProjectionUpper.lean) on the actual
preceding cycle. It suffices that this cycle lie below the prediction.
The [subtraction argument](../../CombUnipotent/Howe/ProjectionSubcycle.lean)
works inside the prescribed multiplicity-free fibre. No global
monotonicity of a virtual formula is assumed.

[The differential](../../CombUnipotent/Howe/ProjectionDerivatives.lean)
acts on the actual smooth row. The auxiliary
[diagram stage](../../CombUnipotent/Howe/ProjectionDiagram.lean)
uses scalar central data and the ideal generated by the directions
solely to instantiate the diagram, character and origin lemmas.
The infinitesimal character and primitive ideal at issue in 10.7
and 10.8 still require their own comparisons. The upper estimate
allows the zero cycle and does not supply the lower estimate.

### Recovering markings from signed points

The [support criterion](../../CombUnipotent/Howe/ProjectionPoints.lean)
uses one good filtration of the actual quotient. Distinct markings
of a single prediction have distinct underlying signed points, so
no additional multiplicity comparison is needed after the upper
bound. At the [first nonzero level](../../CombUnipotent/Howe/ProjectionFirst.lean)
evaluation kills all degree-one symbols. This proves support at zero
and gives [unconditional cycle equality](../../CombUnipotent/Howe/ProjectionSmallHistory.lean)
for zero dual orbit, including compact targets and the one-column
inputs outside type M. A metaplectic one-column input can have a
one-dimensional orthogonal source and a nonzero orbit.

The [terminal comparison](../../CombUnipotent/Howe/ProjectionTerminal.lean)
takes the support test on the iterated integral action itself.
It requires no simplicity hypothesis on intermediate full rows.
The [central stage](../../CombUnipotent/Howe/ProjectionCentral.lean)
takes a specified center and ideal. Its primitive input uses the
proved rank comparison on all filtrations. The BK and Vogan hypotheses,
the infinitesimal character on the full row and the general support
lower bound still require proofs.

### The two parity spaces and the first marked cycle

For the orthogonal line, [squared momentum](../../CombUnipotent/Howe/ProjectionParity.lean)
preserves the image of the actual section for either sign. The lift
cannot be finite-dimensional. On [every good filtration](../../CombUnipotent/Howe/ProjectionEscape.lean)
the support therefore contains a nonzero matrix. The
[rank-one test](../../CombUnipotent/Howe/ProjectionMinimal.lean)
puts this matrix on the required complex orbit. The actual reading
has a nonzero weak coefficient there. Since the upper bound is a
single marked generator by the quasi-distinguished formula, it fixes
both the multiplicity and the marking.

The [first-row theorem](../../CombUnipotent/Howe/ProjectionFirstCycle.lean)
holds for all six kinds and every iterated integral realization. It
uses neither a transfer of infinitesimal character nor any primitive
ideal comparison. It gives no identification of the annihilator.

## Compact invariant generation

The starting point is Tpf-moment and Tpf-fft of the manuscript cited
above, in the argument of Howe §§3–5. [Fischer positivity](../../CombUnipotent/Howe/Fischer.lean)
uses scalar evaluations and Schur products of Gram matrices. The
[moment](../../CombUnipotent/Howe/Moment.lean) on pure powers is
[onto](../../CombUnipotent/Howe/Surjective.lean) under the explicit polar
and rotation hypotheses. A [closed Euclidean ball](../../CombUnipotent/Howe/Ball.lean)
provides compact support, including the boundary. The [radial formula](../../CombUnipotent/Howe/Radial.lean)
for complex-valued real linear forms gives
[quadratic generation](../../CombUnipotent/Howe/Quadratic.lean).
The hypotheses use the substitution convention $f(X_a z)$, so the
change of variables on the parameter space absorbs $X_a g$. The
matrix and symbol calculations below implement this convention on the
creation space and its conjugate for each compact member.

## The raw joint quotient

[Grades](../../CombUnipotent/Howe/Grades.lean) uses the actual
creation grades and compact actions. Both intertwiner conditions enter
the construction of the columns. [Native](../../CombUnipotent/Howe/Native.lean)
gives the bilinear graph from these columns and rapid generation.
[Descent](../../CombUnipotent/Howe/Descent.lean) obtains smooth moderate
growth for a Hausdorff open joint quotient without finite length on the
full lift. [Joint](../../CombUnipotent/Howe/Joint.lean) therefore proves
the joint uniqueness and multiplicity statements using only columns.
[Head](../../CombUnipotent/Howe/Head.lean) uses the all-ranks proof
of [#26](https://github.com/jiajunma/unipotentrepn/issues/26) and
the open factorization to put every Hausdorff open joint quotient
in the target category. Thus the columns suffice for irreducibility
of a positive joint quotient and for a unique simple head when the
full lift is nonzero. Both assertions hold for zero members without
the columns.

## Classical compact matrices

[Products](../../CombUnipotent/Howe/Products.lean) completes the
invariant generation argument in [#61](https://github.com/jiajunma/unipotentrepn/issues/61),
including the reverse inclusion and degree zero. For
[#62](https://github.com/jiajunma/unipotentrepn/issues/62) the
[polar factorization](../../CombUnipotent/Howe/CompactPolar.lean),
[real span](../../CombUnipotent/Howe/CompactSpan.lean) and
[complex span](../../CombUnipotent/Howe/ComplexSpan.lean) hold for
every classical space with the full compact group. The
[matrix action theorem](../../CombUnipotent/Howe/MatrixAction.lean)
applies to real linear unital multiplicative actions preserving
adjoints. [HomAction](../../CombUnipotent/Howe/HomAction.lean) applies
it to both factors of the actual action on Hom. The
[rectangular calculation](../../CombUnipotent/Howe/Rectangular.lean)
and [mixed commutation](../../CombUnipotent/Howe/Mixed.lean) use
rank one operators and bilinear adjunction. [CreationSpan](../../CombUnipotent/Howe/CreationSpan.lean)
gives exact equality on the two eigenphases with the symbols of the
opposite noncompact summand. The signed form, both signature blocks
and zero spaces are retained. Realization of these symbols as the
leading terms of differential operators on actual creation grades is
part of [#63](https://github.com/jiajunma/unipotentrepn/issues/63).

[The leading terms](../../CombUnipotent/Howe/FockSymbols.lean) use
the full polarization chart and both actual polynomial differential
actions. Normal order gives a polynomial multiplier with exactly the
required evaluation on the polarization and a remainder of degree
at most the input degree. The source coordinate has the negative
trace sign and the target has the positive sign. This completes the
symbol calculation of [#62](https://github.com/jiajunma/unipotentrepn/issues/62).
The intertwiner calculation in [#63](https://github.com/jiajunma/unipotentrepn/issues/63)
uses the realization on Schwartz space and equivariance of the lower
degree maps.

## Polynomial intertwiners

The [bidegree selection](../../CombUnipotent/Howe/Trinomial.lean)
uses dilation of the input and includes zero and odd total degrees.
The [coherent kernels](../../CombUnipotent/Howe/Kernel.lean) identify
all linear maps between grades with the stated bidegree and
[intertwiners](../../CombUnipotent/Howe/KernelCovariance.lean) with
the fixed functions. The [triangular formulas](../../CombUnipotent/Howe/Triangular.lean)
apply to either compact action in the [corrected phases](../../CombUnipotent/Howe/ClassicalPhases.lean).
The comparison below handles the covering characters and the lower
degree terms of the opposite infinitesimal action.

The [creation operators](../../CombUnipotent/Howe/CreationOperators.lean)
and [slot induction](../../CombUnipotent/Howe/SlotInduction.lean) give
[equality with the Schwartz grades](../../CombUnipotent/Howe/SchwartzGrades.lean)
of the Rallis ladder, including degree zero. The second map from the
same slot is [evaluation](../../CombUnipotent/Howe/SlotEvaluation.lean)
on the polarization. Both identifications are uniform in the dimension.

The [compact comparison](../../CombUnipotent/Howe/SlotMotion.lean)
uses the same vacuum character in every grade of a given compact
group. The [component calculation](../../CombUnipotent/Howe/LowerTerms.lean)
and [correction formula](../../CombUnipotent/Howe/Corrections.lean)
replace the raising multiplier by the opposite derived operator and
equivariant lower terms. The [native comparison](../../CombUnipotent/Howe/NativeComparison.lean)
uses both covers and a single family of identifications. This supplies
the triangular formulas on the original Schwartz grades for
[#64](https://github.com/jiajunma/unipotentrepn/issues/64).

## Closed images and strict projections

[The projection theorem](https://github.com/jiajunma/unipotentrepn/issues/65)
concerns a closed invariant relation in a product of two objects of
the same native category. A dense first projection must be onto and
open. The rapid generation criterion above gives one sufficient
condition. The direct proof below works without the existence part
of the general globalization theorem
in [#40](https://github.com/jiajunma/unipotentrepn/issues/40).

1. Factor out the vertical subspace. On the resulting graph use
   the [fixed-scale comparison](../../CombUnipotent/Howe/EmbeddingBound.lean)
   proved for [#116](https://github.com/jiajunma/unipotentrepn/issues/116).
   For an [orbit norm](../../CombUnipotent/Howe/OrbitNorm.lean) $p$ on
   the ambient representation and a [controlled seminorm](../../CombUnipotent/Howe/OrbitControl.lean)
   $q$ on the domain of an injective continuous intertwiner $T$,
   write $L_q(v)$ for the maximum of $q$ on the derivatives along
   the [chosen real basis](../../CombUnipotent/Howe/RealCharts.lean).
   There is a finite $C(R)$ for which $q(v)\le C(R)p(Tv)$ whenever
   $L_q(v)\le Rq(v)$. The [algebraic injection](../../CombUnipotent/Howe/InjectiveLength.lean)
   preserves the finite length argument before the inverse is known
   to be continuous.
2. [Strong line derivatives](../../CombUnipotent/Howe/StrongDerivative.lean)
   are proved in the lifted coordinates. For every Schwartz test the
   [smoothing](../../CombUnipotent/Howe/ScaleIntegral.lean) uses a
   smooth window on the scaled coordinate. The exact [integration by
   parts formula](../../CombUnipotent/Howe/ScaleParts.lean) gives
   the [leading term of each word](../../CombUnipotent/Howe/ScaledWord.lean)
   assuming the zeroth order coefficients converge for all tests
   ([#117](https://github.com/jiajunma/unipotentrepn/issues/117)).
   The [ordered trace operators](../../CombUnipotent/Howe/TraceCentral.lean)
   satisfy monic polynomials on the complete representation.
   [Their first $d$ symbols](../../CombUnipotent/Howe/TraceSymbol.lean)
   detect nilpotence, where $d$ is the complex dimension of the
   defining space. [Minimizing the squared norm](../../CombUnipotent/Howe/TraceMinimum.lean)
   proves contraction in the real group. The [equations in product coordinates](../../CombUnipotent/Howe/TraceFrequency.lean)
   include all classical forms, arbitrary finite covers and zero ranks
   ([#118](https://github.com/jiajunma/unipotentrepn/issues/118)).
3. [Polynomial comparison](../../CombUnipotent/Howe/PolynomialBound.lean)
   follows by contradiction. A bounded loss on doubling the scale
   would suffice by induction, so failure gives [normalized witnesses](../../CombUnipotent/Howe/ScaleFailure.lean)
   with loss at least $2^i$ at scales $R_i$ tending to infinity.
   Rescale at $h_i=1/R_i$. A norming functional at each vector
   gives [one common nonzero limit](../../CombUnipotent/Howe/ScaleFunctional.lean)
   dominated by each translated seminorm up to a translate-dependent
   constant. The [half-scale comparison](../../CombUnipotent/Howe/ScaleComparison.lean)
   gives a first derivative inequality for every translate
   ([#119](https://github.com/jiajunma/unipotentrepn/issues/119)).
4. Given a polynomial bound of order $N$,
   [uniform induction and closed range](../../CombUnipotent/Howe/InducedTopology.lean)
   now follow by a [dyadic comparison](../../CombUnipotent/Howe/DyadicBound.lean)
   ([#120](https://github.com/jiajunma/unipotentrepn/issues/120)).
   Take the [local smoothing](../../CombUnipotent/Howe/SmoothKernel.lean)
   $A_h$ of mass one and use $B_h=1-(1-A_h)^{2N+1}$.
   [Iteration](../../CombUnipotent/Howe/PowerApproximation.lean)
   gains one factor of $h$ for each application of $1-A_h$ at
   the cost of passing to a larger continuous seminorm. The comparison
   with $R=h^{-2}$ on successive differences of $B_h$ leaves a
   summable error, and one fixed initial scale permits absorption.
   This gives the needed cancellation for the dyadic argument.
5. [Take the quotient by the kernel](../../CombUnipotent/Howe/RelationQuotient.lean)
   of a continuous intertwiner into a Casselman–Wallach object.
   Smooth moderate growth descends to that quotient, so the injection
   theorem gives closed range. The first projection on a closed invariant
   relation has a [smooth moderate growth domain](../../CombUnipotent/Howe/RelationSmooth.lean).
   Density and open mapping give [strict projections](../../CombUnipotent/Howe/ClosedImages.lean).

## Restricting a smooth representation to a sign kernel

[Issue #527](https://github.com/jiajunma/unipotentrepn/issues/527) concerns the restriction in
[Counting v4, Proposition 9.3](../../../papers/BMSZ_counting_reduction_v4.pdf#page=61).
In the split D case the bad group is $\mathrm{SO}(n_b,n_b)$.
The [chain conditions](../../CombUnipotent/Howe/RestrictionChains.lean) hold for **all** closed invariant subspaces,
including ones that do not extend to subrepresentations of the full group.

Let $G$ be the given classical cover with its cover data, $X$ a
Casselman–Wallach representation with action $\pi$, and $i:H\to G$ a
homomorphism with image the kernel of a continuous sign $\epsilon$.
The sign has absolute value one, so $\epsilon\pi$ is again a
Casselman–Wallach representation by the [twist theorem](../../CombUnipotent/Analysis/NativeTwistDual.lean).
If $i$ is surjective, every closed subspace stable under $\pi\circ i$
is stable under $\pi$, by choosing a preimage for each group element.
The two lattices have the same inclusions. This covers the trivial sign.
Otherwise take $r$ with $\epsilon(r)=-1$.

For a closed $H$-invariant subspace $M$ put
$$
  L_M=\{(x,y)\in X\times X \mid x+y\in M,\ \pi(r)(x-y)\in M\}.
$$
These conditions are inverse images of $M$ under continuous linear maps.
An even element preserves $M$. For any odd $a$, the operator
$\pi(a)$ takes $v$ into $M$ whenever $\pi(r)v\in M$, because
$a r^{-1}$ is even. Under $(\pi(g),\epsilon(g)\pi(g))$, the two tests
become $\pi(g)(x+y)$ and $\pi(rg)(x-y)$ for even $g$, or
$\pi(g)(x-y)$ and $\pi(rg)(x+y)$ for odd $g$. In each case both tests
hold. Inclusion is preserved, and $(x,x)\in L_M$ exactly when $2x\in M$,
equivalently $x\in M$. Thus proper inclusions remain proper.

For any two full-group Casselman–Wallach representations $E,F$ on
the same cover and any closed invariant $L\subset E\times F$ use
$$
  P_L=\mathrm{pr}_1(L),\qquad Q_L=\{y\in F\mid (0,y)\in L\}.
$$
Both are invariant by the diagonal action and $Q_L$ is closed by
continuity. The [product and its closed invariant subspace](../../CombUnipotent/Howe/RelationSmooth.lean)
are smooth of moderate growth. The first projection restricted to $L$
is a continuous intertwiner into $E$, which satisfies the full
Casselman–Wallach hypothesis for the very same cover data.
The [closed image theorem](../../CombUnipotent/Howe/ClosedImages.lean)
therefore makes $P_L$ closed. In particular every compact-finite vector
of its closure lifts, with no separate density hypothesis on the projection.
This use of the closed image theorem needs no length assumption on $L$
or on the restriction. No assertion about sums of arbitrary closed
subspaces is used.

For $L\subset N$ both coordinates increase. If $P_L=P_N$, lift the first
coordinate of each $(x,y)\in N$ to $(x,z)\in L$. The difference $(0,y-z)$
belongs to $N$. If also $Q_N\subset Q_L$, the difference belongs to $L$,
so $N=L$. Every strict inclusion hence increases the first coordinate
or keeps it fixed and strictly increases the second. The lexicographic
relations in both directions are well founded by the
[full-group chain conditions](../../CombUnipotent/Analysis/NativeSmoothChains.lean)
on $E$ and $F$. Pulling back first to relations and then along $M\mapsto L_M$
proves both chain conditions for $\pi\circ i$. For any closed equivariant embedding,
taking images preserves closedness and strict inclusions, so its source
inherits both chain conditions.
Each prescribed summand has such an embedding because its projection is a
continuous left inverse.

The [determinant](../../CombUnipotent/Howe/RestrictionStage.lean) is pulled back from the defining representation. Its
kernel includes the covering kernel. In positive orthogonal dimension
a real reflection of determinant $-1$ lifts first through the matrix
isomorphism and then through the surjective covering projection.
In dimension zero every endomorphism has determinant one. This includes
the empty D stage by its dimension formula. In the tower coordinates
the [actual subgroup map](../../CombUnipotent/Howe/RestrictionOrthogonal.lean) is the determinant-kernel inclusion followed
by the chart isomorphism. The result applies to this composite once
the action pulled to the full chart is Casselman–Wallach. The [character comparison](#finite-length-of-character-spaces-on-the-full-and-special-groups)
uses these chains on the kernel. It distinguishes the native smooth
category from the trace and model hypotheses on the induced characters.

## Frequencies of rescaled windows

The [localization argument](../../CombUnipotent/Howe/TraceLocalization.lean)
uses compact frequency tests and the highest order terms of the trace
equations. For [#119](https://github.com/jiajunma/unipotentrepn/issues/119)
the [actual scalar limits](../../CombUnipotent/Howe/TraceScaled.lean)
require convergence only on undifferentiated Schwartz tests.
The [contraction theorem](../../CombUnipotent/Howe/TraceRescaled.lean)
uses the forward Fourier convention. Every frequency detected by such a
limit has all its adjoint coordinates simultaneously smaller in absolute
value than any prescribed positive tolerance after a suitable conjugation.
The [witness](../../CombUnipotent/Howe/ScaleWitness.lean) from failure
of polynomial comparison excludes every such contraction. On a compact
ball of small multipliers, [bounds for all derivative orders](../../CombUnipotent/Howe/FrequencyOrders.lean)
give geometric decay in every continuous Schwartz seminorm.
[Iteration](../../CombUnipotent/Howe/FrequencyBounds.lean) forces the
limit to vanish on tests there. The [excluded radius](../../CombUnipotent/Howe/FrequencyExclude.lean)
is independent of the translating element, even though the seminorm
bounds can depend on it.

## Joint lowest spaces

For [#64](https://github.com/jiajunma/unipotentrepn/issues/64) the
[common complement](../../CombUnipotent/Howe/NativeLowest.lean)
uses one Haar average on the product compact group. The discarded
space is the closure of the algebraic span of earlier full-group
translates. The [partial inverse](../../CombUnipotent/Howe/ReverseMaps.lean)
and [propagation](../../CombUnipotent/Howe/Propagation.lean) imply
[vanishing to lower grades](../../CombUnipotent/Howe/FirstMaps.lean).
Only the sums of the mixed lifts have to preserve the complement for
the [commutation argument](../../CombUnipotent/Howe/FirstCommutants.lean).
[Generation](../../CombUnipotent/Howe/FirstGeneration.lean) in every
grade gives [both compact columns](../../CombUnipotent/Howe/Harmonics.lean).
The construction works for all normalized pairs, including zero ranks.

## Consequences in all ranks

[Consequences](../../CombUnipotent/Howe/Consequences.lean) discharges
the column hypotheses in the joint comparison, uniqueness of the maximal
kernel, existence of the simple head for a nonzero full lift, and
irreducibility of a nonzero positive open quotient. The source is a
nonzero simple object of the native category. For simple objects on
both sides the multiplicity bound holds for all continuous equivariant
bilinear maps, with no openness assumption. For those same maps
[SchrödingerPair.howe](../../CombUnipotent/Howe/RealDuality.lean)
gives both directions of uniqueness up to continuous equivariant
isomorphism by applying the proof of [#65](https://github.com/jiajunma/unipotentrepn/issues/65)
on each side. Together with [full closure](../../CombUnipotent/Analysis/NativeClosure.lean)
this proves the two assertions directly on the given normalized pair.
No nonvanishing assertion for a prescribed input follows.

## Group charts, labels and histories

[Change of groups](../../CombUnipotent/Howe/ChangeGroups.lean)
identifies the closed relation spaces and the joint maps, retaining
the given Hausdorff quotient and its open projection. In the
[real catalog](../../CombUnipotent/Howe/RealCatalog.lean) the oscillator
comparison comes from the two prescribed normalizations. The hypothesis
`SmoothAtlas` identifies the categories on valid signatures with the
native Casselman–Wallach categories in the given coordinates.
The labels are already separated by the atlas. Hence both directions
of the graph and multiplicity one hold for those labels.
For [#391](https://github.com/jiajunma/unipotentrepn/issues/391),
the [quotient model](../../CombUnipotent/Theory/GoodCoinvariantScoped.lean)
identifies every allowed pair in real coordinates. Transport gives
closure and the graph. Composition with the open projection then
gives source recovery and multiplicity for the quotient. None of
these deductions uses a category length assumption. In the
[initial catalog](../../CombUnipotent/Theory/GoodIntegralActualGroups.lean)
the chart comparison is explicit. In [#393](https://github.com/jiajunma/unipotentrepn/issues/393)
the [tower](../../CombUnipotent/Theory/TowerFromPairs.lean) takes the
validity witness from the row or induction block. Its real chart gives
a series on the actual representative, including the zero object.
For [#513](https://github.com/jiajunma/unipotentrepn/issues/513), apply the
[native comparison](../../CombUnipotent/Theory/GoodSiegelChart.lean) to the scalar
factors of the actual painted row. Its support and twists are supplied by the
row program. The strict quaternionic sequence uses the lower family on those
same factors. On a [chosen flag](../../CombUnipotent/Theory/GoodIntegralActualFlag.lean)
use the normalized model of that flag. The stage tests, two cycle identities,
and the matched limits or their stated alternatives remain separate.
The catalog retains its character spaces throughout this argument.
The [optional distribution route](../../CombUnipotent/Theory/GoodIntegralActualCharacterInputs.lean)
adds exactly the doubled groups of the flags and restricts the result back to
the original domain ([#547](https://github.com/jiajunma/unipotentrepn/issues/547)).
This leaves [#37](https://github.com/jiajunma/unipotentrepn/issues/37) independent
of the native proof. None of these comparisons supplies occurrence or
nonvanishing for an arbitrary theta lift.

For [#574](https://github.com/jiajunma/unipotentrepn/issues/574)
the [actual presentations](../../CombUnipotent/Theory/StageMatrixIdeals.lean)
identify the good, mixed and type A ideals. The
[remaining wall tests](../../CombUnipotent/Theory/GoodIntegralActualGoodList.lean)
concern one packet and the designated restrictions.
The two Howe fields, the smooth length field, the lists of pairs
and categories and the singleton scope have been removed.
The [generated ambient category](../../CombUnipotent/Theory/GoodIntegralOscillatorCWObjects.lean)
has separate length questions in [#437](https://github.com/jiajunma/unipotentrepn/issues/437).

For [#560](https://github.com/jiajunma/unipotentrepn/issues/560)
the [complete catalog](../../CombUnipotent/Howe/FullCatalog.lean)
chooses one representative of every smooth class on each valid real
chart. It keeps both original oscillator actions and the given groups.
Outside that domain it retains the original labels. On the valid
domain an [old label](../../CombUnipotent/Howe/OriginalLabel.lean)
has a unique matching class precisely when pullback along the chart
is Casselman–Wallach. This includes the zero object. The
[quotient theorem](../../CombUnipotent/Howe/FullTower.lean)
uses a single tower for closure, the graph in both directions and
multiplicity one. Identifying the paper's particular packet labels
still requires the corresponding pullback checks.

For [#500](https://github.com/jiajunma/unipotentrepn/issues/500)
swap the conjugate factors of the compact kernel and take the adjoint.
This transports the finite rank bound to the reciprocal character.
The [two chain conditions](../../CombUnipotent/Howe/ActualScalarChains.lean)
hold for both choices on a specified Siegel problem. The
[direct argument on the given plane](#scalar-generators-without-a-siegel-problem)
gives [both chain conditions](../../CombUnipotent/Howe/ScalarEvenChains.lean)
for the entire scalar constructor, including the two ordinary graph rows
in positive even grade.

The [joint quotient theorem](../../CombUnipotent/Howe/AdmissibleSource.lean)
also works for a nonzero topologically simple Fréchet source with
continuous orbits and finite compact multiplicities. The proof only
needs finite rank after compact averaging on this side. For the
[twisted source](../../CombUnipotent/Howe/RowSource.lean) this follows
from the computed cycle of the previous series.
For [#351](https://github.com/jiajunma/unipotentrepn/issues/351)
[the selected step](../../CombUnipotent/Howe/SelectedRow.lean)
uses the cycle assignment on the preceding stage, the computed cycle,
completeness and the unitary input twist. Equality of the selected
entry identifies the actual oscillator. The assignment follows by
examining the seed or last row of [the preceding registrations](../../CombUnipotent/Theory/ScopedRows.lean).
This proof uses no cycle or joint conclusion at the current step.
[The histories of §10](../../CombUnipotent/Howe/History.lean) still
supply a convenient specialization to integral rows. The real forms
provide the complex algebra coordinates before any wall is selected. The smooth atlas gives
the closure theorem. On normalized charts the Przebinda theorem in [#173](https://github.com/jiajunma/unipotentrepn/issues/173)
identifies the two central actions
and specifies the transferred infinitesimal character.

For [#119](https://github.com/jiajunma/unipotentrepn/issues/119)
the [translated limits](../../CombUnipotent/Howe/LimitSeminorm.lean)
are continuous seminorms on the Schwartz test space. A single test
detects all translates, and the action bound compares any two.
The frequency argument in the polynomial bound uses a scalar limit
dominated by these seminorms.

## Scalar generators without a Siegel problem

The constructor for a scalar section in [#500](https://github.com/jiajunma/unipotentrepn/issues/500)
allows any family, index and choice of coordinates.
Its [precise type](../../CombUnipotent/Theory/GoodIntegralOscillatorCW.lean)
uses the ambient group attached to the family and its chosen inducing plane. In [JAMS §7.3](../../../papers/README.md)
equation (7.20) is an additional size condition on (7.19). Equation (7.21)
specifies the character. We can use (7.21) on the plane without assuming
(7.20) for the input partition. The regular descent, support and twists of
a specified Siegel problem are unnecessary for this comparison.

### The ambient signature and the actual exponent

Write $N$ for the size of the input diagram and $v=q_1+q_2$ for the source
dimension. Put $m=v+\kappa(s,N,v)$. The [signature calculation](../../CombUnipotent/Howe/ScalarParameters.lean) fixes the signatures of
the two summands as $(q_1,q_2)$ and $(q_1+\kappa,q_2+\kappa)$.
The negative of the first form and the second form have sum signature
$(m,m)$. In particular, its ambient kind cannot be B since the dimension
is even. The diagram identifies the kind with the dual of $s$ except that
the two ordinary orthogonal kinds can be interchanged. This proves the
target column in the table. Each diagram phase includes the actual cover data.

For $m>0$ the modular calculation gives the exponent
$(2m-2\epsilon)/4$ of the absolute value of the complex determinant on the
plane, where $\epsilon=-1$ for a symplectic form and $+1$ for an orthogonal
form. Multiply by the natural character. Its absolute value adds the
exponent $0$, $1/2$ or $-1/2$ by the power equation in (7.21). This gives
the following exponents for the normalized covariance of the full section.

| Input | Ambient kind | Exponent |
|---|---|---|
| B | metaplectic | $(m+1)/2$ |
| D | C | $(m+1)/2$ |
| C or metaplectic | D | $(m-1)/2$ |
| $C^*$ | $D^*$ | $m/2$ |
| $D^*$ | $C^*$ | $m/2$ |

For C or metaplectic input the inducing character is trivial.
In the last two cases the inducing character is positive by uniqueness
of the quaternionic root or its inverse. The normalized covariance is
therefore the indicated real power as a complex number. In type $C^*$ the
source has equal grades and the index gives an intermediate signature
of size $N$ with both grades even. Hence both $v$ and $N$ are even and
$m=v+\max(N-v,0)$ is even. In $D^*$ the ambient
signature itself has both grades even.

### The boundary and the reciprocal character

At [common grade zero](../../CombUnipotent/Howe/ScalarRanks.lean) the defining space is zero by the grading dimension formula.
Every element preserves the inducing plane, including any nontrivial
covering element. For each compact element use it as the parabolic
element and use the identity as the compact argument in the section
formula. Translation then expresses each value of the compact picture
as a scalar times the value at the identity. Evaluation there is
injective since the compact realization is injective. The representation
has dimension at most one. The two orders on its closed invariant
subspaces are well founded. This argument applies to every chosen
section, even before testing the character.

For positive dimension it suffices to treat every realization for the
natural character. For the reciprocal take a normalized natural section
on the same plane and use the compact integral pairing. Complex
conjugation and exchange of the two variables transpose the finite
compact tests. Strict inclusion reverses on annihilators in the opposite
realization, by separation on each finite image. Thus each of the two
chain conditions on the natural side supplies the opposite one on the
reciprocal side. This is the existing argument in
[chains_of_natural](../../CombUnipotent/Howe/NaturalReduction.lean).

### The quaternionic symplectic input

For [the skew picture](../../CombUnipotent/Howe/ScalarSkewChains.lean) with $s=\mathrm{C}^*$ write $m=2n$. In the ambient $\mathrm{D}^*$-space
the two grading spaces have dimension $2n$. Choose an orthonormal
basis of the positive grade indexed by the two copies of $1,\ldots,n$.
Its quaternionic transforms give the opposite grade. The form sign and
the grading sign are $1$ and $-1$ respectively. This is exactly the
basis needed for the skew matrix picture.

Use the compact picture and the actual covariance of the given section.
Its compact types and its polynomial coordinates depend only on the
basis, the section and the natural character. In the coordinates adapted
to the given inducing plane the standard frame realizes compact congruences.
The cover data of the chosen phase lift the noncompact matrix curves for
each index and scalar. The normalization proved above is precisely the
factor $|\det|^n$ in the evaluation on these curves. Differentiating them
therefore gives the boost operators of the skew model with parameter $n$.
The compact congruences give the row operators. With the compact type
classification this constructs the full compact model of the original
section. Its spectrum gives a bound of $2n+1$ on strict chains. Both
orders follow by the bounded height argument. The proof fixes the original
plane and applies to every realization of the section.

### Compact characters for the two orthogonal inputs

Let the input be B or D. Both ambient targets are symplectic, with the
metaplectic cover in B. The two signs of the form and grading are negative.
An orthonormal basis of the positive grade of dimension $m$ thus supplies
the symmetric matrix picture on the original plane.

A twist for this picture must extend the inducing character on the compact
stabilizer. In D the constant character satisfies the square equation.
The quotient of any two natural characters factors through the two
orientations of the real general linear Levi. Thus the only options are
the constant and the determinant sign. They extend with fourth powers
$1$ and $\delta^2$ respectively, where $\delta$ denotes the square of the
compact determinant.

In B use the [untwisted vacuum](../../CombUnipotent/Howe/ScalarTwists.lean) of the specified diagram. Its compact
restriction is a continuous character by compact left equivariance and
the value at the identity. On the compact stabilizer the slice is fixed
and the vacuum has absolute value one. This character consequently
restricts to the genuine seed. Write $r$ for the negative difference of
the two grades of the intermediate group. Their sum is odd by validity of
the B signature, so $r$ is odd. The compact vacuum formula expresses the
character as the $r$-th power of the metaplectic line. The square of this
line is the compact determinant, so its fourth power is $\delta$.
Multiplication by the compact determinant adds two to the fourth-power
index and implements the other orientation. Powers of $\delta$ restrict
trivially on the stabilizer and shift the index by four. Both possible
characters therefore extend with index one or three. This uses no
assumption about the auxiliary unitary twist of the family.

### The symmetric picture even at a half-integral shift

Here $m$ denotes the actual common grade. Work in positive dimension
and put $k=m+1$. We use the above twist of fourth-power index $\alpha$.
The fourth power of the section character is $|\det|^{2k}$ by the
absolute value calculation and the fourth-power identity of the
inducing character. Use the two polynomial pictures indexed by $b$,
the direct one and its conjugate, and write $\alpha_b=\alpha$ and
$-\alpha$ respectively. For an integral determinant shift $a$, write
$z$ for the determinant of the moving lower block, conjugating it in
the second picture. Its absolute value is the reciprocal of the
parabolic determinant norm. The quotient of the two oriented compact
lines at the new and old base points has fourth power
$(\bar z/z)^{\alpha_b-4a}$. The quotient of the translated vacuum
section by its starting value, denoted by $A$, therefore satisfies
$$A^4(z\bar z)^k=(\bar z/z)^{\alpha_b-4a}.$$
It is smooth along the lifted curves by naturality and both $A,z$
start at one. Differentiating this identity fixes the first derivative
without a choice of fourth root. Multiplying by the moving polynomial
and adding the derivative for the real direction to $i$ times that
for the imaginary direction gives the negative of the polynomial
$$D_r(a,i)p=2Q_i p+(r/2-2a)z_{ii}p,\qquad r=k+\alpha_b.$$
Here $Q_i$ differentiates the graph by the quadratic term and $z_{ii}$
is its diagonal coordinate. The two lifted paths exist by the phase
data. Their derivatives are actual first derivatives of the section
in its space. Evaluation and injectivity of the compact picture put
the embedded $D_r(a,i)p$ in the first derivatives of the line of $p$.

For [neighboring decreasing integral weights](../../CombUnipotent/Howe/ScalarSymArrow.lean) $x$ and $y=x+e_i$ use the
adjacent highest vectors $p,q$ with a common shift $a$. Write $J_0$
for the known Casimir jump at zero shift parameter. Then
$$4D_r(a,i)p=J_0(a,i)p+2r z_{ii}p.$$
The right side is in the symmetric polynomial subspace. Its Fischer
pairing with $q$ is
$$2(4x_i+r-2i)\langle q,z_{ii}p\rangle$$
using zero-based indices. Complex conjugation on the second variable
fixes $2r$. The second factor is nonzero by the derivative adjunction
and strict positivity of the adjacent pair. Whenever the coefficient
is nonzero, the existing highest-vector projection puts $q$ in any
row-stable subspace containing $D_r(a,i)p$. Apply this to the inverse
image under the polynomial embedding of the first derivatives of the
starting compact type. Compact rotations give row stability. The
conjugate orientation replaces $x,y,i$ by the reversed negatives
of $y,x$ and the reversed index. Its parameter is $2(m+1)-r$.
Its coefficient changes sign, so the reverse inclusion also holds.

In the direct orientation take $d=\lfloor (m+1+\alpha)/2\rfloor$.
The barrier spectrum labels the type of $x$ by $X=2x+d$. A required
nonzero transition has $X_i\ne i$. If $4x_i+r-2i$ vanished then
$r=2(i-2x_i)$ would be even and $X_i=i$, a contradiction. Thus
every required nonzero transition is supplied in both directions.
On the wall the required coefficient is zero, which any nonzero
vector of the destination type realizes. When $r$ is odd we have
proved extra transitions. We only use the length upper bound and
make no assertion of sharpness. [Classification](../../CombUnipotent/Howe/ScalarSymChains.lean), the scalar types and
the two transitions give the barrier spectrum, hence the chain bound.
The reciprocal follows on the same plane as before.

### The two compact group pictures in integral degree

The plane has dimension $m$. Indeed twice its dimension is the
ambient dimension $2m$. Suppose the input is C or metaplectic with
$m=2n+1$, or $D^*$ with $m=2n>0$. Call the second case quaternionic.
The quaternionic row has even $m$ by validity of the ambient $C^*$
signature. The ordinary rows have trivial inducing character by their
power equation. In either case the normalized scalar is exactly
$|\det|^n$, by the actual exponents and the real character computation.

Use the in-plane orthonormal Witt basis with the standard paired
matrix of size $2n+1$ or $2n$, respectively. It exists because the
grading sign is positive and the form sign is positive in the ordinary
case and negative in the quaternionic case. The matrix group
coordinate $Z$ parametrizes the compact quotient. The absolute
determinant character is $1$ on the compact stabilizer. Therefore
evaluation in this coordinate is single-valued for the given scalar
section.

In the ordinary case the compact character $\chi$ is the determinant
of the ambient action. It equals $\det Z$, so continuity follows from
continuity of $Z$. The grading involution is central on the compact
subgroup, changes $Z$ to $-Z$ and has determinant $(-1)^m=-1$ by
the negative grade. Hence the projection by $(1+\chi)/2$ and the
interchange by the grading involution split the two components.
Membership in the primary component is exactly vanishing off
$\chi=1$, since $\chi^2=1$. In the quaternionic case take $\chi=1$,
the identity projection and zero interchange. This also proves the
support condition and there is just one component.

The compact directions on the original section come from the phase
cover, continuity of the inducing character and the normalized scalar.
They provide the multiplication operators and a smooth local
description of evaluation in $Z$. The balanced frame in the same
basis lifts the real noncompact directions. The normalized evaluation
and local smoothness differentiate these directions on every section.
The interchange in the ordinary case gives the required sign of the
derivatives. The zero interchange gives it in the quaternionic case.

Use [the local calculation](../../CombUnipotent/Howe/ScalarGraphLocal.lean)
on the primary component of the compact quotient.
The classification by products of principal minors now applies by
generation of the standard matrix group. The rank in this argument
is the positive size of the matrix, so the ordinary case $m=1$
is included even though the label has length zero. The support
condition and the determinant formula identify both sides of the
compact action. The classification gives occurrence and exhaustion.
The principal word in a paired basis gives the highest vector with
the required weight, including the scalar component factor. The
two-sided multiplicity argument therefore gives the Peter–Weyl
description for the columns of these actual operators. The existing
Casimir transition calculation lowers every nonconstant label.
A strict step must add a new line from the set of characters
$\{1,\chi\}$. Thus the bound is two in the ordinary case and one in
the quaternionic case. Passing to reciprocal sections uses the same
pairing as before. This argument leaves even positive $m$ in the
ordinary case separate.

The [combined theorem](../../CombUnipotent/Howe/ScalarGraphChains.lean)
requires only that a nonzero common grade be odd if the input is C
or metaplectic. It imposes no parity condition on any other row.

### Even positive rank on an ordinary orthogonal target

Let $s=C,M$ and $m>0$ be even. Here the compact graph $Z$ takes values
in the real orthogonal group $O(m)$. To construct [the frame](../../CombUnipotent/Howe/ScalarEvenFrame.lean),
equip the auxiliary space with twice the standard bilinear dot product,
coordinate conjugation and the positive grading. The adapted compact
space of the chosen plane has the same signs and grading signature
$(m,0)$. Transport by the classifying isometry. Projection onto the two
grades cancels the factor of two. In the resulting frame the form adjoint
is transpose. The graph relation and unitarity identify transpose with
conjugate transpose on $Z$, so all its entries are real. The normalized section character is $|\det|^{(m-1)/2}$ in the
ordinary rows. The compact stabilizer acts trivially. The compact
picture contains a section with constant value one. We prove that
this section generates every polynomial in the entries of $Z$ inside
any closed invariant subspace containing it.

For a real elementary matrix $Y=e_{ij}$ use the noncompact infinitesimal
transformation with off-diagonal blocks $Y$ and $Y^t$. The Witt
identities show that it is skew for the split form and commutes with
the real structure. Lift [its exponential](../../CombUnipotent/Howe/ScalarEvenPath.lean) through the given cover.
For right translation of sections the moving upper and lower blocks
have initial values $Z,I$ and derivatives $-Y,-Y^tZ$. This follows by
applying the inverse exponential to the columns of the inducing plane
at a fixed compact element and normalizing by the initial lower block.
Their quotient has derivative $-Y+ZY^tZ$. The determinant norm of the
lower block has derivative $-Z_{ij}$ by the real part of the trace.
The inverse parabolic action is a common right factor in the two blocks,
and the initial and final compact lower blocks have determinant norm one.
Thus [the translating factor](../../CombUnipotent/Howe/ScalarEvenMove.lean)
is the inverse determinant norm of the moving lower block to the power
$(m-1)/2$. Its derivative is $(m-1)Z_{ij}/2$.

Let $M$ be a closed invariant subspace. If the compact picture of $M$
contains the word $P=\prod_{t=1}^{\ell} Z_{a_tb_t}$, then it contains

$$
(m-1) Z_{ij}P
 +2\sum_t Z_{a_t j} Z_{i b_t}\prod_{u\ne t} Z_{a_ub_u}
 -2\sum_t \delta_{a_t i}\delta_{b_t j}\prod_{u\ne t} Z_{a_ub_u}.
$$

This is twice the [word derivative](../../CombUnipotent/Howe/ScalarEvenRule.lean), evaluated pointwise.
Smoothness gives a derivative in the section space and closed invariance
puts it in $M$. No closure of the embedded space in the uniform norm is
used. Induct on the word length, starting at the constant section.
The last sum is already in the image by induction. For every word of
length $\ell+1$ take the first letter as $ij$ and the tail as $P$. Each
summand of degree $\ell+1$ interchanges the column of the first letter
with that of a tail letter. In the quotient by the compact picture of
$M$ the vector of all length $\ell+1$ words is killed by the integer matrix

$$
(m-1)I+2\sum_t P_{0t},
$$

where $P_{0t}$ is the matrix for this interchange on the finite set of
words. The entire matrix reduces to the identity modulo two. Its
integer determinant is therefore odd. Testing against linear functionals
on the quotient gives a [scalar system](../../CombUnipotent/Howe/ScalarEvenSystem.lean)
with zero kernel. Linear functionals separate points of the quotient. Consequently every length $\ell+1$ word belongs to the image.
This argument allows arbitrary relations among the coordinate words.

Let $A$ be the complex algebra generated by the coordinates $Z_{ij}$.
The span of the words is a unital algebra by taking products on disjoint
unions. It contains all the generators, hence equals $A$. In the
[formal induction](../../CombUnipotent/Howe/ScalarEvenWords.lean)
one fixes the ambient index set and inducts on the active subset $U$.
Removing $i\in U$ leaves a proper subset and removing one further
letter leaves a smaller one. This keeps the finite set of assignments
fixed through every permutation. No independence of the words is needed.

The continuous test $z=\sum_{ij}|Z_{ij}-\delta_{ij}|^2$ belongs to $A$
as does its complex conjugate, because $Z$ is real. Its zero set is precisely
the fibre of $Z(1)$. The determinant norm and the section character are one
on the compact stabilizer, so every section has constant value on that fibre.
If its compact evaluation pairs to zero with $A$ under integration on $K$,
[the compact fibre argument](../../CombUnipotent/Howe/ScalarEvenFibre.lean) applied to $z$ gives zero at the identity. For an
invariant subspace orthogonal to $A$ one can apply this to every translate.
Each vector then vanishes everywhere by compact evaluation.

The character is one before normalization and is its own reciprocal. The
bilinear integral pairing on the two copies of this realization gives the
[closed invariant annihilator](../../CombUnipotent/Howe/ScalarEvenCyclic.lean) of any closed invariant subspace. The compact
source separation theorem separates any point outside a closed invariant
subspace by a vector of this annihilator. In particular an invariant
subspace containing the constant has zero annihilator by the preceding
paragraph and hence is the whole space.

Finally suppose a closed invariant subspace is proper. Each compact
average of a vector in it belongs to the subspace by the weak integral
identity against continuous functionals on the quotient. This average
has constant value equal to the integral of the vector's compact picture.
A nonzero such value would imply that the subspace contains the constant
one, and therefore is the whole space. All its averages vanish. The unit
belongs to the annihilator, which by cyclicity is the whole space.
Nondegeneracy forces the original subspace to be zero. Every strict
chain therefore has length at most one.

Combining the two ranges gives [the chain conditions](../../CombUnipotent/Howe/ScalarEvenChains.lean)
on every plane of the scalar constructor, including zero ambient
dimension and both choices of inducing character. This completes the
scalar generators. It does not supply finite length for the full
category in [#437](https://github.com/jiajunma/unipotentrepn/issues/437) or
the character hypotheses in [#37](https://github.com/jiajunma/unipotentrepn/issues/37).

## Arbitrary order on a fixed local test

For [#117](https://github.com/jiajunma/unipotentrepn/issues/117)
the [ordered Taylor expansion](../../CombUnipotent/Howe/TaylorWord.lean)
uses total degree and preserves the order of the lifted directions.
The [scalar cancellations](../../CombUnipotent/Howe/TaylorMoments.lean)
test each monomial, with repeated indices allowed. The
[compact kernels](../../CombUnipotent/Howe/TaylorExistence.lean)
are successive linear combinations of a mass-one bump and its
normalized dilates. The [estimate on native covers](../../CombUnipotent/Howe/TaylorNative.lean)
holds for arbitrary smooth moderate representations and output seminorms.
For each positive order one input seminorm controls all the kernels,
with their absolute mass and support radius explicit. The kernel can
be chosen before the representation. This single-window estimate
complements the iterated error used for dyadic absorption in #120.

## The combined list for the integral argument

The [comparison of categories](../../CombUnipotent/Howe/ChartLength.lean)
transports the actual finite composition series through each valid
chart. Together with the [weak tests](../../CombUnipotent/Howe/ChartCategory.lean)
this accounts for both uses of the native category. An arbitrary atlas
may still have categories at indices outside the parameter range.

For [#19](https://github.com/jiajunma/unipotentrepn/issues/19)
the [combined criterion](../../CombUnipotent/Howe/Combined.lean)
gives the joint assertion at every listed row. Membership
of a full lift supplies the witnesses for its history. The tower
already has composition series at each valid signature. The [row calculation](../../CombUnipotent/Howe/CenterAtStage.lean)
proves equality of central actions and the spectral formula on this
list from the normalized coordinates. There is no registered
Przebinda field.
All other fields retain their original scope.
The [application at a good parameter](../../CombUnipotent/Howe/CombinedApplication.lean)
has the original conclusion under these reduced inputs, the catalog
identification, the given wall, Lie models and cycles. No condition
on categories outside the domain is used in this reduction.

## The full central ideal on the defining space

Fix a classical group \(S\) of complex defining dimension \(n\).
The nondegenerate bilinear form on its defining space has the parity
of the matrix Gram form by the signature conditions. Its dimension
is \(n\), so the bilinear identification theorem gives a basis
\(b:\mathbb C^n\to V\) respecting both forms. The construction
also applies in dimension zero. If \(F=b^{-1}Ab\), the skew
equation for \(F\) on \(x,y\) is precisely the skew equation for
\(A\) on \(bx,by\). Surjectivity gives both implications.
Conjugation preserves commutators. Its restriction therefore gives
the [Lie isomorphism](../../CombUnipotent/Theory/JAMSGroupLie.lean)
on the full spaces of infinitesimal isometries. The enveloping
functor takes it and its inverse to mutually inverse algebra maps.
On generators this is the [column map](../../CombUnipotent/Theory/JAMSGroupDuflo.lean).

For a real oscillator realization compose the [complexified chart](../../CombUnipotent/Howe/WeylRealCenter.lean)
with this map. The resulting [algebra isomorphism](../../CombUnipotent/Theory/GoodOscillatorMatrixModel.lean)
\(e:R\to U\) is fixed before the character. It restricts to
an isomorphism of centers. Given \(\chi\) on \(Z(R)\), use
\(\chi\circ e^{-1}\) on \(Z(U)\). The induced order isomorphism on
two-sided ideals takes proper ideals over the first kernel exactly
to proper ideals over the second, and preserves maximality. Matrix
uniqueness gives a unique preimage and, for any choice of a proof of
uniqueness on \(R\), the [same selected ideal](../../CombUnipotent/Theory/GoodOscillatorDuflo.lean).
The [catalog formula](../../CombUnipotent/Theory/GoodOscillatorChartDuflo.lean)
applies this to the character of each Cartan list of length
\(\lfloor n/2\rfloor\). This calculation concerns the full center.
Passage to the fixed center uses the two extensions and their
intersection.

## Lemma 10.7 on a whole smooth history

Fix an admissible painting, its two twists at each deletion and any
normalized oscillator choices. Use the full defining isometry group in
taking invariants. Let \(S\) be the target, \(A\) the preceding group,
\(n,m\) their complex defining dimensions, and
\(r=\lfloor n/2\rfloor,\ s=\lfloor m/2\rfloor\). If the rows are
\(x::\xi\) and \(\xi\), write \(\lambda(\xi)\) for the list
\(\frac12\operatorname{Neutral.values}(\xi)\). The assertion is an
operator identity on the whole smooth lift. For each invariant \(z\),
its derivative is multiplication by the ordinary Verma value at
\(\lambda(x::\xi)\), in **any** adapted basis of the target. The identity
continues to hold after an open quotient at any stage.

The [painting](../../CombUnipotent/Analysis/IntegralTenPaint.lean)
covers the ordinary extended diagrams and both starred constructors.
The [row recursion](../../CombUnipotent/Howe/SmoothRows.lean) uses
the sign twists of (3.16) on the input and output of the full lift.
Each deletion gives two valid signatures, so the fallback branch in the
[definition of a group](../../CombUnipotent/Howe/SmoothSignature.lean)
is never used. The [standard choice](../../CombUnipotent/Howe/SmoothTower.lean)
constructs the normalized pair at every such signature. The
[step formula](../../CombUnipotent/Howe/SmoothFormula.lean) compares
the selected representative with the Hausdorff quotient itself.
The [existence of an adapted basis](../../CombUnipotent/Theory/JAMSAdaptedExistence.lean)
also holds in dimension zero.

1. The [dimension identities](../../CombUnipotent/Analysis/IntegralTenRanks.lean)
   of a deletion imply \(s\le r\). Put
   \(t_i=(x-1-2i)/2\) for \(0\le i<r-s\). On the orthogonal side this
   is \(n/2-(s+1+i)\), with the half taken in \(\mathbb C\). On the
   symplectic side it is \((n-m)/2-i\). The row deletion formula gives
   \(\lambda(x::\xi)\) up to permutation by adjoining these entries to
   \(\lambda(\xi)\). In particular a possible zero entry is retained.
   For equal ranks the appended list is empty.
2. Choose an adapted basis separately on each group. The
   [matrix characters](../../CombUnipotent/Howe/HarishCharacter.lean)
   are obtained by taking the highest coefficient and its opposite.
   The two triangular identities evaluate the relevant central operators
   on the joint coefficient. The signed permutation calculation uses
   the additional orthogonal isometry in even dimension, so these values
   on invariants depend only on the multiset of squares. Separation by
   all highest coefficients identifies the included central elements.
   Conjugating the skew maps transports the two projections, the fixed
   subalgebra and the values. Consequently the
   [native charts](../../CombUnipotent/Howe/HarishNative.lean)
   can be chosen before choosing a history and the final basis is free.
3. The [equality of the invariant images](../../CombUnipotent/Howe/WeylActualImages.lean)
   gives \(z'\) on \(A\) with the same oscillator operator as \(z\).
   Apply the [simultaneous triangular tests](../../CombUnipotent/Howe/JointActual.lean)
   to that equality. They give
   \(\chi^A_u(z')=\chi^S_{u\mathbin{+\!\!+}t}(z)\) on the translated
   partition grid. In the symplectic calculation the padding is reversed
   and negated, which preserves the multiset of squares. On every
   successive coordinate the evaluations are polynomial. Interpolation
   along the unbounded first entry and then induction on the remaining
   partition therefore give the identity for every \(u\in\mathbb C^s\).
   At \(s=0\) this uses the single empty list. This argument identifies
   the scalar for every operator match without choosing an inverse to a
   possibly redundant indexing of the center.
4. Write \(B(v,w)\) for the class of the pure tensor of a preceding
   vector and a Schwartz vector. Differentiating the balancing relation
   gives \(B(v,d\omega_A(z')w)=B(d\pi(\iota z')v,w)\), with \(\iota\)
   the principal antiautomorphism. It acts on parameters by negation
   and hence fixes the included invariant by separation. Both characters
   used for twisting have square one and restrict trivially to each
   additive one-parameter group, by evaluating at half the argument.
   The [tensor calculation](../../CombUnipotent/Analysis/IntegralTenTensor.lean)
   and the preceding step now give
   \[
     d\Theta(z)B(v,w)
       =B(v,d\omega_A(z')w)
       =\chi^A_{\lambda(\xi)}(z')B(v,w)
       =\chi^S_{\lambda(x::\xi)}(z)B(v,w).
   \]
   The first equality uses the target differential and the oscillator
   identity. Passage from the dense tensors to the full quotient uses
   the [Baire space argument](../../CombUnipotent/Analysis/IntegralTenScalar.lean)
   for the matched weak derivatives on the quotient. The
   [comparison map](../../CombUnipotent/Howe/CenterStep.lean) puts this
   calculation on the specified row including its output twist.
5. Start with the scalar action on the empty history. At each stage
   the intertwining surjection pushes the operator identity to its
   quotient, so the same induction works for all iterated quotients.
   The [defining paths](../../CombUnipotent/Howe/HarishDerived.lean)
   identify the resulting action with the original differential on
   generators, hence on the enveloping algebra. Subtracting the scalar
   from an invariant gives an element of the invariant kernel, and a
   kernel element occurs by taking the scalar zero. This gives the
   [paper character and kernel inclusion](../../CombUnipotent/Howe/HarishLift.lean)
   and the [exact projection equations](../../CombUnipotent/Howe/HarishEquations.lean).
   The argument never divides by a vector or by the output dimension.

6. To pass from the chosen action to the [statement on the
   isomorphism class](../../CombUnipotent/Howe/HarishPaper.lean), first
   fix the standard choices. Take an adapted basis and the derivative
   of the smooth row. Its [tests on all defining
   paths](../../CombUnipotent/Theory/JAMSNativeDerivedLaws.lean)
   and uniqueness give existence and uniqueness of the algebra map
   in these coordinates. Step 5 gives its scalar values. Now take any
   normalized choices, any adapted basis and an equivariant topological
   isomorphism to \(X\). Composing the identity quotient with that
   isomorphism gives an open quotient. Its induced differential agrees
   with every full-path differential of \(X\) by the same uniqueness.
   Applying step 5 to this quotient gives
   \(d_X(z)=\chi_{\lambda}(z)\operatorname{id}_X\) on the invariant
   algebra. If \(X\ne0\), apply a vanishing operator \(d_X(z)\) to a
   fixed nonzero vector. Faithfulness of scalar multiplication gives
   \(\chi_{\lambda}(z)=0\). This proves equality of the invariant
   kernels in that case. For \(X=0\) every operator vanishes, while
   the character still takes the unit to one. The operator statement
   of 10.7 holds in both cases.

For the catalog version, the [row coordinates](../../CombUnipotent/Howe/CenterAtStage.lean)
record the two individual charts and vacuum normalization. They give
transfer on every compatible frame. The
[calculation for a stage](../../CombUnipotent/Howe/CenterStageCharacter.lean)
takes only those coordinates and the input scalar identity. In the
[integral application](../../CombUnipotent/Howe/CenterApplication.lean)
the catalog, the wall, the cycle data and the other local inputs must
still be supplied. The scalar identity on a zero output does not imply
occurrence. Passage to the greatest stable ideal and detection of a top
cycle use the separate arguments below.

## Spectral comparison in Lemma 10.7

The [triangular projection](../../CombUnipotent/Howe/CenterFunctional.lean)
is polynomial on polynomial curves of parameters. Interpolation on
[translated partitions](../../CombUnipotent/Howe/CenterGrid.lean)
therefore applies to the center. The
[tail](../../CombUnipotent/Howe/CenterTails.lean) on the longer
symplectic side is reversed and negated before squaring. This works
with a zero coordinate or an empty tail. The argument in even
orthogonal dimension uses the full group.

For each partition the [test](../../CombUnipotent/Howe/CenterTests.lean)
is one functional with both triangular restrictions. This gives
[the spectral implication](../../CombUnipotent/Howe/CenterSpectral.lean)
for every matching pair. The converse needs existence of the
operator match. Faithfulness concerns included elements, since
labels for the center may repeat. The [transpose and character](../../CombUnipotent/Howe/CenterRows.lean)
use the original source directions. The [model comparison](../../CombUnipotent/Howe/CenterBridge.lean)
uses weak derivatives on those same curves.

Apply [registered_transfer](../../CombUnipotent/Howe/CenterRegistry.lean)
with `L` equal to `combinedList b a t h c` in
[the integral criterion](../../CombUnipotent/Howe/Combined.lean).
Both tests then concern that exact set of histories. The stage
ideal is the pullback of the full central ideal at its character. The smooth atlas supplies
the real oscillator comparison.
The uniform implication takes no instance on the list.
In rank zero [the scalar center](../../CombUnipotent/Howe/CenterConstant.lean)
is the full invariant center.

The [invariant operator comparison](../../CombUnipotent/Howe/WeylActualImages.lean)
and the [joint tests](../../CombUnipotent/Howe/JointActual.lean) use the actual
Schwartz pair. The choice of a single-group chart matters. A triangular
decomposition alone does not identify the standard coordinates.

## From the invariant center to the smooth tower

The [two weak derivatives](../../CombUnipotent/Howe/CenterNative.lean)
use exactly the normalized pair and the finite charts on its two
covers. The [one-step argument](../../CombUnipotent/Howe/CenterStep.lean)
handles both signs. The predicate
[AlongCenters](../../CombUnipotent/Howe/CenterSeries.lean) requires
triangular realizations, simultaneous coefficients and image
containment along the deletions of one painting. The
[native history](../../CombUnipotent/Howe/HarishNative.lean) constructs
them for each adapted final basis. All choices of the full tower and all its
[open quotients](../../CombUnipotent/Howe/CenterQuotient.lean)
then have the indicated character, even if zero.

The [singleton argument](../../CombUnipotent/Howe/CenterSingleton.lean)
uses the actual map onto a maximal layer. If every simple factor is
detected then any nonzero full object with a singleton cycle bound
is simple. For the [integral projection](../../CombUnipotent/Howe/CenterPoint.lean)
the sole additional test is nonvanishing of its target. The two
primitive ideal hypotheses of Lemma 10.8 and the above character
supply [detection](../../CombUnipotent/Howe/CenterBound.lean).
The hypotheses in the primitive ideal argument remain explicit.

All [quaternionic markings](../../CombUnipotent/Howe/CenterStar.lean)
are singletons. At [height two](../../CombUnipotent/Howe/CenterTwo.lean)
the phase calculation supplies nonvanishing in type D*, balanced D
and type M with unequal lengths and the indicated adjacent signs.
In these ranges the separate lower bound from #368 is unnecessary
for this deduction. The open detection problem still prevents
an unconditional identification.

## Testing the integral projection

The [scalar tests](../../CombUnipotent/Howe/ProjectionTests.lean) and
[quotient comparison](../../CombUnipotent/Howe/ProjectionReading.lean)
of #316 apply to the same Haar measure and normalized pair. The
[weight test](../../CombUnipotent/Howe/ProjectionWeight.lean) uses
strict positivity on nonzero effective cycles. The
[coefficient test](../../CombUnipotent/Howe/ProjectionCoefficient.lean)
needs a nonzero integral, and the
[point test](../../CombUnipotent/Howe/ProjectionConclusion.lean)
gives the radical equality with the stated character and primitive
ideal inputs. It also gives the metric and the precise projection
under the hypotheses on the source. See the
[proof credits](howe_authors.tsv) for the four translations in THBC.

The [height-two head](../../CombUnipotent/Howe/ProjectionOccupied.lean)
is proved for D*, balanced D and M with unequal lengths and matching
adjacent signs. The [two margins and application](../../CombUnipotent/Howe/ProjectionTwo.lean)
separate convergence from the remaining algebraic hypotheses.
In general #368 still has to supply the lower cycle test, #173 the
character and #386 the central growth estimate.

## Phased ambient diagrams

For [#374](https://github.com/jiajunma/unipotentrepn/issues/374),
[the two ambient assertions](../../CombUnipotent/Howe/Ambient.lean)
use every phased diagram in the definition of the generated category.
The comparison is the identity on the original oscillator space.
Projection of the second operator to the matrix source accounts for
the covering kernel. The filtration and the bilinear graph require no
choice of an auxiliary test problem. The character argument for closed
images still uses independence, and the general generated-category
argument requires smooth finite length. The proof on one flag uses
scalar length bounds and does not require this general length input.

## Detecting the kernel by a dimension lower bound

For [#386](https://github.com/jiajunma/unipotentrepn/issues/386),
[the dimension test](../../CombUnipotent/Howe/ProjectionBoundary.lean)
uses the strict boundary inequality on one good filtration. The
[graded comparison](../../CombUnipotent/Howe/ProjectionPBW.lean) carries
the growth bound to the same support. The hypothesis
[quotientLower](../../CombUnipotent/Howe/ProjectionLower.lean)
concerns every proper two-sided ideal containing the given equations,
including ideals that have no additional stability.

The [generator comparison](../../CombUnipotent/Howe/ProjectionGenerators.lean)
and [enveloping comparison](../../CombUnipotent/Howe/ProjectionEnvelope.lean)
transport the scalar equations. Given a realization for the full row
on the target sheet, [closed layers](../../CombUnipotent/Howe/ProjectionLayers.lean)
inherit realizations of finite length. The
[application](../../CombUnipotent/Howe/ProjectionKernelTest.lean)
tests the same projection as #316. The
[two-row application](../../CombUnipotent/Howe/ProjectionTwoLower.lean)
uses the known singleton and nonvanishing results in the three specified ranges.

Still open are the realization on the full row (#348, #379, #394),
the actual centers along the history (#173), the lower bound (#386)
and the general integral coefficient tests (#368). The kernel argument
does not prove the stable maximal ideal assertion of Lemma 10.8.

## The full invariant images on the Schwartz space

The [Weyl filtration](../../CombUnipotent/Howe/WeylWords.lean) and
[comparison](../../CombUnipotent/Howe/WeylComparison.lean) for
[#324](https://github.com/jiajunma/unipotentrepn/issues/324) use
iterated commutators. For the two positive compact real forms,
[the fixed algebras](../../CombUnipotent/Howe/WeylActions.lean)
come from opposite multiplication on the rectangular space.

This gives a second proof of the image equality in
[O1–O3](ac/oscillator.md). [The two enveloping maps](../../CombUnipotent/Howe/WeylEnvelopes.lean)
use the original Fock normalization. The [full groups act](../../CombUnipotent/Howe/WeylNatural.lean)
on the generated algebra. The [polynomial orbit](../../CombUnipotent/Howe/WeylRegular.lean)
of a common preimage can be [averaged](../../CombUnipotent/Howe/WeylAveraging.lean)
within the same PBW degree. This keeps both orthogonal components.

The [intersection theorem](../../CombUnipotent/Howe/WeylIntersection.lean)
and [its Schwartz instance](../../CombUnipotent/Howe/WeylSchwartz.lean)
compare the quadratic images before any quotient. [The real actions](../../CombUnipotent/Howe/WeylActual.lean)
agree on every Schwartz vector by [the compact derivative](../../CombUnipotent/Howe/WeylVacuumMotion.lean),
density, and the noncompact basis calculation. The [chart isomorphism](../../CombUnipotent/Howe/WeylChartEquiv.lean)
pulls both full complex invariant centers back to the actual real presentations.

[Every registered history](../../CombUnipotent/Howe/WeylHistory.lean) has
both fixed vacuum lines. The six catalog specializations
and the [row-frame proof](../../CombUnipotent/Howe/WeylFrame.lean)
use the algebra coordinates at their stages. The
[comparison of pullbacks](../../CombUnipotent/Theory/DufloPullback.lean)
preserves the ideal for each character and each of its extensions. [The common image](../../CombUnipotent/Howe/WeylCatalog.lean)
on the actual row operators uses no spectral input. To get the indexed
lifts, compare the single-group center indices with [the full isometry
test](../../CombUnipotent/Howe/WeylCenterTest.lean). The general full
center interface permits an unspecified set of extra automorphisms.

For #327 the [flag polynomials](../../CombUnipotent/Howe/JointFlagWeight.lean)
give a normalized [common coefficient](../../CombUnipotent/Howe/JointBlockTest.lean)
under explicit [matrix conditions](../../CombUnipotent/Howe/JointTriangular.lean).
The [operator calculation](../../CombUnipotent/Howe/JointNormal.lean)
keeps the half trace, including on the constant vector.
[Changing models](../../CombUnipotent/Howe/JointChangeModel.lean)
preserves both restrictions. The [adapted bases](../../CombUnipotent/Howe/JointAdapted.lean)
use the antidiagonal forms of (2.1). [Normalization](../../CombUnipotent/Howe/JointNormalization.lean)
specifies the upper matrix pieces, diagonal coordinates and shifts
for one group. [Both orders](../../CombUnipotent/Howe/JointActual.lean)
give the required coefficients and [the actual row frame](../../CombUnipotent/Howe/JointFrame.lean)
uses the two given differential actions. This proves the
[history tests](../../CombUnipotent/Howe/JointHistory.lean) under the
matrix convention. For [#466](https://github.com/jiajunma/unipotentrepn/issues/466),
[separation on the entire center](../../CombUnipotent/Howe/CenterNorm.lean)
uses multiplication by the diagram conjugate and PBW cancellation.
[Cayley arcs](../../CombUnipotent/Howe/CenterArc.lean) and the
[middle exchange](../../CombUnipotent/Howe/CenterReflect.lean)
give the action of all components. On the line with last parameter t
and the remaining entries one, [the Pfaffian test](../../CombUnipotent/Howe/CenterLast.lean)
has square t². A polynomial with this square is odd. This detects the
other orthogonal component even in the plane.

[The indexed comparison](../../CombUnipotent/Howe/CenterSignatures.lean)
therefore applies on all six signatures. [Both actual actions](../../CombUnipotent/Howe/CenterRealTransfer.lean)
give the parameter criterion of [#173](https://github.com/jiajunma/unipotentrepn/issues/173),
including the source transpose. [The history theorem](../../CombUnipotent/Howe/CenterNormalized.lean)
uses the exact deletion inequality.

[The group catalog](../../CombUnipotent/Theory/GoodOscillatorCatalog.lean)
retains the general single-group realization `AtGroup`.
Its `MatrixModel` specifies the triangular subspaces, the
diagonal coordinates and the half sum of the positive roots of
that group. A triangular decomposition in arbitrary coordinates
would leave the parameter convention undetermined. In particular
the catalog has no reference to the action of one center in the
oscillator of another group.

For [one theta step](../../CombUnipotent/Howe/CenterAtStage.lean) use
the two single-group presentations with their actual isometry
actions and the standard vacuum lines. Every compatible frame has
the prescribed transfer. [Lemma 10.7](../../CombUnipotent/Howe/CenterStageCharacter.lean)
constructs both infinitesimal actions and proves the character of
the whole step including both signs. It allows the zero representation.
[The painted stages](../../CombUnipotent/Theory/GoodIntegralActualBase.lean)
have the two presentations by the indexed comparison. The selected
doubled family gives the vacuum lines on that same oscillator.

[The integral application](../../CombUnipotent/Howe/CenterApplication.lean)
still requires the smooth atlas, the catalog with matrix normalization,
wall and cycle data and other registered assumptions. The class has
no transfer projection. The full-lift list indexes the histories
and keeps the assigned oscillator in the recursion. The [native tower](https://github.com/jiajunma/unipotentrepn/issues/491)
uses predetermined covers at each signature.

### Transport to the native tower

For two adapted bases the [change of space](../../CombUnipotent/Howe/CenterSpaceChange.lean)
preserves every matrix entry. [Conjugation](../../CombUnipotent/Howe/CenterAlgebraChange.lean)
on the full isometry groups in both directions identifies the invariants.
The [two triangular evaluations](../../CombUnipotent/Howe/CenterTriangleTransport.lean)
pull back along the inverse algebra map. Their diagonal weights
use the [same two blocks](../../CombUnipotent/Howe/CenterMatrixTransport.lean)
and the same shifts. The real groups may have different presentations.
[The signature comparison](../../CombUnipotent/Howe/CenterChartCatalog.lean)
keeps each center index and its entire value function. This uses the
[adapted basis of the standard group](../../CombUnipotent/Theory/JAMSAdaptedExistence.lean).

[The induction](../../CombUnipotent/Howe/CenterTower.lean) now proves
the central character for every full row, its open quotients and the
iterated rows. In [catalog coordinates](../../CombUnipotent/Howe/CenterIndexedHistory.lean)
these are the original half-neutral scalars acting through the
chosen algebra isomorphism. The argument applies to zero output.
The [matrix construction](../../CombUnipotent/Howe/HarishNative.lean)
below supplies those single-group models for the native tower.

[The realization of the full row](../../CombUnipotent/Howe/CenterNativeProjection.lean)
uses the unique compact-finite action of [#348](https://github.com/jiajunma/unipotentrepn/issues/348).
Thus [the same projection as in 10.9](../../CombUnipotent/Howe/CenterIndexedProjection.lean)
requires the PBW lower bound at the terminal catalog equations and the
geometric point test. For two rows in type D*, balanced D and the
specified adjacent metaplectic range the point theorem applies directly.
The lower bound of [#386](https://github.com/jiajunma/unipotentrepn/issues/386)
remains a hypothesis in all three cases.

### Separation of central elements

For [#529](https://github.com/jiajunma/unipotentrepn/issues/529) use
the [ordinary highest coefficient](../../CombUnipotent/Annihilator/HighestCoefficient.lean)
at every complex weight. To prove injectivity, [take its leading term](../../CombUnipotent/Howe/SymbolCartan.lean)
on each Cartan line. [The regular tangent calculation](../../CombUnipotent/Howe/SymbolRegular.lean)
and [interpolation](../../CombUnipotent/Howe/SymbolInterpolation.lean)
give every linear form to the required power. Recover ordered words by
[polarization](../../CombUnipotent/Howe/SymbolPolarization.lean).
[The resulting separation theorem](../../CombUnipotent/Howe/SymbolSeparation.lean)
applies to the ordinary center before taking component invariants.
[Issue #536](https://github.com/jiajunma/unipotentrepn/issues/536)
concerns the signed spectral coordinates on the invariant center.

## Opposite projections for one classical group

For [#536](https://github.com/jiajunma/unipotentrepn/issues/536)
the [Cartan probes](../../CombUnipotent/Howe/SignedCartan.lean)
read every complex weight. A trace pairing gives the actual
[coroot entries](../../CombUnipotent/Howe/SignedCoroot.lean).
The exchange of the two middle basis vectors
[transports the highest weight relations](../../CombUnipotent/Howe/SignedOuter.lean)
even for the two-dimensional orthogonal form. Thus the
[full invariant evaluations](../../CombUnipotent/Howe/SignedSquares.lean)
at arbitrary complex parameters descend to multisets of squares.

For [#548](https://github.com/jiajunma/unipotentrepn/issues/548)
the [highest coefficient](../../CombUnipotent/Howe/HarishLeft.lean)
also has the left Cartan and lower multiplication formulas.
Conjugating by the Gram matrix gives the
[opposite evaluation](../../CombUnipotent/Howe/HarishEvaluations.lean).
[Both formulas](../../CombUnipotent/Howe/HarishCharacter.lean)
hold with the first orthogonal half and the second symplectic half.
These are statements on the matrix enveloping algebra.

## The invariant kernel on the full smooth tower

[Column coordinates](../../CombUnipotent/Howe/HarishColumns.lean)
identify skew maps and transport [every complex isometry](../../CombUnipotent/Howe/HarishGroup.lean).
This gives the [standard charts and character](../../CombUnipotent/Howe/HarishNative.lean)
of [#548](https://github.com/jiajunma/unipotentrepn/issues/548) for
the native real groups. The last basis is arbitrary.

For [#563](https://github.com/jiajunma/unipotentrepn/issues/563)
the [weak derivative test](../../CombUnipotent/Howe/HarishDerived.lean)
uses every defining path on the original representation. The
[half-neutral evaluation](../../CombUnipotent/Howe/HarishNeutral.lean)
and [annihilation statement](../../CombUnipotent/Howe/HarishLift.lean)
therefore use the differential of the paper. They hold on zero
outputs too. They concern the invariant central kernel.
For the greatest stable two-sided ideal see the dimension argument below.

The [projection equations](../../CombUnipotent/Howe/HarishEquations.lean)
are precisely its inverse image in the enveloping algebra of skew maps.
The [projection and metric theorems](../../CombUnipotent/Howe/HarishProjection.lean)
still need the lower bound of [#386](https://github.com/jiajunma/unipotentrepn/issues/386).
For a general step they also use the marked point test of
[#368](https://github.com/jiajunma/unipotentrepn/issues/368).

## From the invariant kernel to the stable ideal

For [#575](https://github.com/jiajunma/unipotentrepn/issues/575)
[intersection with all isometric translates](../../CombUnipotent/Howe/CoreDimension.lean)
preserves PBW variety dimension. The [minimum dimension](../../CombUnipotent/Howe/CoreIntrinsic.lean)
over all proper quotients at the invariant character is attained by the
greatest stable ideal of (2.1). Thus a single inequality suffices for
the [projection theorem](../../CombUnipotent/Howe/CoreProjection.lean).

For [#583](https://github.com/jiajunma/unipotentrepn/issues/583)
the [annihilator on compact-finite vectors](../../CombUnipotent/Howe/CoreFibre.lean)
is the original smooth annihilator. The graded support gives its
[upper dimension bound](../../CombUnipotent/Howe/CoreSupport.lean).
Under the single lower estimate, every prime above this annihilator
is maximal. The [finite intersection argument](../../CombUnipotent/Howe/CoreMaximal.lean)
then yields a [vanishing power](../../CombUnipotent/Howe/CorePower.lean).
[Covariance](../../CombUnipotent/Howe/CoreMotion.lean) lets us remove
the power on a topologically simple action.

The [conditional Lemma 10.8](../../CombUnipotent/Howe/CoreLemma.lean)
and [tower applications](../../CombUnipotent/Howe/CoreLifts.lean)
use the given marked cycle bound. On a nonempty smooth lift or a
quotient the upper estimate supplies that bound. The lower dimension
calculation in [#386](https://github.com/jiajunma/unipotentrepn/issues/386)
and the general recovery of all marked points in
[#368](https://github.com/jiajunma/unipotentrepn/issues/368) remain open.

## The actual packet on a smooth quotient

For [#606](https://github.com/jiajunma/unipotentrepn/issues/606)
[the original action](../../CombUnipotent/Howe/PacketAction.lean)
is used in all clauses of
[the packet predicate](../../CombUnipotent/Theory/JAMSPacket.lean).
The central kernel, smoothness and the genuine condition pass to each
simple open quotient. Membership follows under the dimension bound.
For [the zero orbit](../../CombUnipotent/Howe/PacketZero.lean)
the inequality and the full conclusion are unconditional. The first
metaplectic row has a different orbit, treated in
[#608](https://github.com/jiajunma/unipotentrepn/issues/608).
The converse, accounting for all special representations, remains in
[#322](https://github.com/jiajunma/unipotentrepn/issues/322).

## The first metaplectic ideal

For [#608](https://github.com/jiajunma/unipotentrepn/issues/608) an
[even product of Weyl operators](../../CombUnipotent/Howe/EvenSandwich.lean)
lets [successive pairs of commutators](../../CombUnipotent/Howe/EvenSimple.lean)
stay in the given ideal. This proves [maximality for a line](../../CombUnipotent/Howe/EvenLine.lean).
The [operator comparison](../../CombUnipotent/Howe/EvenQuotient.lean)
works at every nonempty smooth step with both character twists.
It gives [the exact ideal](../../CombUnipotent/Howe/EvenIdeal.lean)
when the source has dimension one.

[One marked point](../../CombUnipotent/Howe/PacketSupport.lean)
in a module killed by the stable ideal detects its whole stratum.
The resulting [one-row packet theorem](../../CombUnipotent/Howe/PacketFirst.lean)
uses the independent cycle calculation [#361](https://github.com/jiajunma/unipotentrepn/issues/361).
The general estimate of [#386](https://github.com/jiajunma/unipotentrepn/issues/386)
remains open. The one-row calculation supplies both special membership
and unitarity for the constructed rows. Exhaustion remains separate.

## The normalized central trace

[Z1](ac/trace.md#z1-central-projection-and-the-correct-ideal)
of [#382](https://github.com/jiajunma/unipotentrepn/issues/382)
is proved in [#617](https://github.com/jiajunma/unipotentrepn/issues/617).
The [projection](../../CombUnipotent/Howe/CentralPieces.lean)
preserves ideals and every PBW step. The [trace](../../CombUnipotent/Howe/CentralFunctional.lean)
extends the full character uniquely among cyclic functionals.
The [pairing radical](../../CombUnipotent/Howe/CentralRadical.lean)
is the maximal ideal. Its [full-group core](../../CombUnipotent/Howe/CentralStable.lean)
gives the greatest stable ideal for any extension of the invariant
character. This includes both orthogonal components and dimension
zero. The [Verma character](../../CombUnipotent/Howe/CentralVerma.lean)
and [painted row test](../../CombUnipotent/Howe/CentralPaint.lean)
use the actual half-neutral parameters. For the diagonal exponential
use the continuation below. The dimension lower bound in
[#386](https://github.com/jiajunma/unipotentrepn/issues/386) remains open.

## The regular finite character

For [#633](https://github.com/jiajunma/unipotentrepn/issues/633)
the [orbit support](../../CombUnipotent/Howe/WeylSupport.lean)
comes from regular triangular elimination in Counting v4,
together with the actual PBW basis. The [sign calculation](../../CombUnipotent/Howe/WeylSign.lean)
gives the [finite alternant](../../CombUnipotent/Howe/WeylFormula.lean).
The [trivial representation](../../CombUnipotent/Howe/WeylUnit.lean)
determines the denominator. [Power sums](../../CombUnipotent/Howe/WeylConvolution.lean)
give the [normalized trace](../../CombUnipotent/Howe/WeylCartanMoment.lean)
on the [dominant integral tests](../../CombUnipotent/Howe/WeylTests.lean).

## Singular specialization of the diagonal trace

[Z3](ac/trace.md#z3-the-normalized-alternant-identity) is formalized
in [#644](https://github.com/jiajunma/unipotentrepn/issues/644).
The [denominator differences](../../CombUnipotent/Howe/WeylDeltaMoment.lean)
and [inversion on the dual Cartan](../../CombUnipotent/Howe/WeylDualFlip.lean)
compute the [dimension factor](../../CombUnipotent/Howe/WeylDimension.lean)
at the dual of $\rho$. [Interpolation](../../CombUnipotent/Howe/WeylDenseTests.lean)
includes the central directions. First [clear the coroot product](../../CombUnipotent/Howe/WeylContinuation.lean).
Only then [take the coefficient](../../CombUnipotent/Howe/WeylResidue.lean)
at the number of vanishing factors on $\lambda+t\rho$.
The result is the [diagonal trace](../../CombUnipotent/Howe/WeylAlternant.lean)
in every degree, with the common factorial removed. The
[linear half sum](../../CombUnipotent/Howe/WeylLinearRoots.lean)
and [list comparison](../../CombUnipotent/Howe/WeylListTrace.lean)
use the original Verma relations and the fixed-center kernel of (2.1).
For the general full character use the same formula together with
the full trace vanishing theorem. This supplies the trace input of
[#382](https://github.com/jiajunma/unipotentrepn/issues/382).
It leaves the shifted operators and the pole estimate in
[#383](https://github.com/jiajunma/unipotentrepn/issues/383)
and [#385](https://github.com/jiajunma/unipotentrepn/issues/385).

## Auxiliary scalar problems on split targets

For [#3](https://github.com/jiajunma/unipotentrepn/issues/3) the
[cover comparison](../../CombUnipotent/Howe/ScalarCover.lean)
applies to every appearing problem. The split target has imbalance
zero, so the source contributes exponent zero to the vacuum character.
The normalized matrix oscillator pulls back along the surjective
cover projection. The
[quotient presentations](../../CombUnipotent/Howe/ScalarPresentation.lean)
therefore use the same closed relation after transport, including the
trivial tensor factor. This is where the matrix source replaces the
covered source in the scalar test.

The [filtration](../../CombUnipotent/Howe/ScalarFiltered.lean) on
the full lift and on all open quotients gives exactly the restricted
target category. The
[bilinear graph](../../CombUnipotent/Howe/ScalarGraph.lean)
uses the actual trivial line on the source. The
[restricted comparison](../../CombUnipotent/Howe/ScalarProblems.lean)
gives the two assertions at every appearing scalar problem.

For [#365](https://github.com/jiajunma/unipotentrepn/issues/365),
[the upper and lower models](../../CombUnipotent/Howe/ScalarFamilies.lean)
use the selected coordinates of a raw diagram and the smaller
quaternionic problems of strict size greater than two.
[The union](../../CombUnipotent/Howe/ScalarFamilyTests.lean) works
for any choice of the flags. At size two the lower index set is
empty and the line argument supplies the endpoint. The catalog
application uses the initial diagrams to construct the flags and
then evaluates the lower theorem on those very flags. The set of
problems records the scope of the proof. The
[chosen stages and families](../../CombUnipotent/Theory/GoodIntegralActualRegistry.lean)
retain the catalog characters. The
[matched-limit argument](../../CombUnipotent/Theory/GoodIntegralActualFinite.lean)
uses these same characters. The real chart identification,
the two character limits and the remaining orbit hypotheses
are still explicit.

## The paired Hom space and the source convention

The Hom in the realreductivegroups manuscript at `Tpf-smooth` has
two outputs. We take the target first to match the action on the
oscillator. For [#181](https://github.com/jiajunma/unipotentrepn/issues/181)
[paired_howe](../../CombUnipotent/Howe/PairedDuality.lean) proves
multiplicity at most one and uniqueness in both directions with
the completed projective product of the simple factors. The
[label graph](../../CombUnipotent/Howe/PairedLabels.lean) is a
bijection on the two projections of the occurrence relation. The
range includes rank zero and uses the actual two covers.

We retain Howe's first surviving degree and two cyclic generation
arguments. [Separation](../../CombUnipotent/Howe/TensorDetection.lean)
uses finite compact convolutions on a single factor. The finite rank
formula extends from elementary tensors by continuity. The separating
compact coefficients then recover each value at the identity.
[Two families of slices](../../CombUnipotent/Howe/PairSlices.lean)
can therefore detect all maps out of the oscillator. The
[paired image](../../CombUnipotent/Howe/PairGraph.lean)
gives a proper closed invariant relation, to which the same strict
projections as in HW20 apply.

[Contraction](../../CombUnipotent/Howe/PairedContraction.lean)
with an explicitly specified smooth contragredient gives an injection
into the invariant bilinear maps used for JAMS (3.16). Associativity of
completed products gives joint continuity without a topology on the
whole algebraic dual. Recovering a paired map from a bilinear map
is the converse question in
[#186](https://github.com/jiajunma/unipotentrepn/issues/186).
Single-sided automatic continuity and nonvanishing at a prescribed
level are separate questions.

## From joint maps to scalar coefficients

The inverse direction of the comparison in
[#186](https://github.com/jiajunma/unipotentrepn/issues/186)
starts with a specified smooth contragredient pairing between
`X` and `U` on the source and a Casselman–Wallach target `Y`.
The [finite tensor expansion](../../CombUnipotent/Howe/JointExpansion.lean)
interpolates on a compact average of `U` and returns to `X` with
the forward average. It is valid on every vector finite under the
compact source. The [closed graph step](../../CombUnipotent/Howe/DenseGraph.lean)
only uses smooth moderate growth for the oscillator. It gives
[continuous scalar coefficients](../../CombUnipotent/Howe/JointScalar.lean)
on the entire space. This treatment uses the dense projection
argument from HW20 with the roles of domain and target exchanged
after dividing out the horizontal part of the relation.

[Uniformity on a dual ball](../../CombUnipotent/Howe/JointUniform.lean)
holds after composition with any continuous operator from `Y` to a
normed space. Neither simplicity nor nonvanishing is used for this
bound. For a nonzero map with simple target,
[one coefficient](../../CombUnipotent/Howe/JointQuotient.lean)
presents `Y` as an open quotient of Schwartz space. The
[phase action on the source](../../CombUnipotent/Howe/SourcePhase.lean)
and the [two restrictions](../../CombUnipotent/Howe/SourceModerate.lean)
use the same normalized oscillator as in the graph theorem.

## Inverse contraction and the simple quotient

For [#186](https://github.com/jiajunma/unipotentrepn/issues/186)
we compare the two Hom conventions in Tpf-smooth with the actual
Hausdorff quotient of JAMS (3.16). The joint map has input `U`.
The source factor of the paired map is `X`, with a **specified**
smooth contragredient pairing `J : X × U → ℂ`. This hypothesis
is used throughout the comparison. The two separate duality
theorems HW20 and HW25 do not require such a choice.

The topology in this comparison is supplied by a direct estimate.
The [weighted packet transform](../../CombUnipotent/Howe/AmplitudeL2.lean)
controls any Schwartz seminorm in a Hilbert space. Orthogonally
projecting off the closure of the transformed kernel gives the
[Hilbert operator on the quotient](../../CombUnipotent/Howe/HilbertLift.lean).
The [packet integral](../../CombUnipotent/Howe/PacketProjective.lean)
and [finite lifting estimate](../../CombUnipotent/Howe/HilbertSlices.lean)
give [projective control](../../CombUnipotent/Howe/QuotientProjective.lean)
uniform in the length of a finite expansion. In particular there
is no assumption of nuclearity or of a continuous linear section
of the Schwartz quotient.

For a simple target the resulting
[inverse to contraction](../../CombUnipotent/Howe/JointInverse.lean)
works on the entire Hom space, including zero. The general lift
lemma there only needs a Casselman–Wallach target and an open
Schwartz presentation of it. The
[descent to the full object](../../CombUnipotent/Howe/JointDescent.lean)
is unique for every joint map. For simple source factors this
identifies the paired target with the
[simple head](../../CombUnipotent/Howe/PairedHead.lean) on the dual
input. The [tower comparison](../../CombUnipotent/Howe/PairedComparison.lean)
identifies the occurrence row, domain and graph value for every
choice of normalized real models. The source isotypic quotient of
the entire oscillator is addressed by
[#200](https://github.com/jiajunma/unipotentrepn/issues/200).

## The full source isotypic quotient

For [#200](https://github.com/jiajunma/unipotentrepn/issues/200) compare
[Howe, Theorems 1 and 1A and (2.6)](https://doi.org/10.2307/1990942),
the smooth Hom convention of [Bao–Sun](https://arxiv.org/abs/1611.06298)
and Tpf-smooth with JAMS (3.16). Use target-first order. For simple
source factors `X` and `U` in a given smooth contragredient pairing
`J`, the [isotypic quotient](../../CombUnipotent/Howe/Isotypic.lean)
of the oscillator at `X` is topologically and equivariantly isomorphic
to the completed projective tensor of the full lift at `U` with `X`.
Contraction by `J(-,u)` on the class of `w` gives the class of
`u ⊗ w`. This normalization determines the isomorphism. The full lift
can be reducible or zero.

The [open coefficient](../../CombUnipotent/Howe/OpenCoefficient.lean)
supplies a Schwartz presentation for the lift in HW27. To prove
surjectivity on the completed product, first use a
[rank one operator](../../CombUnipotent/Howe/RankOneImage.lean)
preserving the image on the source factor. Then
[closed projections](../../CombUnipotent/Howe/PureRange.lean)
give preimages of all pure tensors. The
[continuous bilinear inverse](../../CombUnipotent/Howe/PureInverse.lean)
modulo the kernel extends to the completion.
[Source coefficient duality](../../CombUnipotent/Howe/SourceCoefficients.lean)
identifies all continuous source maps with the continuous dual of
the full lift. Their common kernel is the kernel of the open map.
[Source occurrence](../../CombUnipotent/Howe/SourceOccurrence.lean)
is equivalent to a unique row in either smooth graph with the indicated
change of input. These statements concern smooth quotients. The
one-sided automatic continuity problem compares a further algebraic
Hom space. [#208](https://github.com/jiajunma/unipotentrepn/issues/208)
tracks existence of the smooth dual used in this comparison.

## Smooth contragredients and the source alone

For [#208](https://github.com/jiajunma/unipotentrepn/issues/208),
the source in Tpf-smooth can be supplied on its own. The
[smooth partner theorem](../../CombUnipotent/Howe/SmoothPartner.lean)
constructs a continuous invariant nondegenerate bilinear pairing
for every Casselman–Wallach action on a native classical cover. It
includes reducible actions and zero. The compact subgroup, Lie
directions and central normalization are unchanged. Compare
[Bernstein–Krötz](https://arxiv.org/abs/0812.1684) and CW-pairingTest
in the realreductivegroups manuscript. The latter tests a specified
pairing. Existence here uses a direct averaging construction.

Use the [separating Hilbert norm](../../CombUnipotent/Analysis/NativeRallisSourceSeparating.lean)
and the [matrix height](../../CombUnipotent/Analysis/NativeRallisSourceHeight.lean)
from the Rallis comparison. The
[orbital integral](../../CombUnipotent/Howe/DualOrbital.lean) averages
the form on two inverse translates against a Schwartz function of
the defining matrix. The inverse translates keep the action of
the covering kernel. A nonnegative bump at the identity matrix
[detects each nonzero vector](../../CombUnipotent/Howe/DualDetection.lean).
Divide by the radical on the test side. Finite rank of
[adjoint compact averages](../../CombUnipotent/Howe/AdjointAverage.lean)
and [stability under derivatives](../../CombUnipotent/Howe/FiniteDirections.lean)
supply the compact finite pairing. Its annihilators
[reverse strict inclusions](../../CombUnipotent/Howe/DualLength.lean)
and transmit the two chain conditions. The pairing-preserving
equivalence of [#197](https://github.com/jiajunma/unipotentrepn/issues/197)
identifies any two choices and supplies biduality.

For every simple source X, [source duality](../../CombUnipotent/Howe/SourceDuality.lean)
forms the diagonal lift at the constructed smooth dual of X. It
is the multiplicity space in the full source quotient, even in the
zero case. Its simple quotients are exactly the paired targets.
A nonzero source map therefore gives a unique target up to isomorphism,
with multiplicity one. The [graph comparison](../../CombUnipotent/Howe/SourceGraph.lean)
uses X in the paired convention and its dual in the coinvariant
convention of JAMS (3.16). This argument stays within the smooth
category. The full polynomial quotient in JAMS §8.2 has its own
Lie and compact relations under [#50](https://github.com/jiajunma/unipotentrepn/issues/50).

## Target action on the algebraic oscillator

The [algebraic plan](AC.md#ac02-leading-terms-and-the-full-quotient)
for [#50](https://github.com/jiajunma/unipotentrepn/issues/50) concerns
the full quotient of JAMS §8.2, pp. 49–50, and [Howe §4](https://doi.org/10.2307/1990942).
Apply the normalized polynomial realization before any completion.
For [#234](https://github.com/jiajunma/unipotentrepn/issues/234) the
[quadratic bracket](../../CombUnipotent/Howe/PolynomialBracket.lean)
uses the full symmetrized contraction, so there is no undetermined
constant in the Lie identity. For the [target operations](../../CombUnipotent/Howe/PolynomialOperators.lean)
the sign on the Hom variable is negative. The substitution on
functions uses the inverse, with the prescribed vacuum factor.
These formulas verify the bracket in
[#228](https://github.com/jiajunma/unipotentrepn/issues/228) and
the group law and covariance in
[#229](https://github.com/jiajunma/unipotentrepn/issues/229).

The [full quotient laws](../../CombUnipotent/Howe/PolynomialLaws.lean)
refer to the original compact and Lie operators of AC.Full.
For [rationality](../../CombUnipotent/Howe/PolynomialSheets.lean) use the
adjoint chart and the given vacuum square. This works on both sheets
and includes zero rank. Differentiation on complex compact directions
and the two chain conditions have separate proof steps.

### HW31. The compact derivative and the full algebraic action

The five [action assertions](../../CombUnipotent/Howe/PolynomialStatements.lean)
for [#228](https://github.com/jiajunma/unipotentrepn/issues/228) through
[#232](https://github.com/jiajunma/unipotentrepn/issues/232) are
[proved together](../../CombUnipotent/Howe/PolynomialAction.lean).
If the source grading has dimensions $(p',q')$, the
[vacuum operator](../../CombUnipotent/Howe/VacuumScalar.lean) on $1$
is multiplication by $(q'-p')\operatorname{tr}(A|_{W^+})/2$. The
[contraction](../../CombUnipotent/Howe/VacuumContraction.lean) first
gives minus half the trace on the polarization. The
[lift of the compact curve](../../CombUnipotent/Howe/VacuumCurve.lean)
has this vacuum derivative for both sheets, without requiring a
topology on the cover. These calculations give the normalization
in [#242](https://github.com/jiajunma/unipotentrepn/issues/242).

Use the [product rule](../../CombUnipotent/Howe/PolynomialVelocity.lean)
in each algebraic linear test and
[induct on polynomials](../../CombUnipotent/Howe/PolynomialCurve.lean).
The [realization](../../CombUnipotent/Howe/PolynomialRealization.lean)
on the entire quotient is unique for the specified operators.
It uses the classical target cover and vacuum squares, allows arbitrary
source modules and does not need a chain condition on either module.
The length question in [#50](https://github.com/jiajunma/unipotentrepn/issues/50)
therefore reduces to the two chain conditions on this action.

### HW32. Ascending chains on algebraic lifts

The [leading-term map](../../CombUnipotent/Howe/GoodAscending.lean)
strictly preserves inclusion of invariant subspaces in every
compatible good filtration. It takes values in the fixed Noetherian
graded module. The proof of [#233](https://github.com/jiajunma/unipotentrepn/issues/233)
uses filtered induction without a length assumption on either
subspace. The [application to the full lift](../../CombUnipotent/Howe/FullAscending.lean)
uses the source sheet condition, finite length of the source and the
realization identities. It applies even when the quotient vanishes.
Both scalar towers and commutation of the two polynomial actions
follow from the prescribed substitutions. For [#50](https://github.com/jiajunma/unipotentrepn/issues/50)
the descending chain condition follows from HW34 and the compact
multiplicities in [AC18](AC.md#ac18-the-two-possible-losses).

### HW33. Restricting finite compact multiplicities

For [#238](https://github.com/jiajunma/unipotentrepn/issues/238) use the
preimage of the real compact form of the entire complex covering group.
[Density on both sheets](../../CombUnipotent/Howe/SheetDensity.lean)
detects [stable subspaces and intertwiners](../../CombUnipotent/Howe/SheetSubspaces.lean).
The argument allows both central characters in one module.
[Finite compact multiplicities](../../CombUnipotent/Howe/CompactTests.lean)
are equivalent to the condition on images in the spectral argument of
[#60](https://github.com/jiajunma/unipotentrepn/issues/60).
For [restriction](../../CombUnipotent/Howe/SheetTests.lean) use a minimal
kernel among maps from a fixed test to restrictions of rational modules.
Every map from that test to the given rational module then factors through
the same finite-dimensional rational quotient. This applies to arbitrary
finite-dimensional tests. It does not require extending the test itself.

### HW34. Finite length in the algebraic category

The [algebraic criterion](../../CombUnipotent/Howe/AlgebraicCriterion.lean)
for [#238](https://github.com/jiajunma/unipotentrepn/issues/238)
uses the ascending chain condition and finite compact multiplicities.
It applies in particular to a compatible good filtration. It imposes
no topology on the module and uses no smooth globalization. The
[real compact group](../../CombUnipotent/Howe/CompactCoordinates.lean)
is obtained from the projected matrix and the vacuum. Its lifted
[infinitesimal actions](../../CombUnipotent/Howe/CompactVelocity.lean)
agree with the prescribed Lie operators by taking the same local
square root along both curves through the identity.

The [tensor identity](../../CombUnipotent/Howe/TensorRelation.lean)
is uniform because the rank kernels for polynomial multiples form a
directed family of invariant submodules. Apply the two trace moments
of [#60](https://github.com/jiajunma/unipotentrepn/issues/60)
to every nonzero algebraic subquotient. The scale parameter for
the trace pairing can be any positive mass from the signature
family and is unrelated to the choice of the classical space.
The [finite-orbit integral](../../CombUnipotent/Howe/AlgebraicIntegral.lean)
and finite compact multiplicities give a common finite-dimensional
[detector](../../CombUnipotent/Howe/AlgebraicDetector.lean).
Its intersection with invariant subspaces strictly increases under
strict inclusions. This gives the descending chain condition even
for reducible modules and includes the zero case.

The [full quotient application](../../CombUnipotent/Howe/AlgebraicFull.lean)
takes a finite-length source and uses the exact operators of HW31.
For [#50](https://github.com/jiajunma/unipotentrepn/issues/50)
the [full lift](../../CombUnipotent/AC/RealizedLength.lean) has finite
length by the finite compact multiplicities proved in [#237](https://github.com/jiajunma/unipotentrepn/issues/237) using
the nilpotence results of [#235](https://github.com/jiajunma/unipotentrepn/issues/235)
and [#236](https://github.com/jiajunma/unipotentrepn/issues/236).

### HW35. Uniformity on all algebraic factors

The three [compact](../../CombUnipotent/Howe/CompactDirectionStatement.lean),
[tensor](../../CombUnipotent/Howe/AlgebraicTensorStatement.lean) and
[convolution](../../CombUnipotent/Howe/AlgebraicAveragesStatement.lean)
statements in [#238](https://github.com/jiajunma/unipotentrepn/issues/238)
make the order of the choices explicit. A single topology and lifted
chart work for all actions. After fixing the spectral scale and the
ambient module, choose one polynomial before taking any subquotient.
Even equal invariant subspaces are allowed. The arbitrary compact
group result uses scalar integration against the algebraic dual,
without any topology on the representation space. The application
to the full polynomial quotient is in HW34.

### HW36. Both occurrence sets of the real correspondence

[Howe, Theorems 1 and 1A](https://doi.org/10.2307/1990942) and
[Bao–Sun, (1.2)–(1.5)](https://arxiv.org/abs/1611.06298) use the two
individual projections of the correspondence. On the native real
classical covers we have now identified both with the sets defined
by individual nonzero smooth maps. See [#265](https://github.com/jiajunma/unipotentrepn/issues/265).

Reversing the pair reverses the sign of the symplectic form.
[Reverse the centre and conjugate the oscillator](../../CombUnipotent/Howe/ReversedOscillator.lean)
on the same Schwartz functions. The inverse vacuum scalar gives the
normalization on the reversed pair. Apply HW29 to a conjugate
representation and [restore the factors](../../CombUnipotent/Howe/PairedExchange.lean).
This proves the [target occurrence theorem](../../CombUnipotent/Howe/TargetDuality.lean)
on each given model. The [bijection](../../CombUnipotent/Howe/OccurrenceGraph.lean)
uses the existing labels of the smooth tower, and its graph is
characterized by the actual paired Hom space. Each nonzero map in that
space is an [open surjection](../../CombUnipotent/Howe/PairedOpen.lean).
The calculation is valid at rank zero. It uses no extension theorem
for algebraic intertwiners.

### HW37. Algebraic joint maps and simple heads

For [Howe's algebraic correspondence](https://doi.org/10.2307/1990942)
and JAMS §8.2, use the exact [tensor relations](../../CombUnipotent/AC/Full.lean).
[Descent](../../CombUnipotent/Howe/AlgebraicDescent.lean) works for any
source and target, including zero. The
[column criterion](../../CombUnipotent/Howe/AlgebraicColumns.lean)
uses ordinary finite spans. Under that condition the
[algebraic graph argument](../../CombUnipotent/Howe/HoweOfColumns.lean)
identifies the two values on every tensor, even for two isomorphic
simple targets. The [simple head](../../CombUnipotent/Howe/AlgebraicHead.lean)
uses HW32 and equality of the two kernels. These are
[#272](https://github.com/jiajunma/unipotentrepn/issues/272) and
[#275](https://github.com/jiajunma/unipotentrepn/issues/275).
The column condition is a separate obligation of
[#271](https://github.com/jiajunma/unipotentrepn/issues/271).

### HW38. Algebraic compact averages

[Reproduction](../../CombUnipotent/Howe/AlgebraicCoefficient.lean)
uses a basis of a finite-dimensional orbit span and right translation.
The two [simultaneous averages](../../CombUnipotent/Howe/AlgebraicWeight.lean)
lie in the actual span by double annihilation.
[Transport](../../CombUnipotent/Howe/AlgebraicTransport.lean)
proves HW37's column condition for classical compact covers subject to
the [lowest-degree generation statement](../../CombUnipotent/Howe/AlgebraicGeneration.lean).
The source test uses the inverse action, and the target test uses the
forward action. This proves the reduction in
[#273](https://github.com/jiajunma/unipotentrepn/issues/273).
The remaining generation step is
[#274](https://github.com/jiajunma/unipotentrepn/issues/274).

### HW39. Generation and the algebraic Howe relation

[AlgebraicHarmonics](../../CombUnipotent/Howe/AlgebraicHarmonics.lean)
verifies the remaining hypothesis of HW38. In the first degree surviving
modulo the invariant subspace, average a retraction for the product of
the real compact groups. This works in the finite homogeneous piece.
The weak topology for algebraic scalar tests allows the compact
polynomial actions to use the two invariant calculations of HW15.
Each quadratic leading term has its lower equivariant corrections.
Degree induction proves vanishing below the first degree and propagates
from that degree in both directions. See
[#274](https://github.com/jiajunma/unipotentrepn/issues/274).

The resulting [algebraic Howe theorem](../../CombUnipotent/Howe/AlgebraicHowe.lean)
holds on classical covers. For a simple source, the realized full
quotient is zero or has a unique maximal proper submodule. With the
vacuum squares, the action is uniquely determined, and the simple
quotients are exactly the joint partners. This proves
[#271](https://github.com/jiajunma/unipotentrepn/issues/271).

### HW40. Algebraic duality

The [restricted dual](../../CombUnipotent/Howe/RestrictedDual.lean)
uses finite orbits for the entire algebraic compact cover. Matrix
inversion, the vacuum square and finite-dimensional scalar tests give
regularity. Compact averaging separates vectors. One finite kernel
reproduces each vector of the restricted bidual and has image in a
common finite-dimensional space on the original module by finite
multiplicities. This proves
[biduality](../../CombUnipotent/Howe/RestrictedBidual.lean).
Strict reversal of invariant inclusions gives finite length and
simplicity on duals. See
[#296](https://github.com/jiajunma/unipotentrepn/issues/296).

### HW41. Paired algebraic maps

The [contraction equivalence](../../CombUnipotent/Howe/PairedEquivalence.lean)
uses the restricted dual of the source. For each polynomial, finite
source multiplicities put every scalar slice of a joint map in a
single finite-dimensional subspace of the source. This supplies a
finite tensor in the inverse construction. For simple factors the
paired Hom space has dimension zero or one, with each partner
determining the other up to isomorphism. A
[source occurrence](../../CombUnipotent/Howe/PolynomialOccurrence.lean)
gives a nonzero functional on the full algebraic lift of the restricted
dual. Its simple head gives the partner. See
[#298](https://github.com/jiajunma/unipotentrepn/issues/298).

### HW42. Both projections of the polynomial graph

The [exchanged model](../../CombUnipotent/Howe/OppositeModel.lean)
uses the same polynomials with the exchanged chart scaled by the
imaginary unit, the opposite source space and the two new moment
pullbacks. The proof compares the determinant factors and the
quadratic quantizations, allowing independent basis choices.
Flipping the tensor factors then gives the
[target occurrence](../../CombUnipotent/Howe/PolynomialTarget.lean)
theorem. On the two actual one-sided occurrence sets,
[polynomial duality](../../CombUnipotent/Howe/PolynomialGraph.lean)
is a bijection. The paired dimension is one exactly on this graph.
See [#308](https://github.com/jiajunma/unipotentrepn/issues/308).
These algebraic conclusions do not assume automatic continuity.

### HW43. The normalized oscillator and its weighted quotient

The [common family covers](../../CombUnipotent/Analysis/IntegralCycleFamilyCover.lean)
give both real lifts. The [vacuum model](../../CombUnipotent/Howe/VacuumModel.lean)
uses the prescribed Gaussian, the given Heisenberg basis and the
polynomial model of [#262](https://github.com/jiajunma/unipotentrepn/issues/262).
One identification works for all source modules, including at rank
zero. It is unique by cyclicity and has dense image in Schwartz space.
The two compact actions and both sets of weak derivatives agree.
Two-sheet density identifies the
[relation subspaces](../../CombUnipotent/Howe/VacuumPresentation.lean)
before passing to the quotient. The weighted image filtration and
the unique [graded surjection](../../CombUnipotent/Howe/VacuumWeighted.lean)
on pure terms transport in degrees $\lfloor d/2\rfloor+m$.
This proves [#264](https://github.com/jiajunma/unipotentrepn/issues/264).
Passing to compact-finite vectors of the separated smooth quotient
is the further projection in
[#342](https://github.com/jiajunma/unipotentrepn/issues/342).

### HW44. The first projection in JAMS (10.2)

The [finite coordinates](../../CombUnipotent/Howe/SmoothCoordinates.lean)
identify a source module with the actual compact-finite vectors, with
both the lifted compact action and the trace-coordinate derivatives.
The two vacuum squares and the oscillator comparison are explicit.
[Compact balance](../../CombUnipotent/Howe/BalancedPolynomial.lean)
uses the source infinitesimal action via exchange. It supplies the
compact Lie relations needed in [#346](https://github.com/jiajunma/unipotentrepn/issues/346).
The [pure tensor map](../../CombUnipotent/Howe/SmoothTensors.lean)
therefore descends to the full algebraic lift. Its
[range](../../CombUnipotent/Howe/SmoothImage.lean) is exactly the
compact-finite part of the Hausdorff lift. The
[first surjection](../../CombUnipotent/Howe/ProjectionToSmooth.lean)
intertwines both target actions and has finite-length target.
This argument allows a kernel.

### HW45. The second projection

[Exactness on compact-finite vectors](../../CombUnipotent/Howe/FiniteProjection.lean)
applies to the [open quotient projection](../../CombUnipotent/Howe/ProjectionToIntegral.lean).
Its composition with the first arrow has the pure tensor formula
in the quotient by the left integral radical. The
[convergent version](../../CombUnipotent/Howe/ConvergentProjection.lean)
retains the integral, the contragredient and the corrected growth bound
of Proposition 6.12 in the same existential statement. Neither a
positive input form nor nonvanishing is required.

### HW46. Rational continuation on the two sheets

The [two summands](../../CombUnipotent/Howe/CompactSheets.lean)
of a compact orbit vector reduce continuation to matrix polynomials,
one after twisting by the vacuum. The
[extension](../../CombUnipotent/Howe/CompactExtension.lean)
allows both summands at once. The
[real lifts](../../CombUnipotent/Howe/RealCompactLift.lean) are faithful
also in the metaplectic case. On
[compact-finite vectors](../../CombUnipotent/Howe/FiniteCompactExtension.lean)
the construction requires smooth moderate growth only.
Comparison with the full differentiated action and the source
identification are tracked in [#350](https://github.com/jiajunma/unipotentrepn/issues/350)
and [#348](https://github.com/jiajunma/unipotentrepn/issues/348).

### HW47. The differentiated action on compact-finite vectors

[Complexification](../../CombUnipotent/Howe/LieRealExtension.lean)
starts with the real matrix chart and the weak bracket. The
[compact comparison](../../CombUnipotent/Howe/FiniteVelocity.lean)
tests the differentiated action on real directions and extends it
to complex compact curves, including the root coordinate on the
double cover. With the two-sheet covariance argument this gives
[finite_derived](../../CombUnipotent/Howe/FiniteDerived.lean)
for smooth actions of moderate growth.

### HW48. Actual source and target modules

[Uniqueness](../../CombUnipotent/Howe/FiniteUnique.lean) uses fixed
coordinates, compact velocities and the separating continuous dual.
The [submodule comparison](../../CombUnipotent/Howe/FiniteSubmodules.lean)
proves finite length under the Casselman–Wallach hypothesis.
[Both factors](../../CombUnipotent/Howe/PairCoordinates.lean) of a
normalized pair admit these coordinates, supplying the source in
[both projections](../../CombUnipotent/Howe/NativeProjections.lean)
of JAMS (10.2).

### HW49. The two actual projections in the cycle inequality

[Restriction](../../CombUnipotent/Howe/StepRestriction.lean) identifies
the second arrow with the given projection and its kernel on the
compact-finite part. The [cycle comparison](../../CombUnipotent/Howe/ProjectedCycles.lean)
uses precisely these two maps in [AC33](../../CombUnipotent/AC/QuotientLoss.lean).
For each [normalized real pair](../../CombUnipotent/Howe/RealComparison.lean)
take a regular descent, a nonempty target shape and an input bounded
by the descended shape. For every allowed matrix integral, one
geometric map gives the upper estimate and measures all four losses
for independently chosen good filtrations. Rank equality detects
equality of the outer classes. Establishing this rank equality on the
histories is a separate step in [#368](https://github.com/jiajunma/unipotentrepn/issues/368).

### HW50. The full polynomial lift of a projection

[Tensoring](../../CombUnipotent/Howe/PolynomialProjection.lean) sends
the two source relation spaces onto the corresponding spaces for
the quotient. The [kernel](../../CombUnipotent/Howe/PolynomialKernel.lean)
is generated by classes whose input is in the original kernel.
[Composition with the first native projection](../../CombUnipotent/Howe/HistoryProjection.lean)
retains a formula on pure classes for every finite-length algebraic
input mapping onto the compact-finite part of a smooth source.

### HW51. A change of vacuum exponent and both signs of (3.16)

[Classical vacuum exponents](../../CombUnipotent/Howe/ExponentLaw.lean)
give the same notion of rationality even over the zero-dimensional
metaplectic space. [Transport](../../CombUnipotent/Howe/TransportSign.lean)
by a continuous sign preserves the Lie action. It takes
[projections](../../CombUnipotent/Howe/SignProjection.lean) to the
same linear maps and keeps [the embedding of the finite part](../../CombUnipotent/Howe/SignCoordinates.lean).
Apply this to the [prescribed row characters](../../CombUnipotent/Howe/SignRows.lean)
on the two given groups. The recursion using these maps is
[#394](https://github.com/jiajunma/unipotentrepn/issues/394).

### HW52. Full algebraic histories

[The row cover](../../CombUnipotent/Howe/RowCover.lean)
uses the inverse vacuum root on the compact metaplectic group.
[AlgebraicHistory](../../CombUnipotent/Howe/AlgebraicHistory.lean)
starts on the actual line. Each stage realizes the signed full
polynomial lift with an arbitrary normalized pair. Existence uses
the native polynomial model. Neither projection is part of this
recursion.

### HW53. Comparing the chosen arrows

[The signed step](../../CombUnipotent/Howe/SignedHistory.lean)
retains the formula on every polynomial pure tensor, including
when the preceding map has a kernel. The [inductive projection](../../CombUnipotent/Howe/HistorySmooth.lean)
is chosen on the smooth history before choosing any integral
quotient. [Restriction](../../CombUnipotent/Howe/HistoryRestriction.lean)
uses the given equivariant open surjection and intersects its
kernel with the finite part. Both maps are on the same compact
cover and commute with the differentiated action.

### HW54. The marked class on finite vectors

[Pullback of levels](../../CombUnipotent/Howe/FiniteFiltration.lean)
and [graded comparison](../../CombUnipotent/Howe/FiniteGraded.lean)
identify the symbol actions and both sheets of the compact group.
[The mixed reading](../../CombUnipotent/Howe/FiniteReading.lean)
computes the entire class on every compatible good filtration.
[Kernel subtraction](../../CombUnipotent/Howe/FiniteKernel.lean)
then gives the class of the specified kernel for independent choices
of filtrations. In [the application to both analytic rows](../../CombUnipotent/Howe/HistoryReading.lean)
the integral marking is bounded by the smooth marking, which is
bounded by the painting. The lower estimate stays open in
[#368](https://github.com/jiajunma/unipotentrepn/issues/368).

### HW55. Markings and twists on the pair modules

[Graded marks](../../CombUnipotent/Howe/GradedMark.lean)
give the full stabilizer class on the compact lifts. They can be
transported between vacua for the same matrix action.
[Continuation to the complex group](../../CombUnipotent/Howe/RecordedRow.lean)
and filtration independence give the class on every compatible
filtration of the row module. [Both signs](../../CombUnipotent/Howe/RecordedSigns.lean)
use the corresponding determinant on the existing graded module.

### HW56. Regular descent on the algebraic history

[The polynomial prediction](../../CombUnipotent/Howe/GradedPrediction.lean)
takes the marking on the actual graded input. It uses the ordinary
and quaternionic calculations on all layers of the rank ideal.
[The quotient bound](../../CombUnipotent/Howe/GradedFull.lean)
and [the signed row step](../../CombUnipotent/Howe/RecordedStep.lean)
give a mark below the prediction on the row cover, independently
of the output of the integral.

### HW57. The algebraic upper estimate

[The initial and small cases](../../CombUnipotent/Howe/RecordedTiny.lean)
use the concrete initial characters and the zero-variable
polynomial algebra. The latter has dimension one. The quotient
maps onto the finite part of a nonzero compact smooth row.
[Algebraic induction](../../CombUnipotent/Howe/AlgebraicUpper.lean)
now gives validity and a multiplicity-free marked upper bound on
every compatible good filtration at all six families.

### HW58. From weak multiplicities to kernel classes

[The projections](../../CombUnipotent/Howe/MarkedProjection.lean)
compare the marks by effectivity of the kernel in the mixed group.
[History bounds](../../CombUnipotent/Howe/HistoryBounds.lean)
order the integral, smooth and polynomial readings below the
painting. [A weak lower bound on the integral row](../../CombUnipotent/Howe/HistoryWeak.lean)
forces equality and [zero top classes for both kernels](../../CombUnipotent/Howe/HistoryKernels.lean).
[#430](https://github.com/jiajunma/unipotentrepn/issues/430)
concerns how to obtain the lower bound. Injectivity also requires
a detection argument.

### HW59. What the induced sections must supply

[The chart comparison](../../CombUnipotent/Howe/InducedReading.lean)
takes a marked source and its actual bounded contragredient.
For each prescribed character the direct input is (9.38) on
normalized induced sections. The existing real chart comparison
implies that input by transport. Its numerical consequence requires
only one realization per character and a single positive integral
weight on the signed orbits. Apply
[the section lower bound](../../CombUnipotent/LeviExtension/SectionLower.lean)
to the same measurements to get the family equalities in both
branches. The computation of the section ranks is still
[#17](https://github.com/jiajunma/unipotentrepn/issues/17).

### HW60. Which groups and which case

[The block system](../../CombUnipotent/Howe/PaintedBlocks.lean)
retains the source of the given history, including its cover.
The parity test fixes the ambient split signature.
[The selected case](../../CombUnipotent/Howe/PaintedEntry.lean)
has the specified target group, doubled first oscillator and
pre-lift character. Its signed diagram formula before the last
twist agrees with the raw marked cycle of the painting.

### HW61. Evaluating the matrix integral

[The action comparison](../../CombUnipotent/Howe/ActionReading.lean)
uses the two original topologies with their right uniformities.
[The previous integral realization](../../CombUnipotent/Howe/PaintedSource.lean)
supplies the genuine source, the correct orbit and the strict
inequality at the preceding order. Use its unitary realization and
the actual coefficient bound. In
[the selected step](../../CombUnipotent/Howe/PaintedStep.lean)
the inverse source twist is on the contragredient. The matrix
integral of the entry supplies the quotient before applying
the final compact determinant. Uniqueness of the iterated
index transfers this calculation to the given integral history.

### HW62. Equality on the histories and every intermediate quotient

[The induction](../../CombUnipotent/Howe/IntegralInduction.lean)
starts with the line and uses the independent one-row theorem.
Every longer suffix satisfies the dimension test. Only that
suffix's previous integral representation needs an estimate.
The real comparison gives the direct signed identity, and that
identity gives the weighted test. Either implies the assigned
cycle on every iterated realization.
[Intermediate quotients](../../CombUnipotent/Howe/BetweenCycles.lean)
are squeezed between the marked bounds for the full smooth and
integral rows. The kernel calculation also applies to any arrow
in such a factorization.
[All three histories](../../CombUnipotent/Howe/PaintedEquality.lean)
are nonzero with the painted class under the weighted hypothesis.
The integral row is simple and both compact-finite kernels have
zero class at the given orbit. The separate detector in
[#316](https://github.com/jiajunma/unipotentrepn/issues/316)
is needed to conclude that the kernels vanish.

### HW63. The two fibres in C6

For the lattice argument in
[the compact realization](ac/compact.md#c6-finite-generation-at-a-possibly-singular-parameter),
[the central parameter](../../CombUnipotent/LeviExtension/LatticeFibre.lean)
acts on a pair module and a stable submodule on the same cover.
The smaller and larger fibres are their actual quotients by the
parameter. [The comparison layers](../../CombUnipotent/LeviExtension/LatticeLayers.lean)
take powers of the preimage of an arbitrary submodule in the
larger fibre before intersecting the lattice and reducing in the
smaller fibre. They retain the kernel of the reduction map.

### HW64. From separate powers to a uniform denominator

[An operator fixing a specified vector](../../CombUnipotent/LeviExtension/LatticePieces.lean)
can use a different exponent at each finite collection of compact
types. [Finite generation of the block](../../CombUnipotent/LeviExtension/LatticeBlocks.lean)
supplies this exponent from individual powers.
[Separation and cancellation](../../CombUnipotent/LeviExtension/LatticePower.lean)
give a uniform exponent by the descending chain condition on the
smaller fibre.

### HW65. Transferring both chain conditions

[Successive subtraction](../../CombUnipotent/LeviExtension/LatticeReflection.lean)
recovers a comparable pair of submodules from finitely many layers.
[Stabilize each of these chains](../../CombUnipotent/LeviExtension/LatticeLength.lean)
and take the largest stabilization index.
[The length criterion of HW34](../../CombUnipotent/LeviExtension/LatticeCriterion.lean)
now applies just to the smaller fibre. Both chain conditions and a
finite generating compact space follow for the desired fibre,
including at reducibility points and for the zero module.

### HW66. Compact multiplicities on the auxiliary fibre

[Reduce the coefficient ring](../../CombUnipotent/LeviExtension/LatticeCoefficients.lean)
at the specified point. An intersection with a finite coefficient
block then has finite-dimensional image.
[Compact averages](../../CombUnipotent/LeviExtension/LatticeAverage.lean)
commute with the central parameter and preserve the lattice.
[Constant sections](../../CombUnipotent/LeviExtension/LatticeSpan.lean)
and finite multiplicities on the original inducing module bound
their ranges over the coefficient ring.
[A single compact test](../../CombUnipotent/LeviExtension/LatticeTests.lean)
reproduces every image of its finite-dimensional representation in
the auxiliary fibre. The proof only integrates continuous coefficients.
This gives [the required auxiliary multiplicities and separate powers](../../CombUnipotent/LeviExtension/LatticeCompact.lean).
[The specialization theorem](../../CombUnipotent/LeviExtension/LatticeSpecialization.lean)
uses ascending chains on the auxiliary fibre and individual powers
on the constant sections. The compact realization, the construction
of the finite lattice and the homogeneous minors remain in
[#335](https://github.com/jiajunma/unipotentrepn/issues/335).

### HW67. A minor in two parameter charts

In the shifted free block of C4 the coefficient of the basis
vector of degree $r_i$ in a column of degree $d_j$ satisfies
$t^{r_i}F_{ij}\in\mathbf C[t,s]_{d_j}$.
This convention includes zero coefficients when $d_j<r_i$.
[Choose a basis](../../CombUnipotent/LeviExtension/ColumnChoice.lean)
at $(0,1)$ among the given columns. The index set of all available
columns need not be finite. [Homogeneity](../../CombUnipotent/LeviExtension/ColumnChart.lean)
relates $F(u,1)$ and $F(1,u^{-1})$ for every nonzero complex $u$.
[The determinant](../../CombUnipotent/LeviExtension/ColumnMinor.lean)
of the latter block therefore remains a nonzero polynomial in the
second coordinate. Its value at $(1,0)$ may vanish.

### HW68. The order of the denominator

The [local coefficient ring](../../CombUnipotent/LeviExtension/ColumnLocal.lean)
is the localization of the polynomial ring at the kernel of evaluation
at zero. Its residue is computed by subtracting the value of a fraction
and factoring out $z$. The determinant factors as $z^b$ times a unit.
Multiplying by the [adjugate](../../CombUnipotent/LeviExtension/ColumnAdjugate.lean)
gives a clearing power for each selected block. [The single column
$s^b$](../../CombUnipotent/LeviExtension/ColumnOrders.lean) shows that
the order can be arbitrarily large. For a zero block the determinant
is one.

### HW69. Finite generation on the auxiliary fibre

Project a generating finite compact space to $W=A/zA$.
The inverse image of its Lie hull contains the generators.
It is stable under the coefficient ring by the residue calculation.
This proves [exhaustion and the ascending condition](../../CombUnipotent/LeviExtension/LatticeGeneration.lean)
by a good filtration. On the [axis](../../CombUnipotent/LeviExtension/LatticeAxis.lean)
a clearing power extends to the span of the same block.
[Specialization from columns](../../CombUnipotent/LeviExtension/LatticeColumns.lean)
now uses HW66. The input is a stable sublattice generated by a finite
compact space over the ring and the pair action, the compact realization
with finite multiplicities at the desired point and the indicated
columns spanning at $(0,1)$. The conclusion includes finite length
of both fibres and finite generation of the desired fibre.
This proves the two algebraic implications in
[#487](https://github.com/jiajunma/unipotentrepn/issues/487).
The normalized realization and generation of the symbol for the
actual family are still required in [#335](https://github.com/jiajunma/unipotentrepn/issues/335).

### HW70. Cancellation in the quotient of a compact block

Let $A\subset L\subset M$ be modules over a commutative ring.
Work on any Noetherian block $B$ in $M$ on which the image of
$A\cap B$ generates modulo $t$ after inverting $s$.
[Stabilization](../../CombUnipotent/AC/ReesStabilization.lean)
applied to $B\cap L$ shows that $t$ is injective on
$(B/(B\cap L))[s^{-1}]$.
[The proof](../../CombUnipotent/LeviExtension/AxisBlock.lean)
lifts a vector through as many powers of $t$ as the block needs.
A vector in the kernel of $L/tL\to M/tM$ is represented by $ty$
with $y\in M$. Taking a block containing $y$ proves that a power of
$s$ takes the representative into $tL$. This works for every
enlargement, including one that mixes different blocks.

### HW71. The two punctured axes

[Invert the parameter](../../CombUnipotent/LeviExtension/AxisLocalization.lean)
on each quotient. The [actual map on fractions](../../CombUnipotent/LeviExtension/AxisInclusion.lean)
comes from the inclusion on representatives. The first generation
hypothesis on $A$ and the opposite generation hypothesis on $L$
give both [isomorphisms on the punctured axes](../../CombUnipotent/LeviExtension/AxisOperator.lean).
After removing power torsion the map on each axis is injective
and its cokernel is power torsion. These maps commute with every
coefficient-linear operator preserving $L$.
[The converse for generation](../../CombUnipotent/LeviExtension/AxisCriterion.lean)
on a Noetherian block clears the denominator of a preimage.
The two identifications use no flatness at the origin.

### HW72. From the punctured symbol to homogeneous columns

In each shifted polynomial block use [the degree decomposition](../../CombUnipotent/LeviExtension/ColumnPieces.lean)
row by row. Given a constant vector, use punctured generation to
lift a power multiple modulo the transverse parameter. Evaluation
at the unit point gives the constant vector itself. All
[the homogeneous pieces](../../CombUnipotent/LeviExtension/ColumnExtraction.lean)
belong to the graded lattice. This works at $(0,1)$ and also at
$(1,0)$ with the opposite hypothesis.
[Applying HW69](../../CombUnipotent/LeviExtension/LatticeFreeBlocks.lean)
thus requires only surjectivity on the punctured symbol of each
free block. This is the implication in
[#504](https://github.com/jiajunma/unipotentrepn/issues/504).
The action, compact blocks, graded submodule and the actual
generation on the two axes still need to be constructed for
[#335](https://github.com/jiajunma/unipotentrepn/issues/335).
The equivariant class calculation in
[#336](https://github.com/jiajunma/unipotentrepn/issues/336)
is a separate step.

### HW73. Generation at the two unit points

Write $(u,v)$ for the surviving and transverse parameters in
either order. [Substitution on the axis](../../CombUnipotent/LeviExtension/AxisRetraction.lean)
sets $v=0$ and fixes $u$. Every polynomial differs from its
substitution by a multiple of $v$. On a homogeneous input of
degree $d$ the result is $u^d$ times its value at the unit point.

[Raise the pieces](../../CombUnipotent/LeviExtension/AxisLift.lean)
of any lift of the $i$th coordinate vector to a common degree $N$
by multiplying by powers of $u$. In row $j$, multiplying the
result by $u^{r_j}$ and restricting to the axis gives
$u^N\delta_{ij}$. Cancel on the zero coordinates. Multiplication
of the whole vector by $u^{r_i}$ now gives a lift of $u^N e_i$
modulo the transverse variable.
[The saturation](../../CombUnipotent/LeviExtension/AxisPoint.lean)
therefore contains every basis vector of the block, including
the vacuous case of a zero block. This gives
[both identifications](../../CombUnipotent/LeviExtension/LatticePoints.lean)
from the two point conditions.

### HW74. A graded enlargement by finitely many lifts

[Lift a finite compact generating space](../../CombUnipotent/LeviExtension/LiftStages.lean)
by a linear section and express its basis vectors using a finite
set of available homogeneous elements. Adjoin them to the initial
lattice, taking the [smallest stable submodule](../../CombUnipotent/LeviExtension/LiftHull.lean)
over the full polynomial ring. A second such enlargement is the
same as adjoining the union of the two sets of lifts.
[The grading](../../CombUnipotent/LeviExtension/LiftGrading.lean)
is preserved because both parameters and the scaled Lie operators
raise degree by one. At $(1,0)$ the image of the new lattice
contains every stage of the inducing module. It therefore
[fills every compact coordinate space](../../CombUnipotent/LeviExtension/LiftProjection.lean)
as soon as the projections commute with evaluation.

### HW75. One lattice on the two axes

[The projection argument](../../CombUnipotent/LeviExtension/LiftAxes.lean)
and [axes_of_lifts](../../CombUnipotent/LeviExtension/LatticeLifts.lean)
use the same enlargement for all blocks. Begin with surjectivity
of the initial lattice at the semisimple point $(0,1)$.
HW72 and HW73 give a finite compact generating space at the
inducing parameter. HW74 gives the other point condition at
$(1,0)$ for the enlarged lattice. The result gives both localized
isomorphisms and finite length of the inducing fibre.
This completes the implications of
[#510](https://github.com/jiajunma/unipotentrepn/issues/510).
Generation at the first point, evaluation, the differential,
the compact blocks with their coordinate maps, and the initial
graded lattice are required from
[#335](https://github.com/jiajunma/unipotentrepn/issues/335).
The action of the full compact group and finiteness over
the algebra of RS20 are tracked in
[#524](https://github.com/jiajunma/unipotentrepn/issues/524).

### HW76. The scaled Lie algebra on the lattice

For [#524](https://github.com/jiajunma/unipotentrepn/issues/524)
use the two scalars $t,s$ acting on the actual coefficient module
$Y$ over $R=\mathbf C[t,s]$. The [operator algebra](../../CombUnipotent/LeviExtension/LiftLieRing.lean)
inside $\operatorname{End}_R(Y)$ contains multiplication by every
polynomial. A coefficient submodule stable under $D(x)$ is stable
under this algebra, by induction on algebra expressions. Thus
[the span over the operator algebra](../../CombUnipotent/LeviExtension/LiftLieSpan.lean)
of $A\cup T$ agrees with the minimal enlargement of HW74. For an
initial finite set $S$, the two enlargements amount to one with
$S\cup T$. This proves finite generation. When the operator
parameters are finite dimensional and $[D(x),D(y)]=tD(z)$ for
some $z$ depending on $x,y$, centrality and
[RS20](../../CombUnipotent/AC/ReesLieNoetherian.lean) give the
ascending chain condition on this same module.

### HW77. Finite homogeneous compact translates

Let the compact group act $R$-linearly and preserve each degree.
For each chosen lift, [extract finitely many actual translates](../../CombUnipotent/LeviExtension/LiftOrbits.lean)
spanning its orbit and keep the lift as well. This uses only
finite dimensionality of the orbit spans. The enlarged finite set
is homogeneous and its complex span is stable. Given an invariant
initial lattice and covariance of the operators,
[pullback by a group element](../../CombUnipotent/LeviExtension/LiftCompact.lean)
preserves the defining conditions of the minimal enlargement.
Hence the group preserves it, as does every projection taking a
vector to the complex span of its orbit. The argument uses the
full action, including components and central sheets.

### HW78. Both punctured maps on the finite family

In [finite_family_of_lifts](../../CombUnipotent/LeviExtension/LatticeFamily.lean)
first take the lifts of HW75 and then the finite sets of HW77.
The evaluation image can only increase. Apply the two unit point
criteria again on every block, and HW76 with the complex Lie
algebra of the given finite dimensional classical space. This
proves both punctured bijections on one graded stable enlargement
finite over the scaled Lie operators. It assumes the compatible
action, bracket, evaluation, generation of the initial local
lattice and semisimple point conditions. Construction on the
normalized induction is in [#335](https://github.com/jiajunma/unipotentrepn/issues/335).
The comparison of the two classes in
[#336](https://github.com/jiajunma/unipotentrepn/issues/336)
also needs the geometric support and the identification of the
symbol.

### HW79. The lattice on the inducing line

In [#531](https://github.com/jiajunma/unipotentrepn/issues/531)
take $e:Y\to X$ compatible with the polynomial substitution
$(t,s)=(1,z)$ followed by localization at zero. It intertwines the
full compact action and the scaled Lie operators with the given
actions on $X$. Suppose the latter commute with local scalars and
$z$ acts injectively. The [localized image](../../CombUnipotent/LeviExtension/LineEvaluation.lean)
of $A$ is the span of $e(A)$ over $\mathcal O=\mathbf C[z]_{(z)}$.
This span is stable by the two intertwining identities.
If $A$ is generated by a finite set $S$, the
[preimage of any local Lie submodule](../../CombUnipotent/LeviExtension/LineHull.lean)
containing $e(S)$ is stable under the scaled operators and contains
$S$. Minimality gives generation of $A_1=\mathcal O e(A)$.
The [finite compact generating space](../../CombUnipotent/LeviExtension/LineGeneration.lean)
is the sum of the compact spans taken **inside** $A_1$.

### HW80. The projected columns and the full quotient

Let $\pi$ project onto a free block and $b$ include it, with
$b\pi(y)$ in the complex span of the translates of $y$.
Then $b\pi(A)\subset A$. Expanding in the basis gives the
[local column formula](../../CombUnipotent/LeviExtension/LineColumns.lean)
$$
 e(b\pi(y))=\sum_i \pi(y)_i(1,z)\, e(b(e_i)).
$$
If every constant section lies in the local span of one such
block and those sections generate $X$, the local span of $e(Y)$
is all of $X$ by [block generation](../../CombUnipotent/LeviExtension/LineBlocks.lean).
Modulo $zX$ coefficients act by their residues. Thus
[the map to the full quotient](../../CombUnipotent/LeviExtension/LineFibre.lean)
is onto as a complex map, and it intertwines the Lie operators.
The auxiliary quotient $A_1/zA_1$ remains separate.

### HW81. Local coordinates on the full fibre

[Evaluation at zero](../../CombUnipotent/LeviExtension/LineResidue.lean)
extends uniquely to the local ring since the allowed denominators
have nonzero value. Suppose $d$ is a local coordinate map on $X$
with $d(e(y))=\pi(y)(1,z)$. The composition with the residue map
kills $zX$ and [descends to the full fibre](../../CombUnipotent/LeviExtension/LineCoordinates.lean).
It reads $\pi(y)(1,0)$ on evaluated vectors. If $\pi b$ is the
identity, applying $b$ to arbitrary constant polynomials proves
surjectivity, including the empty block.

### HW82. Combining the line and the two axes

[LocalEvaluation.finite_family](../../CombUnipotent/LeviExtension/LineFamily.lean)
applies HW78 to this lattice, using HW79 for generation,
HW80 for projected columns and evaluation and HW81 for the actual
coordinates at the second point. It proves finite length of the
full fibre and both punctured identifications on one finite
graded compact enlargement over the scaled operators.
The assumptions include the compact multiplicities, constant
sections, grading, covariance and scaled bracket, split block
maps, and generation of the initial lattice at $(0,1)$.
The first point is treated in
[#541](https://github.com/jiajunma/unipotentrepn/issues/541).
Realization of the family and its symbol on the original
sections remains part of [#335](https://github.com/jiajunma/unipotentrepn/issues/335).

### HW83. One semisimple point as an operator module

For [#541](https://github.com/jiajunma/unipotentrepn/issues/541)
take the algebra $U$ of HW76 acting on the family $Y$.
[The point quotient](../../CombUnipotent/LeviExtension/SymbolPoint.lean)
$$
 Q=Y/(tY+(s-1)Y)
$$
is a $U$-module because the scaled Lie operators commute with the
coefficient ring. Suppose $\sigma:Y\to N$ is onto with that
kernel and each polynomial coordinate on $N$ acts via one
of the scaled operators. Then [finite generation over these
coordinates implies finite generation of $Q$ over $U$](../../CombUnipotent/LeviExtension/SymbolCoordinates.lean).
Indeed lift polynomial generators and take their $U$-span.
Its image is stable under the coordinates. Polynomial induction
gives all of $N$, and the kernel identity gives all of $Q$.

### HW84. One set of lifts for every compact type

Choose representatives of finite generators of $Q$. If homogeneous
vectors span $Y$ over $\mathbf C$, finitely many suffice to
express those representatives. The [resulting finite hull](../../CombUnipotent/LeviExtension/SymbolLifts.lean)
surjects onto $Q$. For any surjective projection to a free block
and any vector of desired values, lift the constant polynomial
vector. Changing the lift by a relation in $tY+(s-1)Y$ preserves
its evaluation there. This proves the first point condition for
all blocks with a single finite choice of lifts.

### HW85. Compact stability at the first point

Use HW77 on these homogeneous lifts. The [compact enlargement](../../CombUnipotent/LeviExtension/SymbolCompact.lean)
retains every chosen representative in its span. Starting with
the zero lattice gives a graded, stable initial lattice whenever
the operators and the two parameters raise the grading and the
compact action has the stated finiteness and covariance properties.

### HW86. One finite family from the point quotient

[LocalEvaluation.family_of_symbol](../../CombUnipotent/LeviExtension/SymbolFamily.lean)
takes the ambient data independently of the choice of initial
lattice. The large fibre and constant sections carry over unchanged
to the lattice of HW85. Each projected block has the required
surjection because the projection splits. Apply HW82 and combine
the two finite sets of generators. This proves finite length of
the full fibre and both punctured isomorphisms on one finite
graded compact lattice. The argument includes the zero module.
No simultaneous generators over all inducing parameters are used.

The geometric argument of [C5](ac/compact.md#c5-finiteness-away-from-zero)
must still give the coordinate action, the kernel calculation
and finiteness on the actual symbol. The support and stabilizer
calculation of [#336](https://github.com/jiajunma/unipotentrepn/issues/336)
also uses information on the punctured family beyond generation
in one fibre.

### HW87. A finite vector in the uniform closure

For [#553](https://github.com/jiajunma/unipotentrepn/issues/553)
use the reproducing coefficient from [#27](../../CombUnipotent/Howe/Coefficient.lean)
on the full compact group. Give $C(K,\mathbf C)$ its left and
right [translation actions](../../CombUnipotent/LeviExtension/BaseTranslation.lean).
If $f$ is left finite, its coefficient $b$ has finite right span
and [convolution](../../CombUnipotent/LeviExtension/BaseConvolution.lean)
$$
 A u(x)=\int b(k)u(k^{-1}x)\,dk=\int b(xh)u(h^{-1})\,dh
$$
fixes $f$. The second expression confines the whole image to that
finite right span. For any locally finite left invariant subspace
$P$ the first integral on $u\in P$ lies in the finite left span
of $u$. Thus $A(P)$ is closed and contained in $P$. By continuity
[every left finite $f$ in the closure of $P$](../../CombUnipotent/LeviExtension/BaseFinite.lean)
lies in $P$. This uses a nonzero finite bi-invariant measure on
a second countable compact group.

### HW88. Polynomial descent on a compact image

Suppose the continuous coordinates $q_i$ are left finite and
generate an algebra containing their conjugates and left
translates. A continuous function constant on the common fibres
descends along the quotient onto the compact image.
[Approximate on that image](../../CombUnipotent/LeviExtension/BaseImage.lean)
by Stone–Weierstrass and pull back. The [coordinate algebra](../../CombUnipotent/LeviExtension/BaseAlgebra.lean)
is stable and locally finite because the span of products of two
finite spans is finite. For a left finite function HW87 gives
[exact recovery](../../CombUnipotent/LeviExtension/BasePolynomial.lean).

### HW89. Matrix polynomials and both sheets

Use the [regular ring](../../CombUnipotent/AC/Coordinates.lean)
of the given classical cover. If $d$ is its vacuum character,
$d^2$ is polynomial in the matrix and so is $d^{-2}$ by the
bilinear adjoint formula. Since $d^{-1}=d\,d^{-2}$, reduce an
arbitrary regular expression to $p+dq$ with matrix polynomials
$p,q$. The sheet condition gives a polynomial formula for $d$
or a deck element negating $d$. Invariance under the kernel
therefore [removes the sheet variable](../../CombUnipotent/LeviExtension/BaseDeck.lean).
[Matrix polynomials](../../CombUnipotent/LeviExtension/BaseMatrix.lean)
restrict injectively to continuous left finite vectors on the
real compact preimage by density and the finite expansion of
the translated polynomial.

### HW90. Invariants under the entire stabilizer

For a complex linear $a$ commuting with $J$ take the
[entries](../../CombUnipotent/LeviExtension/BaseOrbit.lean)
$B(a\,\rho(g)^{-1}v,\rho(g)^{-1}w)$ for all pairs of vectors.
Their fibres are the right cosets of the full preimage $H$ of the
centralizer. Conjugation acts on both vectors by $J$ on the real
compact preimage. Left translation changes the vectors by the
matrix action. Apply [compact recovery](../../CombUnipotent/LeviExtension/BaseFibre.lean)
there. By HW89 every right $H$-invariant regular expression is a
matrix polynomial, so equality extends to the complex cover.
[stabilizer_invariants](../../CombUnipotent/LeviExtension/BaseInvariant.lean)
proves both inclusions, also for a zero space, disconnected
groups and a nonfaithful action. For [C5](ac/compact.md#c5-finiteness-away-from-zero)
this handles the functions on the base. The middle coordinate,
action on the module and geometric fibres require further work.

### HW91. The actual split scalar

For [#569](https://github.com/jiajunma/unipotentrepn/issues/569)
use the [Witt coordinates](../../CombUnipotent/Orbit/WittCoordinates.lean)
of the given $J$-stable totally isotropic $E$ and the [diagonal
embedding](../../CombUnipotent/Orbit/LeviDiagonal.lean). At $(1,0)$
the partner operator is $-1$ by the perfect pairing. Thus
[the grading](../../CombUnipotent/LeviExtension/WittGrading.lean)
acts by $1,0,-1$ on $E,V',LE$. All three spaces are real, and
$L$ exchanges the two outer blocks. This gives
[reality and the Cartan sign](../../CombUnipotent/LeviExtension/WittCartan.lean).
Compute the [cubic and trace](../../CombUnipotent/LeviExtension/WittTrace.lean)
on this direct sum to obtain $a^3=a$ and $\operatorname{tr}(a^2)=2\dim E$.

### HW92. The compact Levi as a full stabilizer

A matrix commuting with $a$ and its inverse preserve the
$1$-eigenspace $E$. Conversely a compact isometry preserving $E$
also preserves $LE$ and the orthogonal complement of their sum.
This [centralizer criterion](../../CombUnipotent/LeviExtension/WittStabilizer.lean)
uses the full complex compact group. Pull back to the given cover
and apply HW90. [levi_invariants](../../CombUnipotent/LeviExtension/WittBase.lean)
now identifies the whole algebra of regular right Levi invariants
with the orbit coordinate algebra of this particular $a$.

### HW93. Extension of the middle operator

At $(0,y)$ the same embedding gives the [injective linear
extension](../../CombUnipotent/LeviExtension/WittMiddle.lean)
$j(y)$ by zero on $E,LE$. The source Cartan operator is the
restriction to $V'$. Hence $j$ respects the negative Cartan
spaces. Direct [multiplication](../../CombUnipotent/LeviExtension/WittSeparation.lean)
gives $aj(y)=j(y)a=0$ and $j(yz)=j(y)j(z)$. A nilpotent $y$
gives $j(y)^n=0$ for $n\geq\dim V$, by stabilization of kernels.

### HW94. The two coordinates after inverting the scalar

Write $x=\operatorname{Ad}(\rho(g))(sa+j(y))$. Use any even
$m$ with $m+1\geq\dim V$. For $s\ne0$ and nilpotent $y$,
[recover the two parts](../../CombUnipotent/LeviExtension/WittPunctured.lean)
$$
 q=s^{-(m+1)}x^{m+1}=\operatorname{Ad}(\rho(g))a,\qquad
 v=x-sq=\operatorname{Ad}(\rho(g))j(y).
$$
The [power calculation](../../CombUnipotent/LeviExtension/WittPower.lean)
holds in any complex algebra under the cubic, zero products and
vanishing of the indicated power of the second summand. For a
source symbol, $x$ lies in the target negative Cartan space.
Using a [finite basis](../../CombUnipotent/LeviExtension/WittEntries.lean)
among the full coordinate system and polynomial matrix composition,
[recover_entries](../../CombUnipotent/LeviExtension/WittLaurent.lean)
produces one pair of polynomials for each linear functional. They
work on every lift and at every nonzero scalar, including either
empty block. For [C5](ac/compact.md#c5-finiteness-away-from-zero)
one still needs the action on the module with its nilpotent layers.

### HW95. Haar integration on the compact Levi

For [#579](https://github.com/jiajunma/unipotentrepn/issues/579)
follow [CF2](ac/compact-generation.md#cf2-replacing-the-coefficients-of-a-relation).
In the real compact preimage, the [subgroup](../../CombUnipotent/LeviExtension/MeanClosed.lean)
$H_0$ fixing the plane is the common level set of all continuous
orbit entries at the identity. This uses HW92. For any subgroup
$L$ containing $H_0$, [integrate](../../CombUnipotent/LeviExtension/MeanCompact.lean)
the restriction of a function on $L$ whenever that restriction is
continuous. Extend the linear functional $R$ to all scalar functions.
It fixes constants and is left $H_0$-invariant on the subspace
just described.

### HW96. Descent of the averaged regular coefficient

In HW89 the split into two matrix expressions now uses the existing
[Joint.expand](../../CombUnipotent/AC/Deck.lean). Apply $R$ to
$h\mapsto b(kh)$ for regular $b$. Matrix multiplication gives
polynomial families of translates. Multiply the functional by
the vacuum character in the second term to obtain
[regularity of the average](../../CombUnipotent/LeviExtension/MeanRegular.lean).
On $H_0$ the integrand is continuous. Thus $\bar b$ is right
$H_0$-invariant. [polynomial_of_compact](../../CombUnipotent/LeviExtension/BaseInvariant.lean)
uses just this real compact invariance in the argument of HW90.
The matrix kernel lies in $H_0$, so the odd term disappears on
a genuine cover. Compact recovery and density give the
[orbit polynomial](../../CombUnipotent/LeviExtension/MeanLevi.lean)
on the whole group.

### HW97. A relation with arbitrary vector values

Consider $F=\sum_i b_i F_i$ with regular coefficients and a
common covariance law $F(kh)=D(h)F(k)$ for $h\in L$ using injective
complex linear operators on any complex vector space. Evaluate
at $kh$ and cancel the common operator. Apply a linear functional
on the space of values and then $R$ to the [finite scalar
relation](../../CombUnipotent/LeviExtension/MeanRelation.lean).
The separating dual and HW96 give
[covariant_relation](../../CombUnipotent/LeviExtension/MeanCovariance.lean),
which replaces the coefficients by polynomials in $q$. The choices
$L=H_0$ and $L=H$ cover real compact and full Levi covariance.
The use of this identity on a finite set of generators belongs to
[#580](https://github.com/jiajunma/unipotentrepn/issues/580).

### HW98. Reading matrix entries over the coefficient algebra

For [#580](https://github.com/jiajunma/unipotentrepn/issues/580),
[linear forms](../../CombUnipotent/LeviExtension/EffectiveEntry.lean)
on a matrix space read coefficients after scalar extension.
[Expanding one factor](../../CombUnipotent/LeviExtension/EffectiveProduct.lean)
shows that entries of powers lie in the corresponding ideal powers.
[Specialization](../../CombUnipotent/LeviExtension/EffectiveScalar.lean)
commutes with reading the entries.

### HW99. A single matrix exponent

[The universal matrix](../../CombUnipotent/LeviExtension/EffectiveUniversal.lean)
uses a basis and its dual variables. The slice equations imply its
entry formula in every algebra receiving the effective source ring.
[uniform_power](../../CombUnipotent/LeviExtension/EffectiveCone.lean)
uses the nilpotent support theorem and HW98 to kill one power of
the whole matrix. It allows a nonreduced annihilator quotient,
the zero module and a zero dimensional source.

### HW100. Extending the split calculation

[Middle inclusion](../../CombUnipotent/LeviExtension/EffectiveLift.lean)
preserves multiplication and positive powers after scalar extension.
The [split identity](../../CombUnipotent/LeviExtension/EffectiveSplit.lean)
uses inverse scalars in the coefficient algebra.
[Entries in a subalgebra](../../CombUnipotent/LeviExtension/EffectiveColumns.lean)
are preserved by matrix operations and by
[variable conjugation](../../CombUnipotent/LeviExtension/EffectiveAction.lean)
with coefficients in that subalgebra.

### HW101. The total symbol on every layer

[The general recovery formulas](../../CombUnipotent/LeviExtension/EffectiveFamily.lean)
express the orbit coordinates by the odd power $2n+1$ with the
inverse parameter, and recover the source by inverse conjugation
and a linear retraction. [The Witt symbol](../../CombUnipotent/LeviExtension/EffectiveWitt.lean)
implements the formula on the given compact cover, real plane and
middle slice. This proves the matrix identity of
[CF1](ac/compact-generation.md#cf1-the-effective-matrix)
before taking any scalar characters.

### HW102. The two coefficient algebras

A [finite list](../../CombUnipotent/LeviExtension/EffectiveTarget.lean)
of dual basis coordinates and the two scalar parameters generates
the target algebra $T$. [Adjoining regular coefficients](../../CombUnipotent/LeviExtension/EffectiveRegular.lean)
from $A$ gives a Noetherian algebra $B$ of scalar functions.
This uses finite type of $A$ and $T$ and permits arbitrary relations.

### HW103. Finitely many functions from the given subspace

[Regular vector values](../../CombUnipotent/LeviExtension/EffectiveAmbient.lean)
mean the $A$-span of constants. When $B$ contains all constants
and the value module is finite over its coefficient ring, its
constants have finite $B$-span. The same holds for the span
of any family of regular functions. [The finite choice](../../CombUnipotent/LeviExtension/EffectiveChoice.lean)
takes generators from that very family.

### HW104. Descent to the target

[The two spans](../../CombUnipotent/LeviExtension/EffectiveSpan.lean)
can be ordered with the scalar coefficients from $A$ on the outside.
[The mean of HW97](../../CombUnipotent/LeviExtension/EffectiveMean.lean)
then replaces them by orbit coordinates. If $T$ contains these,
[the finite list](../../CombUnipotent/LeviExtension/EffectiveFinite.lean)
generates over $T$. This applies to any stable space with an
injective common covariance law on the real compact Levi.

### HW105. Finite generation on the semisimple axis

For the [given classical cover](../../CombUnipotent/LeviExtension/EffectiveOrbit.lean)
the inverse conjugation coefficients are regular and the
bilinear entries of the recovered grading give all orbit
coefficients. [The source variables](../../CombUnipotent/LeviExtension/EffectiveSource.lean)
are constants in $B$ by HW101. If these and the two parameters
generate the scalar algebra, [semisimple_symbol_finite](../../CombUnipotent/LeviExtension/EffectiveTheorem.lean)
proves [CF3](ac/compact-generation.md#cf3-a-finite-set-of-covariant-generators)
on the whole effective module for [#580](https://github.com/jiajunma/unipotentrepn/issues/580).

### HW106. Effective and Laurent scalars

[The action on the source](../../CombUnipotent/LeviExtension/EffectiveQuotient.lean)
descends to the quotient by its annihilator.
[The Laurent extension](../../CombUnipotent/LeviExtension/EffectiveLaurent.lean)
adjoins two inverse elements. The original module and its scalar
extension are finite over their respective rings, and the two
generation tests on the coefficient algebra in HW105 hold.

### HW107. From linear variables to the target algebra

[A stable complex space](../../CombUnipotent/LeviExtension/EffectiveStable.lean)
inherits the pointwise module structure from stability under the
individual entries and parameters. [At one](../../CombUnipotent/LeviExtension/EffectiveCoordinates.lean)
the polynomial action by the linear forms surjects onto this
algebra. [Pullback](../../CombUnipotent/LeviExtension/EffectivePullback.lean)
along a surjection preserves finite generation.

### HW108. The unit symbol and the operators at the point

[The actual unit symbol](../../CombUnipotent/LeviExtension/EffectiveUnit.lean)
acts on the original source with a scalar grading term and a
linear variable of the middle block. It is finite on every stable
space of regular covariants. [Comparison at the point](../../CombUnipotent/LeviExtension/EffectivePoint.lean)
applies HW83 to the polynomial action.
[operator_finite](../../CombUnipotent/LeviExtension/EffectiveOperator.lean)
requires an onto section map with the two point relations as kernel
and the displayed action of the derivatives on values.
Checking these facts for the specific charts remains in
[#335](https://github.com/jiajunma/unipotentrepn/issues/335).

### HW109. Inverting the parameter

[laurent_finite](../../CombUnipotent/LeviExtension/EffectivePunctured.lean)
uses the source extended to the full Laurent ring.
[The coordinate formula](../../CombUnipotent/LeviExtension/EffectiveLaurentAction.lean)
on pure tensors puts the parameter on the scalar factor and
the source variable on the vector factor. This completes the
two algebraic applications of HW105 in
[#580](https://github.com/jiajunma/unipotentrepn/issues/580).

### HW110. Restriction on both sheets

[Regular functions](../../CombUnipotent/LeviExtension/RestrictionRegular.lean)
are determined by their values on the full real compact subgroup.
The [vacuum](../../CombUnipotent/LeviExtension/RestrictionVacuum.lean)
has norm one there, including at rank zero.

### HW111. A family separating the lifts

[Matrix pairings](../../CombUnipotent/LeviExtension/RestrictionEntries.lean)
together with the vacuum and its conjugate distinguish all lifts.
[The family](../../CombUnipotent/LeviExtension/RestrictionSeparation.lean)
consists of finite vectors. Complex conjugation and left translation
preserve the generated algebra.

### HW112. Recovering a regular function

[Exact extension](../../CombUnipotent/LeviExtension/RestrictionRecovery.lean)
applies the Haar argument of HW88 to continuous left finite functions.
[The converse](../../CombUnipotent/LeviExtension/RestrictionFinite.lean)
uses the two polynomial summands and the finite orbit of the vacuum.

### HW113. Inverse restriction and translations

[Inversion](../../CombUnipotent/LeviExtension/RestrictionTurn.lean)
exchanges left and right finite vectors.
[Inverse restriction](../../CombUnipotent/LeviExtension/RestrictionComparison.lean)
is therefore a linear isomorphism onto the scalar coefficient
space of [C3](ac/compact.md#c3-compact-finite-normalized-sections).
The statement uses a finite dimensional classical space, the classical
cover and a compact Hausdorff second countable group topology on
its real compact subgroup with continuous matrix and vacuum coordinates.
It requires no connectedness.
