# Cohomology tests for projective maps

[Counting v4, C-6.14](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=48) · [#758](https://github.com/jiajunma/unipotentrepn/issues/758) · [Projective covers](domination.md)

Use the classical topology of complex quasi-projective spaces,
algebraic maps and strata, complex dimensions and cochain
indexing. A shift $[i]$ puts the term of degree $a$ in degree
$a-i$. Coefficients are vector spaces over a field of
characteristic zero. Constructible complexes are bounded
with finite-rank locally constant cohomology sheaves on a
finite algebraic stratification. One can always pass to a
common refinement.

## T1. Compact supports and dual cochains

Resolve a sheaf by the product of its stalks as skyscrapers,
then iterate on cokernels. The augmentation is exact on stalks.
The terms have surjective restrictions and are injective since
stalks are exact and vector spaces split. Totalize bounded-below
complexes with cochain signs. A map from an acyclic complex to
a bounded-below complex of injectives is null homotopic by
successively extending maps from the boundaries. This gives
the derived Hom calculation, and the cone and the two filtrations
of a double complex give the long sequences and spectral sequences
below.

For compact supports use resolutions by sheaves soft on compact
sets. A section over a compact set extends with support in any
given neighborhood. Indeed the preceding terms have this property.
A section is represented near the compact by gluing on a finite
shrinking. Prescribe also zero outside a smaller relatively
compact neighborhood and use surjectivity of restriction.
Here the spaces are locally compact metrizable with countable
bases. In a short exact sequence with soft kernel, compact
sections of the quotient lift. Cover the support by finitely
many closed pieces with local lifts, including a collar on
which the lift is zero. Extend the difference on the overlap
with each new piece using the kernel and subtract it from
the next lift before gluing. The same construction over a
compact set shows that a quotient of soft sheaves by a soft
subsheaf is soft. This proves the resolution rule by dimension
shifting.

One can stop after a finite soft resolution. Here are details
of the dimension bound involved. On a locally closed subset
of $\mathbf R^m$ one can refine an open cover to multiplicity
at most $m+1$. Extend the opens into the ambient space and
take vertex stars of a sufficiently fine locally finite
triangulation of their union. For this, cover the union by
maximal closed dyadic cubes with triple cube inside some
member and side at most one, decreasing the side further
near the complement so that only finitely many cubes touch
any compact subset. One may impose side at most a fixed small
multiple of the infimum on the cube of the distance to the
complement of the best covering open, capped at one. This
positive local scale is Lipschitz, so neighboring maximal
sides have bounded ratio. Subdivide matching faces, then cone
successively from the centers. The small multiple makes each
star lie in a covering open. In the limit of Čech double
complexes with the stalk resolution the positive vertical
cohomology disappears by local exactness. Shrink a locally
finite cover, choose local primitives for the finitely many
intersections at each point and refine by stars. The
horizontal calculation for a flabby sheaf is exact by
successive extension from overlaps. This proves the bound
$m$, also for compact subspaces. The relative bound one
larger for restriction to a compact follows by the long
sequence. A finite affine chart cover gives a common finite
bound. Stop the stalk resolution at the kernel beyond this
bound. The same relative calculation with a collar gives
softness there.

For $Rf_!$ use sections with support proper over the base.
Its stalk at $y$ is compact cohomology on $f^{-1}y$ with the
restricted complex. Indeed a compact fibre section extends
with relatively compact support at chain level and a proper
support missing the fibre misses a neighborhood after restriction
over a compact neighborhood. The resolutions restrict to soft
resolutions on the fibre. Thus pullback commutes with $Rf_!$
in Cartesian squares, and $Rf_!=Rf_*$ for proper $f$.
Successive operations with proper supports compose, since
properness of the composite on a closed support gives
properness there and on its image for the successive maps.
The intermediate terms are soft on compact sets by extension
over the compact part of the support above each compact test.
Tensoring with a complex from the base commutes with this
image by the stalk formula. Projection to one factor now
gives Künneth on products. For a closed part $i$ and open
complement $j$ use the triangle
$$
       j_!j^*F\to F\to i_*i^*F\to j_!j^*F[1]
$$
from the ordinary stalkwise exact sequence.

Write $\mathbb D F$ for the complex given on opens $V$ by
the vector space dual of $\Gamma_c(V,I_F)$ for a bounded
soft resolution. Compact sections glue by the coequalizer
of extension by zero from pairwise overlaps to the direct
sum on a cover. This follows by decomposing over finitely
many closed pieces using extension, inducting on the pieces
also for the relations. Dualizing gives sheaves. Into such
a dual term the Hom from a sheaf $A$ computes the dual of
$\Gamma_c(A\otimes I)$ for the soft term $I$. Check this on
extensions by zero of free constant sheaves on opens, then
present $A$ by two sums of these using all its local sections.
To justify the cokernel calculation, continue the indicated
free resolution as far to the left as necessary. Tensor
each term by $I$. The results are soft by extension by
zero and finite sums on a compact set. Indeed a section
of an extension by zero on a compact set is zero near the
part outside its open. Its support in that compact lies
inside the open and one can extend there with small support.
Dimension shifting through the kernels and the compact
support bound prove vanishing of higher compact cohomology
of $A\otimes I$, for every $A$. This gives exactness of
the compact calculation in $A$ and injectivity of the dual
terms. Consequently
$$
 R\operatorname{Hom}(A,\mathbb D F)
             =R\Gamma_c(A\otimes F)^\vee .
$$
In particular $\mathbb D Rf_!=Rf_*\mathbb D$ by composition
on opens. On an oriented smooth real $m$-manifold,
$\mathbb D L=L^\vee[m]$ for a finite local system. A ball
has compact cohomology a line in degree $m$ by successive
intervals and the endpoint exact sequence, with the
orientation transition. Ordinary cohomology on a box is
that of a point by subdivision into smaller boxes and the
interval contraction applied one coordinate at a time.
These identifications give ordinary biduality there.

## T2. Finiteness and restriction to a general slice

For the projection dropping the last affine coordinate, partition
the base so that the polynomials cutting all strata have constant
degrees or vanish identically, and their distinct roots in the
last coordinate are disjoint moving points with constant
multiplicity and incidence. Use the polynomial Euclidean algorithm
with derivatives and pairwise gcds, splitting whenever a leading
coefficient vanishes. Refine into smooth pieces by the Jacobian
criterion. Locally the roots are sections by simple roots after
removing multiplicities. Motions of finitely many points in small
disjoint discs are realized by homeomorphisms fixed at their
boundaries, using a translation times a cutoff with derivative
norm of the displacement less than one. Thus the line with
its marked points is locally trivial over each piece. On the
punctured part a local system over a contractible parameter
patch comes from one fibre by parallel transport. Its compact
cohomology is finite by orientation duality and retraction to
a finite bouquet of circles. On the sections finiteness is
immediate. Apply T1 and the ordinary cohomology truncations.
Extending by zero from locally closed subsets, iterating these
projections on affine charts of the graph and using the stratum
triangles proves constructibility of $Rf_!F$.

For a smooth dense open $j:U\to Y$ and local system $L$ on
it, $Rj_*L$ is constructible too. Use the alteration $a:X\to Y$
of G4 with boundary a crossing divisor, writing $b:X_U\to U$.
Work on one irreducible component at a time. The unit from
$L$ to $Rb_*b^*L$ followed by the dual of the unit for
$L^\vee$, using orientation duality of the smooth spaces
of equal dimension and properness, is the generic degree.
On a dense open this sums the sheets, and degree-zero maps
of local systems are determined there. Divide by the degree.
Thus $Rj_*L$ is a summand of $Ra_*Rj'_* b^*L$ with $j'$
the crossing complement. The latter extension is calculated
near each boundary point by the cochains of a product of
circles with commuting monodromies. Cut each circle at a
point to get the Koszul complex of the operators $T_i-1$.
This calculation is locally constant along the crossing
strata. Apply the preceding proper image result. Use this
argument for a locally closed stratum inside its closure.

By T1, $\mathbb D$ of $j_!L$ is the ordinary derived direct
image with dual fibre and orientation shift. It preserves
constructibility by the finite stratum filtration. The
evaluation map $F\to\mathbb D\mathbb D F$ is an isomorphism.
It suffices to treat $j_!L$ as above, hence by the same
proper summand argument a crossing pair. The compact
cohomology of $Rj'_*b^*L$ on a small open polydisc centered
on the boundary vanishes. In one punctured factor compute
it by restriction from the closed disc to its outer circle.
The map is an isomorphism by radial retraction on the punctured
part. The calculation works with all remaining parameters
by the commuting circle complexes. Thus the second dual
has zero stalk at the boundary and the assertion follows
by T1 on the open. Now $f^!=\mathbb D f^*\mathbb D$ is
right adjoint to $Rf_!$ by the tensor formula of T1. Dualize
the open and closed triangle to obtain the one with $i_*i^!$
and $Rj_*j^*$. We suppress $R$ on derived operations when
no individual cohomology sheaf is specified.

For a general hyperplane section $h$ in a projective embedding,
the Thom map $h^*F[-2]\to h^!F$ is an isomorphism for any
fixed finite list of constructible complexes. Reduce to
extensions by zero from smooth strata and their duals.
Take the above alterations on projective closures. Avoid
tangencies on the smooth pieces, on the sources and on
their crossing intersections. This is possible also for
pullbacks of hyperplanes by a morphism. Partition the
domain into smooth pieces mapping submersively to smooth
locally closed images. On a dense open of each irreducible
piece this follows by independence of differentials of a
transcendence basis in characteristic zero. Continue on the
complement. Use the incidence dimension argument of G3 on
the images. On a transverse section the punctured-disc
calculations commute with restriction and the oriented
normal disc gives the shift by two. The Thom map is cup
product with the pulled back relative disc class, so is
compatible with proper image by the projection formula.
Proper base change and its dual transfer the result to
the summand. One can restrict to open subspaces and repeat
on successive general cuts. For general fibres of a map to
a smooth base the same argument works with twice the base
dimension as shift. Discard images of pieces not dominating
the base. In particular a constructible complex and its
dual can be sliced simultaneously.

## T3. The affine vanishing test

Write $F\in {}^pD^{\le0}$ when
$\dim\operatorname{supp}\mathcal H^q F\le -q$ for each $q$,
using dimension of the closure and ignoring empty supports.
Write $F\in {}^pD^{\ge0}$ for the dual condition on
$\mathbb D F$. Then
$$
 F\in{}^p D^{\le0}
 \quad\Longleftrightarrow\quad
 H^k(V,F)=0\qquad(k>0,\ V\text{ affine open}).
$$

An ordinary constructible sheaf with support of dimension
$d$ on an affine has no cohomology above $d$. Restrict to
the closed support and project finitely to affine $d$-space
as in G3, treating components of smaller dimension by a
common finite projection. Proper base change gives no
higher images. On affine space enclose the exceptional
set for local constancy in a hypersurface made monic in
the last variable by a linear change. Ordinary projection
along that variable has constructible cohomology sheaves
in degrees at most one. Indeed compactify the line. At
infinity over a small base neighborhood the sheaf is locally
constant on the product with a punctured disc, since the
roots are uniformly bounded. The ordinary direct image
to the completed line thus commutes with restriction to a
base fibre and is constructible. The completed projection
is proper. On an affine line inject the sheaf modulo its
punctual kernel into the ordinary direct image sheaf from
the unmarked open with punctual cokernel. The only possible
obstruction to vanishing above degree one for this direct
image sheaf is the degree-two cokernel of
$$
 H^1(\mathbf A^1\setminus S,L)
       \to\bigoplus_{s\in S} L_s/(T_s-1)L_s
$$
by the two-row truncation for the derived image. This map is
onto since the puncture loops are free generators. Assign
arbitrary values on those generators in the bouquet cochain
complex. This proves the projection bound and then the
dimension bound by induction. Apply the cohomology-sheaf
spectral sequence for the forward implication.

Conversely the vanishing passes to $h^*F[-1]$ for a general
hyperplane in an affine chart. For an affine open $V$ in
that chart use the support sequence for $V\cap h$, whose
complement is principal affine, and T2. Vanishing in degrees
$k,k+1$ on the complement and on $V$, respectively, gives
vanishing in degree $k$ on the cut for the shifted complex.
For iterations it suffices to keep principal opens, which
lift from the cut. If
$a=\max_q(q+\dim\operatorname{supp}\mathcal H^qF)>0$,
take a support of dimension $d$ attaining it and cut $d$
times so a point of its dense stratum survives in the
chart. General complementary sections meet this stratum
in a nonempty finite set. For existence use a finite linear
projection as in G4 with the excluded subsets and branch
of smaller dimension, then openness of transverse incidence.
After the shifts the maximum is at most $a$ and the degree
$a$ sheaf has nonempty finite support. Its sections survive
in total degree $a$ on the affine cut. There is no incoming
differential, and all outgoing targets have total degree
$a+1$, zero by the first dimension bound. This contradicts
the iterated vanishing.

An affine map therefore preserves $ {}^pD^{\le0}$ by ordinary
derived image. Test over the affine opens of the target.
Constructibility follows by T1 and T2 by duality. Its
proper-support image preserves $ {}^pD^{\ge0}$ by the same
duality. The dual affine test uses compact cohomology and
negative degrees.

## T4. The heart and the boundary tests

Here are the gluing details for the two conditions in T3.
Use $D^{\le a}_p=D^{\le0}_p[-a]$ and likewise for the
lower bound. On a smooth open of dimension $d$ where the
cohomologies are local systems the conditions are the ordinary
ones shifted by $d$. On successively closed pieces test the
upper condition with $i^*$ and the lower with $i^!$, by T2.
Orthogonality from degrees $\le0$ to degrees $\ge1$ follows
on the open by ordinary orthogonality, then on its complement
by the first triangle of T1 and adjunction.

For truncation first take the fibre $F'$ of
$F\to j_*\tau_{\ge1}^p j^*F$ on this open. Next take the
fibre $F''$ of $F'\to i_*\tau_{\ge1}^p i^*F'$ on the closed
complement, by induction. Then $F''$ passes the upper test
and the cone of $F''\to F$ is an extension of the two
displayed targets in degrees $\ge1$. Indeed $i^!j_*=0$
by adjunction, and $i_*$ preserves both bounds. This is the
truncation triangle. Orthogonality in adjacent degrees makes
its maps unique and functorial by the Hom long sequences.
The construction is bounded by the finite strata and the
finite cohomology ranges. We use $P_i F={}^p\mathcal H^i F$
for the single layer, shifted to the heart.

For precision, truncating the cone of a map of heart objects
in degrees $-1,0$ gives its kernel and cokernel. Test the two
universal properties with the Hom sequences and orthogonality.
The cone of the resulting kernel map is in the heart and is
also the fibre of the cokernel map, by the cone triangle for
the composite. This proves that coimage is image. The same
calculation on a triangle in successive degrees gives the
long exact sequence of layers. Explicitly, truncate the first
object on the upper side at $i$, the third on the lower side
at $i$, and compute the connecting arrow on the two adjacent
layers by the induced map of truncated cones. The kernel
and image calculations reduce to those for the cone in
degrees $-1,0$ after shifting. In particular the heart is
abelian, with short exact sequences given by triangles
in it. By duality of the two tests $\mathbb D$ preserves the
heart and exchanges layers $i,-i$.

For the inclusion $j$ of a dense smooth stratum, the middle
extension of a local system $L[d]$ is
$$
 \operatorname{im}\big(P_0 j_! L[d]\longrightarrow P_0 j_* L[d]\big).
$$
The source has no quotient supported on the boundary and
the target has no subobject there by adjunction and the
bounds on $j_!,j_*$. A heart extension with neither has to
be this image, by applying the two adjunction maps to the
identity on the open. Maps between such extensions are
uniquely determined by and extend the maps on the open.
Equivalently the upper and lower tests on the boundary
are strict, since $P_0i^*$ and $P_0i^!$ give the largest
boundary quotient and subobject by adjunction. We denote
this extension, pushed from its closed support, by
$\operatorname{IC}(L)$. It is simple for irreducible $L$.
On refining the open by deleting smaller strata in its
smooth locus the smooth extension already passes the strict
tests, by its dimension and the same test for its dual.

All heart objects have finite length. Take a composition series
of the finite rank local system on a dense open and lift an
irreducible subobject by the map from its $P_0 j_!$. Its
image has the corresponding simple middle extension as
quotient with boundary kernel, by mapping further to the
ordinary extension from that subobject, or equivalently by
restricting the adjunction map to $P_0 j_*j^*F$. The boundary
kernel has finite length by induction. Repeat on the quotient,
which loses positive open rank, and finally on the closed
complement. Thus the displayed simples exhaust the list.
All these identifications commute with isomorphisms, including
actions permuting components.

## T5. Cutting and pulling

By T2, for a general hyperplane $h$ the functor
$h^*[-1]$ preserves both bounds on a given finite list of
complexes and their truncations. For the upper test the
dimension of each nonempty section drops by one. For the
lower test commute duality with that shifted pullback.
This proves commutation with layers, including middle
extension by the strict tests. More generally a smooth
pullback of relative dimension $e$ shifted by $[e]$
preserves the bounds and middle extension, by product
coordinates. For $P$ in the heart on a projective space
or projective subvariety, the exact sequence for its
hyperplane complement and the dual affine test give
$$
 H^j(Y,P)\to H^{j+1}(D,h^*P[-1])
$$
an isomorphism for $j<-1$ and an injection for $j=-1$.
The dual map in complementary degrees is Gysin. Restriction
followed by Gysin is cup product by the section class, since
both use the relative oriented class of the same normal
disc. Multiple transverse cuts give the corresponding
product. We use first Chern classes with this convention.
On local nonvanishing frames the changes of logarithms of
the transition functions on triple overlaps, divided by
$2\pi i$, compute this class. For a zero divisor the local
argument winds its vanishing order times around its normal
disc. This proves both the section formula and additivity
on tensor products.

For $p:Y\times\mathbf P^b\to Y$ the functor $p^*[b]$ on
the heart is fully faithful. Indeed
$Rp_*p^*A=\bigoplus_{j=0}^b A[-2j]$ via the hyperplane
powers. Filter projective space by the linear subspaces
to obtain one compact cell in each even degree. Transverse
linear sections give integral one for the last power,
so the powers are bases. This proves the formula by T1.
In degree zero only $j=0$ contributes to adjunction by
orthogonality. Simple objects stay simple by the strict
tests and connectedness of the fibre. For a heart object
$Q$ on the product set $LQ=Rp_*Q[-b]$. This is left
adjoint to $p^*[b]$ by orientation and T2, so preserves
upper bounds. In particular
$$
       \operatorname{Hom}(Q,p^*A[b])
                 =\operatorname{Hom}(P_0 LQ,A)
$$
for $A$ in the heart. If $Q$ is semisimple its sum of
simple factors from $Y$ is therefore
$p^*(P_0 LQ)[b]$. Indeed these factors give the stated
quotient by the product formula, and applying adjunction
to the complementary sum gives zero. The dual statement
holds for the subobject.

## T6. Filtrations and Lefschetz splitting

Let $C$ be bounded with an operator $e:C\to C[2]$ such
that $e^j:P_{-j} C\to P_j C$ is an isomorphism for $j>0$.
Then $C$ splits into the shifted layers. Here is a direct
argument valid also for ordinary cohomology sheaves. Let
$-a,a$ be the extreme degrees with $a>0$ and abbreviate
the layers to $P_i$. Form an inclusion of the bottom by
truncation and a projection onto the top by truncation.
The composite through $e^a$, with shifts, is the given
isomorphism. Thus the bottom has a retraction defined by
$e^a$ and the top has a section defined by $e^a$. The
composite from bottom to top without $e^a$ is zero.
Subtract the bottom component from the section of the top
to make these two splittings orthogonal as inclusion and
projection pairs. An inclusion with retraction splits off
by its cone triangle, since the connecting morphism is
zero by the retraction. Remove both ends. On the remainder
project $e$ back to the remainder. On layers every power
tested by the shorter Lefschetz identities passes only
through retained degrees, so the identities persist.
Induction proves the assertion.

Apply any additive cohomological functor to the truncations,
using all output degrees. Its filtration by the images
through index $i$ has graded terms the functor on $P_i[-i]$.
This follows from the splitting and functorial truncation.
