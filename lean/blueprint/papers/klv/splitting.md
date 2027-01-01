# Splitting a projective image and fixing its signs

[Counting v4, C-6.14](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=48) · [#758](https://github.com/jiajunma/unipotentrepn/issues/758) · [Cohomology tests](sheaves.md) · [Weights](weights.md)

We give the projective argument for use on finite covers of
orbit closures. It follows the method of [de Cataldo and
Migliorini](https://arxiv.org/abs/math/0306030), with the
universal hyperplane as in [Williamson, §3](https://arxiv.org/abs/1603.09235).
We recover the middle signs by rescaling the entire filtration.
All the statements below concern the classical topology.

## P1. The induction and the two operators

Let $f:X\to Y$ be projective with $X$ smooth projective
of pure dimension $n$, $Y$ projective, and put
$$
 C=Rf_*\mathbf Q_X[n],\quad P_i={}^p\mathcal H^i C,\quad
 H^t=H^{n+t}(X),\quad
 H_{i,j}=H^j(Y,P_i).
$$
Use on $H^t$ the increasing filtration $F_i$ by images of
perverse truncations through $i$. In this proof $F_i$ denotes
this filtration only. Write $\eta$ for a very ample class
on $X$ and $\beta$ for the pullback of such a class on $Y$.
The assertion includes
$$
 \eta^i:P_{-i}\simeq P_i,\quad
 C\simeq\bigoplus P_i[-i],\quad P_i\text{ semisimple}.
 \tag{K5}
$$
The first isomorphism is for $i\ge0$. It implies the second
by T6. In particular $\operatorname{gr}_i H^{i+j}=H_{i,j}$.
On this bigraded space $\eta$ raises the first index by two
and $\beta$ the second by two. Indeed a degree-two map sends
truncations to the truncations two places higher and a
base class acts already on each truncation. They commute.
The assertion also includes the following global conclusions.

* The filtration is by Hodge substructures. The pairing on
  opposite bidegrees induced by integration is perfect.
* Each operator gives the power isomorphisms in its own index.
  For $i,j\ge0$ the space in $H_{-i,-j}$ killed by both
  $\eta^{i+1}$ and $\beta^{j+1}$ has the positive primitive
  sign (K1) in degree $k=n-i-j$, with multiplier
  $\eta^i\beta^j$ in place of $\omega^{n-k}$.

For the pairing assertion once the splitting holds, duality
identifies the orthogonal of $F_i$ with $F_{-i-1}$ in
complementary total degree. Indeed duality reverses the
truncation arrows and indices of layers, commutes with
proper image and pairs the cohomologies perfectly by T1.
Splitting gives equality of the annihilators including their
dimensions. Both operators are self-adjoint under this pairing.

Use induction in lexicographic order on
$$
  r=\dim(X\times_Y X)-n,\qquad \dim f(X).
$$
For a nonempty source $r\ge0$ by the diagonal. In fact
$r$ is the largest nonzero perverse index. Partition the
image by fibre dimensions $e$ and refine to smooth connected
strata. Over one of dimension $s$ the upper bound is
$2e+s-n$ by T1 and T3, attained by top cohomology of
the projective fibre. The latter is dual to top homology,
which is nonzero by the classes in H5. The dimension formula
on the fibre product gives exactly the maximum of these
bounds. The bound is also at most $n$, and negative degrees
are controlled by duality. For image of dimension zero
the assertion is H2 and ordinary splitting over points.
Disjoint components and the zero complex are allowed.

## P2. The relative power isomorphisms

If $r=0$ there is nothing to prove about opposite perverse
indices. Otherwise embed $X$ by $\eta$ into $\mathbf P^d$.
Let $S$ be the dual projective space, let $H$ be the incidence
hypersurface of $X\times S$, and
$g:H\to Y\times S$ the induced map. It has smooth projective
source of dimension $n+d-1$, a projective bundle over $X$.
In the incidence fibre product over $Y\times S$, over two
distinct points of an $f$-fibre the hyperplanes containing
both have dimension $d-2$ or form the empty set. Over the
diagonal they have dimension $d-1$. Thus the new defect is
at most $\max(r-1,0)$. Use all assertions of P1 for $g$.

Put $p:Y\times S\to Y$, $B=p^*C[d]$ and
$A=Rg_*\mathbf Q_H[n+d-1]$. Restriction $B\to A[1]$
on layers gives
$$
 p^*P_j[d]\longrightarrow Q_{j+1},
 \qquad Q_a={}^p\mathcal H^a A .
$$
It is an isomorphism for $j<-1$ and injective for $j=-1$.
Indeed in the restriction triangle the preceding term is
the image with proper supports from the complement of the
incidence in $X\times S$, with the smooth dimension shift.
That map to $Y\times S$ is affine. Embed the graph over
$Y$ by the chosen projective coordinates and take the
complement of the universal relative hyperplane, an affine
bundle before intersecting the closed graph. Now apply T3.
The dual Gysin map is an isomorphism or surjection in the
opposite indices.

For $a>0$ compose the restriction from index $-a-1$ with
$\eta^a:Q_{-a}\to Q_a$ and Gysin to index $a+1$.
On $H$ one may use the restriction of $\eta$ from $X$
here. Adding the hyperplane from $S$ makes the class very
ample, with no change on the leading relative operator since
the added class preserves the truncation index. The composite
is the pullback of $\eta^{a+1}$ on opposite layers of $C$.
Indeed the incidence equation has class $\eta$ plus the
class from $S$, and one uses T5 and the projection formula.
All three maps are isomorphisms. This proves the relative
claim except for the power one, and proves semisimplicity
outside indices $0,\pm1$ by T5.

To settle power one we identify the whole constant part
of $Q_0$ along $S$. Use $L=Rp_*[-d]$ as in T5. By splitting
$A$ and semisimplicity of its layers,
$$
 [P_0 L A]=[P_0 L Q_0]
                   +\sum_{m=1}^d [P_{2m+1}]
$$
in the group of finite length objects, where $P_0$ on
a complex means taking its zeroth perverse layer. Negative
layers contribute nothing by the upper bound for $L$.
For positive layers use $Q_j=p^*P_{j+1}[d]$ by Gysin
and the product formula in T5. On the other hand projection
$H\to X$ with its hyperplane powers from $S$ gives
$$
               LA=\bigoplus_{m=0}^{d-1} C[-1-2m].
$$
This projective bundle formula follows on stalks by T5.
Since $2d+1>n$ and the powers already proved identify
the opposite terms above one, we obtain
$[P_0 L Q_0]=[P_{-1}]$. The injection from $p^*P_{-1}[d]$
lands in the sum of the constant simple factors of $Q_0$
and fills it by T5 and equality of lengths. Dually the
surjection to $p^*P_1[d]$ identifies that same direct
summand. There are no maps between it and the complementary
simple factors. Thus the composite is an isomorphism, which
is exactly the missing power by the same incidence calculation.
We have semisimplicity also for both extreme indices $\pm1$.
Apply T6. Only semisimplicity at index zero and the global
assertions remain.

## P3. The absolute power isomorphisms

Cut $Y$ by a general hyperplane $D$ for the chosen class,
and $X$ by its inverse image $X_D$. One can take the smooth
$X_D$ and all the transverse cuts of T2 at once. Applied
also to the fibre dimension pieces of P1, this gives defect
at most $r$ and smaller image dimension. Empty sections
give zero. By proper base change and T5, restriction on
$H^t$ preserves the filtration with target $H_D^{t+1}$
and on the graded terms is
$$
             H_{i,j}\to (H_D)_{i,j+1}.
$$
It is an isomorphism for $j<-1$ and injective for $j=-1$.
Gysin is its transpose. These maps commute with the
relative operator, and restriction commutes with the
two cup operations by their definitions.

First $F_i H^t$ is a Hodge substructure. Start at the top
of the filtration. For $i>t$ one has
$$
 F_{i-1}H^t=F_i H^t\cap
             \operatorname{res}^{-1}(F_{i-1}H_D^{t+1})
$$
by the injection just proved. Use induction on the cut and
holomorphic pullback in H2. This gives every index down
to $t$. Apply the same argument in degree $-t$ and take
orthogonals by P1 to get the remaining indices. Thus cup
operators have type $(1,1)$ in the associated graded, with
the same type tests for restriction and the duality pairing.

For $j>1$ factor $\beta^j$ on $H_{i,-j}$ into restriction,
the power $j-1$ on the cut and Gysin. All three are
isomorphisms by T5 and induction. To prove injectivity for
$j=1$ use the relative strings. The power isomorphisms for
$\eta$ give a decomposition into such strings, by splitting
$H_{-a,b}$ into $\eta H_{-a-2,b}$ and $\ker\eta^{a+1}$
there. Indeed the restriction of $\eta^{a+1}$ to the first
summand is an isomorphism onto $H_{a+2,b}$. Transport to
positive indices by the powers. Since $\beta$ commutes with
$\eta$, its kernel is a sum of the corresponding string
pieces. We need only test a class $x$ of a single type in
$H_{-a,-1}$ with $\eta^{a+1}x=\beta x=0$. On the cut
the restriction is doubly primitive of bidegree $(-a,0)$.
Its pairing with its conjugate multiplied by $\eta^a$ on
the cut is the pairing on $X$ with multiplier
$\eta^a\beta$, hence zero. These are pairings of graded
terms by restriction and Gysin. The sign assertion on the
cut forces zero restriction and then $x=0$. By duality
and the relative power isomorphisms the opposite dimensions
agree. This proves the absolute assertions on powers.

## P4. Rescaling the pairing

Choose a real splitting by types of the filtration of each
$H^t$. Such complements exist by choosing complements in
each complex type with conjugate choices, using real ones
on equal indices. Identify the result with the bigraded
space. For $\epsilon>0$ let $S_\epsilon$ multiply the
piece of first index $i$ by $\epsilon^{-i}$. Transport
the operators, forms and type decompositions by this
isomorphism. As $\epsilon$ tends to zero the transported
Lefschetz operator
$$
 S_\epsilon(\beta+\epsilon^2\eta)S_\epsilon^{-1}
                       \ \longrightarrow\ \beta+\eta
$$
on the associated graded. In fact $\beta$ raises the
filtration by at most zero and $\eta$ by at most two.
The transported integration pairing on indices $i,i'$
is multiplied by $\epsilon^{i+i'}$. For $i+i'<0$ the
pairing already vanishes by P1. Thus the limit is precisely
the perfect opposite-index pairing.

Both separate string decompositions apply simultaneously
by P3 since the operators commute and each primitive kernel
and each power image is preserved by the other operator.
More explicitly the $\eta$-string splitting used in P3
is functorial for $\beta$. Hence the isomorphisms by
$\beta$ and their inverses preserve the primitive factors
and one splits those again. Each resulting rectangle is
generated by a vector of bidegree $(-i,-j)$ as in P1 with
powers $0$ through $i$ and $0$ through $j$. On a string
of length $i+1$ define the lowering operator by
$e^r x\mapsto r(i+1-r)e^{r-1}x$. The sum of the two
lowering operators and the sum of the raising operators
satisfy the same commutator law for total degree. To see
the diagonal power isomorphisms without a decomposition
assumption, put an auxiliary positive inner product on
each rectangle, with the two lowering operators adjoint
to the two raising operators. Use orthogonal powers with
successive squared norm ratios $r(i+1-r)$ and the analogous
second ratios. The string argument of H2 applies to the
sum, giving the power isomorphisms for the limit.

In degree $n-a$ the primitive kernel of the power $a+1$
therefore has constant dimension up to the limit. For
positive rational $\epsilon$ the original class is a
positive multiple of a very ample class, and at zero
the limit operator has the same ranks by the power
isomorphisms. Indeed in that degree the power $a+1$
maps onto degree $n+a+2$ by using the image of the
first power from degree $n-a-2$. This holds type by type
as well. A nonzero maximal minor gives continuous local
bases of the kernels by elimination. The H2 sign is
therefore nonnegative in the limit. Its form on the limit
primitive space is nondegenerate. The power $a$ gives
a perfect pairing on that degree, and its restriction
to the image of the first power is nondegenerate by
the power $a+2$. The orthogonal complement is exactly
the primitive kernel. The type pairings are perfect by
the same calculation, so the limit sign is positive.
For a doubly primitive vector of degree $n-i-j$, the
diagonal power $i+j+1$ kills it and the power $i+j$
is $\binom{i+j}{i}\eta^i\beta^j$ on it. The binomial
is positive. This proves all the sign assertions of P1,
including the middle pair $(0,0)$.

## P5. Point summands

Let $y$ be a point, $i_y$ its inclusion and $Z=f^{-1}y$.
We prove that
$$
 H^0(i_y^!P_0)\longrightarrow H^0(i_y^*P_0)
 \tag{K6}
$$
is an isomorphism. First restriction
$H_{0,0}\to H^0(i_y^*P_0)$ is onto. Over an affine open
$V$ containing $y$, restriction is onto by T3 applied to
extension by zero of $P_0$ from $V\setminus\{y\}$. It passes
the upper test by its stalks. Use one splitting of $C$ as
in P2 throughout restriction to $V$ and the point. Thus
the entire point summand in question lies in the image
of $H^n(f^{-1}V)\to H^n(Z)$. By (K4) it lies in the image
from $H^n(X)$. Projecting on the $P_0$ summand proves the
assertion. The splitting used here need not be Hodge.
In fact $H^0(i_y^*C)$ has no filtration terms below
index zero, by the upper test at a point. Thus on
$F_0H^0$ the map into $H^n(Z)$ factors through $H_{0,0}$
and has image in the indicated zeroth graded term.
Its kernel modulo $F_{-1}$ is a Hodge substructure by
P3 and H7.

Dually $H^0(i_y^!P_0)$ injects into $H_{0,0}$ with image
$B$ a Hodge substructure, the orthogonal of that kernel.
The composite with restriction is (K6). We show the
pairing on $B$ is nondegenerate. First $\beta B=0$ since
the base class restricts to zero at a point and the map
from cohomology with supports is linear for base classes.
The graded image of
$$
       \bigoplus_i H^0(i_y^!P_i)\to\bigoplus_i H_{i,0}
$$
is a sum of relative strings. Indeed the natural map
commutes with $\eta$, both sides have all opposite-power
isomorphisms by P2, and those isomorphisms also restrict
to isomorphisms of the images. Hence the primitive
splitting of P3 preserves these images. The induced
projections of $H_{0,0}$ to string middles preserve
types, being compositions of powers and inverse powers
with total index change zero. Each resulting part of
$B$ lies in a middle $\eta^a$ of a string starting at
$(-2a,0)$, with primitive source killed also by $\beta$.
For the last assertion commute $\beta$ with the splitting
and use injectivity of $\eta^a$ on that starting space.
Middles of different lengths are orthogonal by moving
powers onto the shorter primitive vector. On one length
the pairing is the primitive pairing with multiplier
$\eta^{2a}$. Each part is a real Hodge subspace, so P4
gives nondegeneracy on it. This proves the assertion on
$B$, hence (K6) by duality. The zero space causes no
exception.

The source of (K6) gives the largest point subobject,
and the target the largest point quotient, by T4.
Since their composite is an isomorphism the point term
splits off, and the complement has both boundary tests
strict there.

## P6. Splitting by support

For each smooth piece $S$ of dimension $s$ adapted to the
stalk and costalk cohomologies of $P_0$, make it closed
by removing its boundary temporarily. The corresponding
map of local systems
$$
 \mathcal H^{-s}(i_S^!P_0)\longrightarrow
                   \mathcal H^{-s}(i_S^*P_0)
$$
is an isomorphism. To check it take $s$ successive general
hyperplanes of the original projective base. They meet
the piece transversely at points and one can test every
connected piece in this way by T3. Take the cuts also
general for the complementary triangles of T2, extended
to the projective closures. This identifies the restriction
of both sides with the point tests of the shifted pullback.
In detail, ordinary restriction commutes with restriction
to the piece, and with the ordinary extension from its
complement by the crossing calculation in T2 applied
to that extension. The latter assertion for a general
open and a constructible input follows by resolving the
input in triangles by ordinary images of local systems from
its strata. Use the second open and closed triangle of T2
and decrease the dimension of the complement. Composition
of ordinary images then reduces to T2. Take the fibre of
restriction to that complementary extension for the costalk
assertion. The shift is $[-s]$ throughout. By T5 the sliced
layer is the zeroth layer of the projective map with
smooth sliced source. P5 applies there. For $s=0$ it
applies directly.

On an open union of strata add one closed stratum at a
time to the already treated larger-dimensional part.
The indicated largest subobject and quotient there
are the same, so that the term on the newly added
stratum splits off. The rest is the middle extension
of the old restriction by T4. Since middle extension
commutes with direct sums, the result on the whole
space is a sum of middle extensions of local systems.
At this stage the local systems on supports need not
yet have been split into irreducibles.

## P7. Fixed vectors of a smooth family

Let $b:T\to S$ be a smooth projective map over a smooth
connected quasi-projective base, and $V=H^k(T_s,\mathbf Q)$.
The action by continuation around loops on $V$ is semisimple.
Here are the details, including the fixed-subspace argument.
Over a small coordinate ball the map is smoothly trivial
by lifting the radial paths with a horizontal complement
to the tangent of the fibres. Properness over the closed
small ball permits the ordinary differential equations to
be solved for their entire intervals. The cohomology sheaves
are thus local systems. The fibrewise ample class gives
the opposite power isomorphisms of H2 in ordinary degrees
centered at the relative dimension. Hence T6 for the
ordinary truncations gives
$$
 H^k(T)\ \longrightarrow\ H^0(S,R^k b_*\mathbf Q)
                          =V^{\pi_1(S,s)}
$$
surjective. This is evaluation of the global class on
the fibres, since all summands of positive base degree
restrict trivially at a point. Work componentwise for
different relative dimensions. By H7 the image at $s$
is a Hodge substructure. Here it suffices that $T$ is
smooth, using the first assertion of H7. Apply the same
argument to every fibre power over $S$ and use the
Künneth decomposition by degrees, which respects types
and monodromy, to get the same conclusion on tensor powers
of $V$.

Let $W$ be any rational invariant subspace of dimension
$h>0$, and $w$ the top wedge of a lattice basis there.
There is an invariant full lattice in $V$ from integral
cohomology modulo torsion, finite by the finite convex
cover in H4. Its intersection with $W$ is full, so each
monodromy acts on $w$ by $\pm1$. Thus $w\otimes w$
is invariant in the tensor power of degree $2h$ via
antisymmetrization. The operator $J$ acting by $i^{p-q}$
on each type is real, and $J^{\otimes 2h}$ preserves
the invariants by the preceding Hodge-subspace calculation.
Consequently $(Jw)\otimes(Jw)$ is invariant as well, where
$J$ on a wedge denotes its exterior power. Its line
determines $JW_{\mathbf R}$ by wedge annihilation.
This real subspace is invariant. The polarization on the
whole fibre given by H2 is monodromy invariant, since
transport preserves the ample class, cup product and
orientation. With the sign convention for that polarization
the pairing between $W_{\mathbf R}$ and $JW_{\mathbf R}$
is perfect by positivity. Thus the perpendicular of
$JW_{\mathbf R}$ for it is an invariant complement to
$W_{\mathbf R}$. Existence of an equivariant retraction
onto $W$ is a system of rational linear equations. Only
finitely many independent equations occur, so a real
solution implies a rational one. This proves complete
reducibility. The same statement holds over $\mathbf C$.
For example take the finite dimensional rational algebra
spanned by the monodromy. It embeds as a left module
in a sum of copies of $V$ by evaluation on a basis. A
submodule in a finite sum of simples has a complementary
sum of simple summands by adjoining independent summands
until none remains. Thus the left regular module is
semisimple, and its endomorphisms, the opposite algebra,
are a product of matrices over division rings by the
kernel and image test on simples. The regular trace pairing is
nondegenerate on each simple matrix block over a division
algebra in characteristic zero. A nonzero entry can be
multiplied back to a diagonal matrix unit for this test.
The trace form stays nondegenerate after extension, so
a nilpotent radical there is impossible. Indeed the common
annihilator of the simple modules lowers any composition
series of the regular module, hence is nilpotent and pairs
to zero with the whole algebra. If this annihilator is
zero, evaluation on finitely many vectors of simple modules
embeds the regular module into their sum, and all finite
modules are semisimple as quotients of finite free modules.

## P8. The local systems on the supports

Take a local system from P6 on a connected smooth stratum
$S$ of dimension $s$. After shrinking it we can choose a
smooth algebraic family of transverse projective cuts by
$s$ hyperplanes through its moving point $y$. To see this
take the incidence of hyperplanes containing $y$ in each
slot. It is a product of projective bundles over $S$.
The open conditions on general cuts in P6 meet this
incidence since general cuts meet the dense stratum and
are transverse there. Shrink to a trivializing open and
take constant coordinates through one such point in the
open conditions, then shrink again. The total inverse
images of the cuts in $X$ now form a smooth projective
family $b$ over the shrunken stratum. Smoothness follows
from independence of the differentials in the $X$
variables at every common zero. Its degree $n-s$
local system maps by restriction to the local system of
degree $n-s$ of $f^{-1}y$. Compose with the projection
to the summand $\mathcal H^{-s}(i_S^*P_0)$ given by a
splitting of $C$. All maps are maps of local systems by
base change. On each fibre the composite is onto by P5
on the cut. Indeed the restriction of the chosen splitting
shifted by $[-s]$ is a splitting of the sliced layers by
T5, and P5 works with every such splitting. Contributions
from larger supports in that degree vanish by T4.

Thus the desired local system is a quotient of a semisimple
one by P7. Shrinking discarded no monodromy. Every loop
in the smooth stratum is homotopic to one missing a closed
algebraic set of positive codimension, with the basepoint
kept in the open. Subdivide the loop into coordinate balls
and move the intermediate vertices and arcs slightly.
The bad choices of endpoints of a segment meeting a smooth
piece of real codimension at least two have measure zero,
by parameterizing the intersection and the segment parameter
in the open interval. Use a finite smooth partition and keep
the arcs inside the original balls. This proves surjectivity
on fundamental groups. The local system on $S$ is therefore
semisimple. T4 gives semisimplicity of its middle extension,
completing (K5) and the induction.

We will also use splitting and semisimplicity for a projective
map from a smooth quasi-projective source over a quasi-projective
base. Take a projective graph closure over a projective
compactification of the base, then a smooth projective
alteration by G4. Over the original base the graph closure
has acquired no points by properness. The original shifted
constant sheaf splits off the image from the alteration
by the proper degree argument in T2. Restrict (K5) to the
open. Each restricted simple either vanishes or is still
simple by the strict tests and the preceding surjectivity on
fundamental groups. A retract of a sum of shifted semisimple
layers is such a sum. In fact its endomorphisms are triangular
by T4, with a nilpotent strictly triangular ideal. An idempotent
$e$ is conjugate to its diagonal $d$, since
$ed+(1-e)(1-d)$ is one modulo that ideal and intertwines
$d$ with $e$. This proves the required version with no
compactness assumption on the base.
