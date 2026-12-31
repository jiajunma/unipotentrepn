# Flag pairs and the top-dimensional cycles

[Counting v4 §3.7](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=24) · [#176](https://github.com/jiajunma/unipotentrepn/issues/176) · [Orbital numerators](orbits.md) · [PolynomialSpringer](../../../CombUnipotent/Annihilator/SpringerSpace.lean)

We use the normalization of [Hotta's polynomial construction](https://doi.org/10.2748/tmj/1178228903).
The incidence with two flags also occurs in the
[equivariant theory of Steinberg varieties](https://arxiv.org/abs/1302.4530).
We construct only the operators on coherent classes needed for
the polynomial statement. The regular bimodule calculation by
fixed point evaluation below takes no Springer label or
decomposition theorem as input.

## S1. The two flag projections

Use the connected adjoint group $G$ of the semisimple part of a
complex reductive Lie algebra $\mathfrak g$. Write $B=T U$ for a
positive Borel, $\mathfrak n=\operatorname{Lie}U$,
$X=G/B$, $N=\dim\mathfrak n$, and $W$ for the Weyl group.
Use the invariant form of O1 on the Lie coordinates. A central
coordinate vanishes identically on all nilpotent points. The
character lattice of the adjoint torus contains every root.
Write $F$ for a Borel flag, $\mathfrak n_F$ for its nilradical.
Let
$$
 M=\{(x,F):x\in\mathfrak n_F\},\qquad
 Z=\{(x,F,F'):x\in\mathfrak n_F\cap\mathfrak n_{F'}\}.
$$
Take the reduced varieties. $M$ is the vector bundle
$G\times^B\mathfrak n$ of dimension $2N$. Regard $Z$ inside
$M\times X$ or $X\times M$, with the same $x$ in both pictures.
The diagonal torus acts on all these varieties.
An additional torus can multiply $x$ by a scalar.

Use the root charts and double-coset calculation of Casian F2.
Here is the fine structure needed. The orbits in $X\times X$
have representatives $(B,\dot w B)$ with $w\in W$ exactly once.
Indeed in $B\dot wB/B$ the first entries of the positive
root product can be taken from the set
$$
   D_w=\{\beta>0:w^{-1}\beta<0\}.
$$
The complement and this set are separately closed under root
addition when the sum is a root. The subgroup on the complement
is the unipotent part of $B\cap{}^w B$, by taking the logarithm
on the unipotent group and intersecting the positive root spaces.
The complement factors at the right and the torus are absorbed
by the stabilizer. Thus the product on $D_w$ gives a unique
representative. Its inverse coordinates are regular. The orbit
map is a bijection from this unipotent subgroup onto the cell
and is generically invertible by the characteristic-zero
function field argument of O3. Translate the inverse on its
regular open by the same subgroup. Conjugating the product by
$T$ multiplies its parameters by the respective roots. Hence
this cell has a single fixed flag, $\dot wB$. These fixed flags
are distinct since a Weyl element stabilizing the positive
system is the identity by F2. The number of parameters is
$\ell(w)$ by counting the separating root hyperplanes in a
shortest gallery.

The part $Z_w^\circ$ over that pair orbit is a vector bundle of
rank $N-\ell(w)$ by the common roots. It is irreducible of
dimension $2N$ and its closure $Z_w$ is an irreducible component.
Indeed the strata are locally closed, disjoint and of this same
dimension. Two dense locally closed subsets of the same irreducible
variety would meet. These are all components.
The boundary of a pair orbit in $X\times X$ contains only pair
orbits of strictly smaller length by dimension.

For use with the torus, refine each stratum by putting the first
flag in the cell of $u\in W$. It has a representative
$a\dot u$ with $a$ in the ordered product on $D_u$. The second
flag then has representative $a\dot u b\dot w$ with $b$ in
the product on $D_w$. Write
$x=\operatorname{Ad}(a\dot u b)y$ with
$y\in\mathfrak n\cap{}^w\mathfrak n$. These are affine
coordinates with regular inverse by the preceding charts.
All are linear weight coordinates for $T$. The weights on
the parameters of $a$ are the roots themselves, those on $b,y$
are transported by $u$. The extra scalar acts just on $y$.
The unique fixed point is $(0,\dot u B,\dot u\dot w B)$.
These cells give a filtration by closed sets. Order first by
increasing pair length, then by increasing first-flag cell
dimension within a fixed pair orbit. Its frontier meets only
earlier cells, since the first-flag projection is continuous
and a cell boundary has smaller dimension. Ties between distinct
orbits of the same dimension can be ordered arbitrarily.

## S2. The line over a partial flag

For a simple root $\alpha$ write $s=s_\alpha$ and let $P_s$
adjoin the negative simple root subgroup to $B$.
Its quotient $P_s/B$ is a projective line. Indeed the
root $\mathrm{SL}_2$ and the torus normalize the group
with Lie algebra
$\mathfrak u_s=\bigoplus_{\beta>0,\beta\ne\alpha}\mathfrak g_\beta$
by the simple root strings. Modulo this group the root
$\mathrm{SL}_2$ supplies all the flags by the two-cell
calculation $P_s=B\sqcup B\dot s B$. The rank-one quotient
flag is the line in the two-dimensional root model, with
the two usual affine charts from the two unipotent subgroups.
Their maps have regular inverses by the root charts. Thus
$X\to X_s=G/P_s$ is locally a product with a projective
line by the opposite charts of O3. The tangent weight at
the original flag in the line is $-\alpha$, and at $\dot s B$
it is $\alpha$.

Use $\mathcal L_\lambda$ for the line bundle associated to
a $B$-character $\lambda$, with **fibre** character $\lambda$
at $B$. For $F$ varying over a fixed partial flag $P$ the
subspace $\mathfrak u_P$ is the same. The quotient
$\mathfrak n_F/\mathfrak u_P$ is $\mathcal L_\alpha$.
Consequently $x\bmod\mathfrak u_P$ on $M$ is a section of
this line. Its zero scheme $M^0$ is a vector subbundle of
codimension one and forgetting $F$ there gives a projective
line bundle over
$$
              M_s=\{(x,P):x\in\mathfrak u_P\}.
$$
All other flag variables may be retained. In particular on
$Z$ the vanishing condition in the first variable gives
the full line of refinements over
$x\in\mathfrak u_P\cap\mathfrak n_{F'}$. On a reduced
subvariety the zero scheme of the section may have extra
structure. We will take its two Koszul homology modules
before restricting classes to the reduced support.

Suppose $\ell(sw)=\ell(w)+1$. Over the partial pair orbit
of $(P_s,\dot wB)$ there is exactly one flag in the first
line giving relative position $w$, and all the others give
$sw$. Indeed $w^{-1}\alpha>0$, so the stabilizer of the
second flag contains the positive simple root group. On
the line this fixes the short flag and is transitive on
its complement, which includes $\dot sB$. The two positions
are distinct. The short section is regular. The short pair
orbit projects bijectively to the partial orbit and one
translates a generically regular inverse as in S1.

At the short flag the common root space contains the
$\alpha$-direction, so imposing $x\in\mathfrak u_P$ there
cuts one independent linear coordinate with multiplicity
one. At the flag $\dot s B$ the missing direction would be
$-\alpha$, absent from the second nilradical
$\operatorname{Ad}(\dot w)\mathfrak n$. Thus every long
pair over this partial orbit already satisfies the vanishing.
It follows that passing from short pairs to this divisor,
forgetting the first flag and taking all refinements, gives
the long stratum once on its open part. In general changing
one first flag within such a line changes the position
only between $w$ and $sw$, by the same argument with the
shorter of the two.

## S3. Coherent classes on the pieces

Use the Grothendieck group $K_T(Y)$ of coherent sheaves
with a torus action compatible with the action on $Y$.
It has the exact sequence relations and is a module over
$R=\mathbf Z[X^*(T)]$ by twisting the coefficients.
The same constructions without torus action give $K(Y)$.
All spaces below are locally closed in products of projective
spaces of representations and affine representations.
For flags one takes exterior coordinates in the Grassmannian
of Lie subalgebras. Closed subschemes on a given support
can be used too.

Here are the needed presentation facts. For a closed invariant
subset $D$ with open complement $U$, extension from $D$ and
restriction to $U$ give an exact sequence
$$
      K_T(D)\longrightarrow K_T(Y)\longrightarrow K_T(U)
                      \longrightarrow 0.                        \tag{S}
$$
The first arrow need not be injective. To justify extension
from an open, embed in the closure in projective space after
homogenizing and taking products of homogeneous coordinates.
For the spaces with a linear torus action this is equivariant.
Pushforward from a quasi-compact open of a closed subscheme
is quasi-coherent. On an affine chart take sections as the
equalizer on a finite principal cover and its overlaps,
which commutes with localization. The same calculation with
the torus factor shows that the action is rational on invariant
affine charts, since the tensor product with the torus
coordinate ring is flat. Every section there is a finite
sum of weights by the Laurent coefficients of the action.

For precision about finite subsheaves, cover the open in
question by finitely many projective principal opens of
homogeneous weight vectors. These exist by separating the
point from the invariant closed complement with a homogeneous
equation and taking one weight component nonzero there.
Take finite weight generators on these affines. For a section
on the open where the homogeneous polynomial $f$ is nonzero,
multiply by $f^r$ to extend to a twisted section of the
quasi-coherent pushforward on the projective closure.
Indeed on each standard chart trivialize the twist, clear
the powers of the local equation of $f$ and increase the
common exponent to annihilate the differences on the finitely
many overlaps. This proves extension even in the presence
of torsion. Take the indicated weight component of the extended
section using the finite invariant affine cover. The images
of the corresponding finitely many line bundles with character
twists generate an equivariant coherent subsheaf agreeing with
the original sheaf on the open. Restrict back to $Y$.
This proves surjectivity. The identical argument works
for a quasi-projective scheme cut out by equations on a
closed support, or one can use the following ideal filtration.

For the kernel in (S), two extensions are equal modulo
classes supported on the complement. Take the graph of the
isomorphism on the open and its pullback as a coherent
submodule of the direct sum, by the kernel of restriction
to the quotient there. Both projections are isomorphisms
on the open. Similarly a short exact sequence extends by
taking the submodule in a chosen extension of the middle
term, then its quotient. These constructions give an
additive inverse modulo classes on the complement. Any
coherent module supported on $D$ is killed by a power of
its reduced ideal on a finite cover. Its successive ideal
quotients come from $D$. More generally the class of a
sheaf **with fixed support** may always be calculated
on the reduced support by summing the layers. This is
independent of the filtration into modules killed by the
ideal, by refining two filtrations by intersections. In
an exact sequence use the intersection and quotient
filtrations. This proves additivity, and inverse to closed
extension in the category of sheaves with that support.
In particular we may calculate on an ambient scheme and
keep the support throughout each operation.

On the ordinary group, classes of sheaves of dimension
$\le d$ modulo the exact category of those of dimension
$<d$ give the free group on $d$-dimensional irreducible
closed subsets, by the generic lengths. More explicitly
use the Grothendieck groups of these two support categories
and quotient the former by the image of the latter.
After the ideal filtration, on a dense open of each
component away from the others a reduced layer is free
by clearing denominators. Graph comparison therefore
reduces its class to the asserted multiple of the
structure sheaf. Localization at a generic point proves
independence by additivity of length. We shall use this
only on supports of dimension at most the stated bound,
in particular at the top of $Z$.

## S4. Affine spaces and fixed point measurements

On an affine space with linear torus action the group in
(S) is generated over $R$ by its structure sheaf. We give
a proof which allows weights of both signs. Let $A$ be
the polynomial algebra in $m$ weight variables. Filter a
finite equivariant module by the total degrees of
polynomials on a finite list of weight generators.
The associated graded is finite and bounded below.
Cover it by a graded free module on homogeneous weight
lifts of a basis modulo the coordinate ideal. They generate
by induction on degree. Cover the graded kernel the
same way and repeat. All maps of this resulting resolution
after the first cover have entries in the coordinate
ideal, by linear independence of the previous minimal
generators. After $m$ steps no further generators occur.
Indeed tensor with the Koszul resolution of the origin.
The Koszul complex is exact off its last quotient since
each successive variable is injective after killing the
preceding ones, by viewing the complex as two copies of
the preceding one joined by multiplication. Computing
the homology of the double complex in the two orders gives
on one side the spaces of generators with zero differential,
on the other the Koszul homology of the module, zero above
$m$. This comparison works even before termination, since
only finitely many positions affect any fixed total degree.
One can eliminate a cycle successively along the exact
rows or columns by subtracting boundaries. Lift the first
cover to the original module by weight lifts of the chosen
filtered degrees. It is strict by descending induction on
the degree of a remainder. Its filtered kernel has symbol
the graded kernel by the same subtraction. Continue the
lifts. At termination zero symbol forces zero kernel by
boundedness below. This gives a finite equivariant free
resolution with character shifts and proves generation.

At a fixed point $a$ of a smooth ambient space $Y$ use
the alternating torus character
$$
       \chi_a^Y(\mathcal F)=
       \sum_j(-1)^j [\operatorname{Tor}^{\mathcal O_{Y,a}}_j
                         (\mathcal F_a,\mathbf C_a)] .
$$
The charts needed here are affine weight spaces at $a$ by
opposite unipotent coordinates and the transported vector
space. Thus this finite sum is computed by the coordinate
Koszul complex, putting each variable's **function** weight
on its exterior generator. It is independent of the
coordinates. Tensor two resolutions and use the comparison
just given. It is additive by the homology sequence and
vanishes off the support. It sends a free bundle to its
fibre character. For a coordinate subbundle inclusion the
value on a pushed sheaf is the value on the subbundle
times $\prod(1-e^\beta)$ over the conormal weights, by
splitting off the Koszul variables that act by zero.

For a closed subset smooth at $a$, the value on its
structure sheaf is the same conormal product. Choose weight
equations with a basis of normal differentials in an
invariant affine chart. Such lifts exist by the weight
decomposition of its ideal. In the completed ring the
equations, completed by tangent coordinates, give a formal
coordinate system by inversion of the linear part. They
generate the ideal there since the smooth subvariety has
power series coordinates on its tangent space. In particular
for the cells of S1 one restricts the tangent coordinates
to their affine parameters and inverts the resulting
series. The Koszul calculation descends by exactness and
faithfulness of completion for finite modules as in G5.

Apply these facts to $Z\subset M\times X$. By (S) and
the affine generation proof, the classes of the closures
of the cells in S1 span $K_T(Z)$ over $R$. Each closure
is smooth on its cell. At its own fixed point the value
is nonzero since the ambient tangent weights are nonzero
roots, and $R$ is a Laurent domain. At the points of
later cells the value is zero. This triangular matrix shows
that the joint fixed point measurement in $M\times X$ is
injective. It also shows that every class is a sum of
twists of classes admitting the additional scalar action,
since all these cell closures are stable under it.

## S5. Which part of a fixed point value sees a top cycle

Let a coherent torus sheaf on a smooth $m$-dimensional
weight chart as in S4 have support of dimension at most $a$.
Substitute $e^\mu\mapsto\exp(t\mu)$ in the fixed point
value, with $\mu$ viewed as a linear function on the Cartan.
Then
$$
                 [t^i]\chi_p^Y=0\quad (i<m-a),
$$
where $p$ denotes the fixed point.
We give the details because the weights of a tangent chart
need not lie in one half-space.

Use the total degree filtration of S4. Its cumulative
dimensions are $O((1+n)^a)$ in degree $n$. Indeed the
polynomial ring modulo the annihilator is finite over a
polynomial subring on at most $a$ linear coordinates.
To see this even for nonhomogeneous ideals, make the
highest form of one nonzero relation nonzero on the last
coordinate direction and divide by its leading coefficient.
This makes the last variable integral over the others.
Repeat on the image of the remaining polynomial ring
until it has no relations. Each step gives a finite
module by monic reduction. At the end some irreducible
component maps densely to the affine space of the
independent coordinates, since a finite union of proper
closed subsets cannot cover it. Thus O1 gives the bound
on their number. Express the filtered generators and the
multiplications by all the variables on a finite family
of module generators over this polynomial subring. The
degrees of these coefficients are bounded by a constant,
so products of length $n$ use coefficients of degree at
most $C(1+n)$. This proves the growth bound. A zero
module contributes nothing.

Let $\beta_1,\ldots,\beta_m$ be the function weights
and $z$ now count total degree. Multiply the bigraded
series of the associated graded by
$\prod_i(1-ze^{\beta_i})$. By the graded resolution of
S4 the result is the alternating character of its free
generators with the degree shifts. In particular it is
finite. At $z=1$ the **numerator** is the fixed point
value for the original module by the lifted resolution.
Alternatively order the monomials in a graded free cover
by degree, then monomial order and generator index.
In each summand take the leading monomials of the kernel.
They are upward closed and finitely generated by the
ascending chain condition. One may take relations
homogeneous in degree and weight for each generator of
this initial submodule. Reduction gives a basis of
normal monomials, by the same leading-term argument as
in O8. In each summand partition the surviving monomials
into finitely many translated coordinate orthants by
cutting at the maximum exponents in those generators,
as in O8. An orthant with $b$ free variables has growth
of degree $b$, so $b\le a$. Its contribution to the
numerator is a monomial times the product of the
$m-b$ factors for the fixed coordinates. At $z=1$ each
such factor has zero constant term in $t$. This proves
the asserted bound, also for a trivial torus weight.

Consequently the coefficient at degree $m-a$ depends
only on ordinary top lengths among these sheaves. More
precisely, give every component of dimension $a$ its
reduced structure and its natural torus action. Components
are invariant since the torus is connected. Apply the
ideal filtration of S3. On a dense invariant affine open
of a component away from the others take weight sections
generating each reduced layer and choose a subset giving
a basis over the function field. Such an open exists by
the weight equations of S3. The map from the corresponding
sum of character twists is an isomorphism off a proper
invariant closed subset on this open. Graph comparison
in S3 replaces each layer by these twists of the structure
sheaves up to terms of smaller dimension. The latter
vanish in the designated coefficient. A character twist
has exponential with constant term one, so the contribution
is the rank times that of the component. The sum of the
ranks is its generic length. This argument is local at
the chart, so it also applies with a prescribed invariant
closed support in the whole smooth space.

For $M$ at $(0,B)$ the inverse image of the opposite flag
chart is the product of that chart with $\mathfrak n$.
For any orbital closure $Y$ of $O$ with $\dim O=2d$,
the bundle $G\times^B Y$ has the same product description
by Borel stability in O4. The flag coordinates are free
and can first be killed by their Koszul complex. The
remaining character at the origin is
$$
       \prod_{\alpha>0}(1-e^{-\alpha})\,
                                  \operatorname{ch}\mathbf C[Y]
$$
by the Koszul complex of the negative function weights,
taking finite sums in each root weight. Thus for $m=2N$,
$a=N+d$ the first moment, meaning $(N-d)!$ times the
coefficient at that degree, is precisely $q_Y$ of O8.
For a $G$-equivariant sheaf the value at $(0,\dot uB)$ is
$u$ times the value at $(0,B)$, by transporting the
Koszul complex and conjugating the torus by $\dot u$.
