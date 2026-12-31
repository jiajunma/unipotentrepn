# From the scalar symbol to the smooth exact sequence

[JAMS 7.9–10](https://doi.org/10.1090/jams/1082) ·
[#3](https://github.com/jiajunma/unipotentrepn/issues/3) ·
[#693](https://github.com/jiajunma/unipotentrepn/issues/693) ·
[compact images and preferred vectors](../../src/chapters/written_scalarimage.tex)

The proof uses the scalar source on the split space of (RI1).
After computing which preferred vectors occur by evaluation of
polynomial waves, bound their multiplicities in the algebraic
lift **before** passing to any analytic quotient. All ranges
are those of (RB3), also with the smaller signatures in the
last row. Keep the compact root and the extra determinant
throughout. All the dimensions in the matrix equations below
are complex.

## S1. Several components in the zero fibre

Use the homogeneous equations lemma [D3](../joseph/cone.md)
with a nonempty homogeneous zero set in $m$ variables, possibly
reducible. Let $c$ be the number of equations, all homogeneous
of positive degrees. Suppose every component has transcendence
degree at most $m-c$ and contains a point where the differentials
of the equations are independent. Then the ideal is radical.

The monic elimination of D3 works in the reduced algebra of
the union. The number of independent surviving coordinates is
at most $m-c$. Otherwise each of the finitely many components
supplies a nonzero relation on them, and the product is a
relation on the union. Hence the very same power and Koszul
argument gives freeness of the scheme algebra over a polynomial
ring on the $m-c$ supplementary linear forms. For each component
complete at a point as in the hypothesis. The formal coordinate
argument gives a power series ring and the local ring injects.
Therefore any nilpotent has an annihilator containing an element
outside that component's prime. Take one linear combination of
these elements outside all the component primes. This is possible
since finitely many proper linear subspaces cannot cover a
complex vector space, by multiplying separating linear forms on
the span of the list. Invert all nonzero polynomials in the
supplementary coordinates. The resulting algebra is finite
dimensional. Each of its prime ideals comes from a minimal prime
disjoint from the denominators, since every prime contains a
minimal one and after localization all primes are maximal. So
the chosen annihilator becomes a unit. Freeness gives vanishing
before localization too.

## S2. The two lists of equations

Take the trivial line on the scalar source. The upper symbol in
[W4](quotients.md) is the vacuum times the invariants of the
polynomial ring modulo the entries of the source moment. Use
(V4) on the creation spaces of (RI8). In the unitary compact
rows the space of arguments is a pair of matrices $A,B$ of
sizes $l\times u,l\times v$, with actions
$(g^t A,g^{-1} B)$ on substitution on the target. The compact
source acts on the column indices by its two independent
isometry groups. The equations are
$$
                         A^t B=0.                              \tag{S2}
$$
Indeed the adjoint pairing of the two target grades is the
evaluation pairing. These entries give the entire opposite-grade
block on the source up to invertible form changes, and its
other block is the signed adjoint. In the product rows use
matrices $A,B$ of size $l\times r$. The column substitutions
are $A\mapsto A h$, $B\mapsto B h^{-t}$ for
$h\in\mathrm{GL}_r$ by the two opposite source grades. Here
the two target grades have separate forms $J_1,J_2$ of the
same symmetry. The opposite-grade blocks of the source moment
are independently
$$
                 A^t J_1 A=0,\qquad B^t J_2 B=0 .
$$
Keep the independent entries of each of these forms. These
equations follow also by testing the source quadratics against
one arbitrary opposite-grade block and its required mate
in the unitary rows, and against either symmetric or alternating
block in the product rows. The vacuum on the scalar source
is trivial by balance. All column invariance assertions may
use the complex groups by compact density.

For (S2), over the stratum of rank $i$ for $A$, the columns of
$B$ run independently in a kernel of dimension $l-i$. The rank
stratum has dimension $i(l+u-i)$ by solving on an invertible
minor. It is irreducible by factoring $A$ as two full-rank
matrices. The kernel bundle has vector space charts on those
opens, so its total space is irreducible. The codimension in
the ambient space is
$$
                  uv+(u-i)(l-v-i).
$$
Here $l\ge u+v-1$. More directly the union is covered by the
closures of strata where $A$ or $B$ is full column rank. If
both ranks are deficient, first increase $A$ while keeping $B$
fixed. Its columns can be perturbed to full rank in the kernel
of $B^t$ of dimension at least $l-v+1\ge u$. An invertible
minor along the perturbation is nonzero off finitely many
scalars. The full-column loci present have codimension $uv$,
and their differential maps onto the full equation space by
varying just the opposite matrix. Thus S1 applies. When
$l\ge u+v$ the locus of simultaneous full column ranks is
dense in both, by the same perturbation in the other kernel.
For $l=u+v-1$ the two possible generic ranks are
$(u,v-1)$ and $(u-1,v)$, retaining only nonnegative pairs.
If a width is zero the other matrix is entirely free.

For the product rows a rank deficient isotropic frame can be
approached by full frames. Extend a basis of its span to a
maximal isotropic basis by completing hyperbolic pairs, and
perturb the coefficient matrix in this basis to an invertible
one. Full frames form one orbit under the connected complex
group. Complete each to a hyperbolic basis and in the odd
orthogonal case choose the sign of the middle vector to match
determinants. The compact connected groups are connected by
successively moving unit vectors, and positive polar paths
give complex connectedness. The orbit is irreducible since
the group is covered by smooth irreducible translated Cayley
charts with overlapping chains. At a full frame $A$ we can
vary $A^t J_1\,dA$ arbitrarily. Symmetrizing or alternating
gives all the independent differentials. To compute codimension
without assuming any regularity result, fix a dual isotropic
frame and split off the middle. Where the first square block
is invertible write the frame as $(1,Z,Y)^t$ in block column
notation after right normalization. The equation fixes exactly
the symmetric or alternating part of $Y$ by the middle Gram
matrix of $Z$. The other part, the middle, and the original
invertible block are free. The same argument applies to $B$
independently. This verifies the dimension hypothesis of S1
and proves reducedness in the product rows as well.

## S3. Unitary compact target

In the unitary compact rows choose matrices of the two source
forms in column coordinates so the invariant Gram matrices are
$$
                 X=A J_- A^t,\qquad Y=B J_+ B^t .
$$
The relevant form or its inverse is used according to the
column action. They have the symmetry in (RI9). Multiplication
by their independent entries, up to invertible linear choices
and a nonzero scalar, is precisely the target symbol action
by the same block multiplication as S2. They satisfy $XY=0$.
Their transformed values are $g^t Xg,g^{-1}Yg^{-t}$. On each
generic rank locus of S2 the two Gram matrices have the full
respective ranks $i,j$ of $A,B$ on a dense open. Indeed take
nondegenerate rows supported in the first $i$ and last $j$
slots with standard Gram blocks. For alternating forms $i,j$
are even. On this open each Gram matrix determines the matrix of
rows up to the column isometry group. Its kernel is precisely
the space of relations on the rows, so the specified matching
of rows defines an isometry of nondegenerate spans. Extend by
an isometry on their orthogonal complements. Reflections are
included.

Use upper unitriangular congruence on the nonempty open with
all the first $i/h$ block pivots of $X$ nonzero, in the
notation $h=1,2$ of (RI9). The result is a block diagonal
matrix with these nonzero pivots followed by zeros, by rank.
The first $i$ rows and columns of $Y$ must now vanish. The
remaining upper unitriangular group preserves this $X$, and
reduces $Y$ from the last slot inwards on the open with its
last $j/h$ pivots nonzero. These pivot conditions are
simultaneously possible by the standard Gram blocks above.
The last pivot tests on $Y$ are unchanged by the first
unitriangular substitutions. The resulting diagonal slice
determines every preferred invariant polynomial on the
component by S2.

More explicitly, remove the vacuum character. Represent these
blocks by scaling **rows** of the standard frames independently.
The restriction of a torus weight polynomial is one monomial
in those scalars. It is polynomial even at zero. In a symmetric
slot its exponent is even since changing the sign preserves
the Gram matrix. In an alternating pair the two exponents
are equal by reciprocal scaling. The slots in $Y$ have the
negative weight convention. Slots between the two lists have
weight zero. The residual weight is dominant. Indeed for
adjacent slots write $E,F,H$ for the standard raising, lowering
and difference matrices. On an $E$-killed vector of difference
weight $b$, the equality
$EF^k w=k(b-k+1)F^{k-1}w$ at the first zero gives $b=k-1$.
Such a zero exists in the finite compact span. This proves
exactly the shape of (RI9), with at most $u/h$ positive and
$v/h$ negative exponents.

When there are two components, a preferred polynomial nonzero
on both has zero residual weight at position $u$. On their
respective slices set the row at this position to zero, in
$A$ on the first and in $B$ on the second. They give the same
pair of standard frames with that slot absent. The exponent is
zero on both, so the value identifies the two constants. In
fact whenever the weight permits both slices the value there
determines the polynomial even if its restriction to a
component was zero. When it permits just one slice that one
constant suffices. Reducedness therefore bounds the preferred
space by one in all cases.

Conversely, for the allowed exponents the product of leading
minors or Pfaffians of $X$ and trailing ones of $Y$, with the
differences of exponents in the positive and negative lists,
is nonzero on a compatible diagonal slice. To see existence
of that slice when $l=u+v-1$, the two nonzero lists have
disjoint positions, so at least one uses strictly fewer
than the available slots of its width. The product is
preferred by triangular invariance and has the required
weight. In particular **every** preferred space of the upper
symbol is generated from the vacuum by target coordinates.

## S4. Product target

Identify the two paired bases so $J_1=J_2=J$ is antidiagonal,
and put $C=A B^t J$. This is the cross block of the target
moment up to the same invertible identifications, so its
entries act as target symbols. On the full locus the fibres
of $(A,B)\mapsto C$ are single column group orbits. Indeed
the image determines the first frame up to $h$ and the
factorization then determines the second up to $h^{-t}$.
Choose the left and right compact substitutions on functions
as $C\mapsto x^{-1}Cy$, identifying the row vectors by $J$
as in (RI8).

On the open with leading minors of orders $1$ through $r$
nonzero, the column space projects isomorphically to the first
$r$ coordinates. A lower unitriangular isometry carries the
first coordinate space to it. In the decomposition into first,
middle and last spaces write the columns normalized on top as
$(1,Z,Y)^t$. Use these as first columns, keep the last basis
fixed, and correct the middle vector, when present, by a
combination of the last basis killing all pairings with the
new first columns. This does not change its norm. The frame
is an isometry by isotropy and the unchanged outer pairing.
The row space is isotropic for the inverse form, so by
transposing the same operation it can be cleared by upper
unitriangular isometries on the right. The upper left square
can then be made diagonal by ordinary lower and upper
elimination. Embed these triangular operations on the first
$r$ slots with inverse adjoints on the last $r$. All leading
minors are unchanged. Thus a preferred function is determined
by its restriction to
$$
                       C=\operatorname{diag}(z_1,\ldots,z_r,0,\ldots,0).
$$
This open is nonempty by taking $A$ in the first and $B$ in
the last coordinates to give this product, hence dense by S2.

Vary the $z_i$ by scaling the columns of $A$ alone. A weight
vector restricts to a polynomial monomial $\prod z_i^{m_i}$.
The two weights are opposite and $m_1\ge\cdots\ge m_r\ge0$
by the adjacent-slot argument of S3 in the right copy
of $\mathrm{GL}_r$ and polynomiality. In odd orthogonal type
either central $-1$ acts on this vector by
$(-1)^{\sum m_i}$ since it negates $C$ and both determine
the same factorization class. This fixes the extension to
both components. Leading minors of $C$ with powers
$m_i-m_{i+1}$, $m_{r+1}=0$, give these monomials and are
preferred. Again every preferred vector is generated by
target entries, each space has dimension one, and the extra
determinant copy reverses both central signs.

## S5. The three scalar quotients

The arguments in S3 and S4 exhaust the upper symbol.
Indeed if its target polynomial span from the vacuum misses
any vector, take a finite stable span containing such a vector
and a compact complement to its intersection with the
polynomial span. This would give a missing preferred vector,
also a simultaneous central eigenvector in the product case.
(W4) and degree induction therefore give cyclic generation of
the algebraic scalar lift by the vacuum.

On compact-finite vectors there are surjections from that
algebraic lift to the full smooth lift, then to the scalar
Haar quotient, and then to its section image by (RI4)–(RI6).
Every weight permitted by S3 is realized in this last image
by (RI8)–(RI9). Every weight with its prescribed central
signs from S4 occurs there by the leading-minor construction
on the compact group itself. All are nonzero by the displayed
diagonal tests on the complex flag coordinates. The upper
symbol bounds the dimension of each preferred space of the
algebraic lift. Indeed on each finite level take a compact
splitting of the filtration and of the graded surjection.
The same bound applies to any finite collection of vectors
by putting them in one level. Thus the composite has zero
kernel, since a nonzero kernel would contain a preferred
vector and a preferred lift of the surviving vector of the
same weight would be independent of it. This also identifies
the upper symbol with the actual graded module by the same
splittings. Every map is an isomorphism to its image.

Each scalar lift is simple. Its positive form gives a stable
orthogonal complement to any subpair, by taking complements on
the finite isotypes and using skew adjointness of all real
directions. The vacuum character occurs exactly once by S3
or S4. The nonzero vacuum must belong to just one summand,
which therefore generates the whole pair. This proves
simplicity, including the smaller source of dimension zero.
Twisting does not affect simplicity or positivity. The two
closed kernels upstairs on the Schwartz space also agree.
Indeed the kernel of the map from the full smooth quotient
to the scalar Haar quotient is closed and compact stable.
Its compact-finite part vanishes, so V1 makes it zero. Both
spaces have the quotient topology from the **same** waves.
This proves the paired identification for the conjugate
source as well by conjugating the calculation.

Here are the disjointness checks in the sum of maps. In
$B,D$ two signatures in the same series have indices
$u<u'$ with $u'\ge u+2$. The first forces
$\lambda_{u+1}\le u-N/2$, whereas the second forces
$\lambda_{u'-1}\ge u'-N/2$, a contradiction. Across the
two series the residual congruences modulo two differ. In
$C^*$ both strict crossing and equality in (RI10) specify
their indices uniquely. The product row with two maps has
the two distinct central signs of S4. Hence the compact
sums in (RI2) are direct. In the exact sequence the
transpose (RI11) is **onto** the sum of the lower scalar
quotients by the injectivity just proved and perfect pairing
on each isotype. Its kernel is the sum of the upper images.

## S6. Recovering the topology

Write $Q$ for one smooth scalar Haar quotient and $U$ for
its unitary completion. By S5 it has a simple compact-finite
space. Any closed invariant subspace of $U$ has dense
compact-finite part by V1, in this same pair by finite
multiplicity and density. Thus $U$ is irreducible. For any
continuous seminorm $q$ on $Q$ we have, on a single compact
type $E$,
$$
            q(v)\le C d_E^b\|v\|_U,\qquad
            d_E=(1-\textstyle\sum K_j^2)|_E .
$$
Use orthonormal compact letters for an invariant metric.
Apply [F2](forms.md) to the continuous positive pairing with
the conjugate space, so the identification there is just
conjugation. Its dimension factor is polynomial by the
compact grid bound after (UF8). The growth hypothesis in F2
holds on this quotient by the oscillator bound and the
quotient seminorms. For any invariant closed kernel, an
estimate $q(gv)\le C H(g)^a q_1(v)$ descends by taking the
infimum over all representatives. This applies also to
determinant twists. Write $H(g)=1+\|g\|_{\rm HS}^2+
\|g^{-1}\|_{\rm HS}^2$ in the defining matrix.

Let $j$ denote one of the maps into its smooth scalar series,
upper or lower. Use compact probability measure on the series
and its $L^2$ norm. We claim
$$
       C^{-1} d_E^{-b}\|v\|_U\le\|jv\|_2
                    \le C d_E^b\|v\|_U                         \tag{S6}
$$
with enlarged constants. The upper bound follows from the
preceding estimate by continuity. For the lower bound choose
one fixed nonzero isotype projection $e$ in $U$. The action
on the series has $L^2$ operator norm bounded by $C H(g)^a$
for some $a$. Indeed the half-modulus factor cancels the
Jacobian on changing compact frames in the integral. In a
factorization $g^{-1}k=k'p$ the remaining character is
bounded by a power of $H(g)$ by exterior powers on the
plane, applying the same bound to the inverse. The root and
sign characters on the compact lifts have modulus one. The
same estimate covers both reciprocal series.

Since $j$ is injective on $eQ$ we obtain
$$
    \|eU(g)v\|_U\le C\|e\,j(U(g)v)\|_2
                     \le C' H(g)^a\|jv\|_2 .
$$
Here $U(g)v$ uses the original action on $Q$, and projection
commutes with $j$. For $v$ of type $E$, the first-derivative
bound of (UF8) is $C\sqrt{d_E}\|v\|_U$. In fact the invariant
trace Casimir is scalar on this simple pair, and moving the
compact squares across its signed sum of squares bounds the
sum of all squared first derivatives by $C d_E\|v\|_U^2$.
Apply (UF3) with this $e$ and $a$ to prove the lower bound.

To spell out the series argument, on compact sections
$F=\sum_E F_E$ we have
$\|F_E\|_2\le d_E^{-m}\|D_K^m F\|_2$ for arbitrary $m$,
where $D_K=1-\sum K_j^2$. Conversely all derivative suprema
on type $E$ are bounded by fixed powers of $d_E$ times its
$L^2$ norm. Each letter has norm at most $\sqrt{d_E}$ there
and a mixed derivative bound in finitely many compact charts
controls the supremum. For the latter multiply by a cutoff
and integrate the mixed derivative from outside a box once
per coordinate, then use Cauchy–Schwarz. By the grid bound
$\sum_E d_E^{-m}<\infty$ for large $m$, grouping by dyadic
intervals. Thus sums of components with arbitrarily rapid
polynomial decay converge smoothly and compact projections
separate them by V1. The same estimates give convergence in
$Q$ from rapid decay in $\|\cdot\|_U$ by its seminorm bound.
For a vector already in $Q$ rapid decay follows by applying
$D_K^m$ and the continuous Hilbert norm.

Now sum the finite inverses in (S6). They define a continuous
inverse on the smooth sections whose compact spectrum lies in
the specified set of types, a closed subspace given by
vanishing of all excluded projections. Here arbitrary
**infinite** sums over allowed types are admitted. This
proves the isomorphisms and closed inclusion. For $C^*$ take
the finite adjoints of the lower maps with the two compact
pictures identified as compact Hilbert spaces. They have the
same singular bounds (S6) on the matching types, with zero
on the upper ones. Their sum therefore extends continuously
onto the smooth sum of lower quotients with a continuous
linear right inverse, using the inverse adjoints on the
matching types. The kernel equals the closed upper image.
The extension intertwines the full actions by (RI11) on
smooth vectors. Indeed that identity extends by continuity,
the compact pairing is reciprocal-invariant and the scalar
Haar pairing is invariant and separates the lower sum.
This proves strict exactness. The right inverse is only
required as a linear map.
