# Nilpotent orbits and top components of the Borel slice

Let $G$ act by connected inner automorphisms and use the invariant
identification with the dual in [D1–D3](cone.md). For the semisimple
part let $r$ be its rank, $N$ its number of positive roots, $\mathcal B$
the full flag variety and $\mathfrak n=\mathfrak b^\perp$. The centre
has coordinate zero on the null cone. By D2 every point in a
nilradical is contracted to zero and every orbit with zero in
its closure satisfies the invariant equations. This is exactly
the convention of [Orbit](../../../CombUnipotent/Annihilator/Orbit.lean).

## O1. Dimension and images

Use the transcendence degree of the reduced function field on
an irreducible affine set and the maximum on finitely many pieces.
This agrees with the maximum dimension of a dense linear projection.
Choose a maximal algebraically independent subset of the coordinate
generators. The others are algebraic over their field. Conversely
dense projection means there is no polynomial relation. For a finite
union, a nonzero relation on each gives a nonzero product relation.
An invertible coordinate change, adjoining redundant linear tests
or identifying the dual by the given form has no effect.

A proper closed subset of an irreducible set has strictly smaller
dimension. If a component has independent functions, lift them
to the coordinate ring and adjoin a nonzero function vanishing on
that component. In a proposed relation divide by the least power
of that last function and reduce on the component. This contradicts
independence. Irreducible components are finite by the polynomial
ascending chain condition. Products of irreducible sets are
irreducible and dimensions add. For irreducibility apply a product
identity on each fibre to get two closed alternatives on the
base, testing each factor at every point of the other set.
For dimension take independent coordinates in each factor
and then use algebraicity for the rest.

Here is the image and fibre argument used below, over the complex
numbers. For a dominant map of irreducible affine sets with rings
$A\subset B$ pass first to the fraction field of $A$. There
$B\otimes_A\operatorname{Frac} A$ is finite over a polynomial
subring in $k=\dim B-\dim A$ variables. Use [I178](../lifts/finite-projection.md) with its
relative form over the fraction field.
Clear finitely many denominators in the coordinates and monic
equations. Over one nonempty principal open in the base the ring
extension from $A[z_1,\ldots,z_k]$ is injective finite. Every
point of this polynomial family lifts. Localizing at its maximal
ideal gives a nonzero finite module by injectivity. Reduction there
is nonzero by the finite generator determinant argument. A residue
point exists by the affine radical test. Thus the image contains
that open, and over the open the fibres are finite over, and cover,
affine $k$-space, giving dimension $k$ by the finite-union argument.
For a map on a locally closed set use finite affine covers over
affine pieces and apply this to each component of each chart.
Delete the proper closures of the images of the nondominant components
over a dense open of an irreducible target. This proves the dimension
sum for a surjection with all fibres of the same dimension, and
the upper bound with the maximum fibre dimension. It also shows
images are constructible, by repeating on the closed remainder
in smaller dimension.

For maps on smooth charts the generic differential rank is the
dimension of the image closure on each irreducible component.
Indeed the differentials of a transcendence basis of the generated
field remain independent after extending that basis to the whole
field. The coordinate derivations extend through each algebraic
generator by differentiating its minimal polynomial with nonzero
derivative in characteristic zero. Conversely all the other image
differentials are combinations by that calculation. Nonzero minors
remain nonzero on a dense open. The smooth charts needed here
exist on a dense open of any irreducible variety. To see this on
an affine set, choose a transcendence basis among its coordinates.
Give its finite separable function field extension one generator.
A general linear combination of finitely many field generators
separates the finitely many embeddings since equality for any two
is one proper linear condition. There are as many embeddings as
the degree by extending along successive separable minimal
polynomials. The chosen combination therefore generates.
Clear denominators of the minimal polynomial and of the expressions
for the other coordinates and invert its derivative. This gives
isomorphic open subsets of the variety and of the resulting
smooth hypersurface, by the rational inverse identities. Translation
then makes a reduced algebraic group smooth everywhere, and the
identity component is irreducible. Indeed a smooth point lies on
one component only, and the translates of the component of the
identity partition the group into disjoint open and closed sets.
The same smoothness argument applies to an orbit, which contains
a nonempty open of its closure by the image argument and hence is
itself open there by translation. For the linear groups here,
the kernel of the infinitesimal stabilizer equation is the actual
tangent space of the stabilizer. Each such matrix exponentiates
to a curve fixing the given vectors or subspaces, and the converse
is differentiation.

## O2. Nilpotent triples and finiteness

Work first in the semisimple algebra. For nilpotent $e$ take a
maximal abelian subspace of commuting semisimple elements in
its centralizer. Its joint centralizer $\mathfrak l$ is a Levi
subalgebra. Here are details of the reduction. A semisimple
element is conjugate into a Cartan. Place it in a Borel by D2
and remove the positive roots nonzero on the diagonal in increasing
height. The remaining nilpotent part commutes with the diagonal,
so is zero by semisimplicity. For commuting semisimple elements
take a generic combination distinguishing all joint adjoint
eigenvalues. Its centralizer is their joint centralizer and
each original element is central there. In Cartan coordinates
this centralizer is the Cartan plus the root lines vanishing
on the chosen combination. Its centre belongs to the Cartan.
Choose a real rational direction killing precisely those roots
in the common zero system. The intersection defining that
subspace has rational equations and the other roots cut proper
subspaces. It defines a grading after clearing denominators.
Thus $\mathfrak l$ is the zero part of a parabolic grading.
It is reductive, splitting as the central complement and the
subalgebra generated by these root lines and their coroots.
A solvable ideal in the latter cannot contain a root line,
since brackets give its coroot and opposite line, nor a
noncentral Cartan direction. Use Cartan projections to separate
the weights. This proves semisimplicity of the latter summand.

The element $e$ belongs to $\mathfrak l'=[\mathfrak l,\mathfrak l]$.
It is orthogonal to the centre of $\mathfrak l$ by the trace
of its nilpotent adjoint commuting with each such element, and
the ambient Killing form on that centre is nondegenerate by
the real root coordinates. Its centralizer in $\mathfrak l'$
consists of nilpotent elements. Otherwise a nonzero semisimple
part would commute with the chosen subspace and $e$, contrary
to maximality since the original subspace lies in the centre
of $\mathfrak l$. For Jordan decomposition inside a semisimple
algebra, the semisimple part of a derivation acts by the eigenvalue
on each generalized eigenspace and is a derivation by the bracket
addition of eigenvalues. The remaining part is a nilpotent
derivation. Both are inner by the root structure proof and are
polynomials in the original adjoint operator, so preserve
commutation. Semisimple and nilpotent parts in $\mathfrak l'$
also act semisimply and nilpotently on the ambient algebra by
Cartan conjugation and the nilradical description of D2 inside
$\mathfrak l'$. In that description a positive system on the
Levi extends to the whole system by the parabolic grading.

For $e\ne0$ now work in $\mathfrak l'$ with its own Killing form.
The element is orthogonal to its centralizer as before. Invariance
gives $[\mathfrak l',e]=(\mathfrak l'^e)^\perp$, so there is an
$h$ with $[h,e]=2e$. Replace $h$ by its semisimple part, since
$e$ is an eigenvector. Also $h\perp\mathfrak l'^e$. To see this,
split the centralizer under $h$, which normalizes it. Nonzero
weights pair trivially with $h$ by invariance, and each weight-zero
element is nilpotent and commutes with $h$. Thus $h=[e,f]$ and
one can keep just the weight $-2$ part of $f$. This gives a
triple with $[h,f]=-2f$. For zero take the zero triple.

Write $\mathfrak g_i$ for the $h$-eigenspaces on the ambient
semisimple algebra. The finite strings of the triple give integral
weights bounded in absolute value by the dimension, and
$[e,\mathfrak g_i]=\mathfrak g_{i+2}$ for $i\ge-1$.
Thus there are finitely many possible $h$ in the fixed Cartan
after conjugation, by the simple-root coordinates. For a fixed $h$
the connected centralizer has an open orbit through any such $e$
in $\mathfrak g_2$, since the tangent map from $\mathfrak g_0$
is onto, by O1. Two open orbits in that vector space must meet.
This proves finiteness of nilpotent orbits. Each is stable by
nonzero scalars by exponentiating $h$. Each has even dimension,
the rank of the alternating form $(e,[a,b])$, since the orbit
map has differential $[a,e]$ of constant rank up to translation.
Its proper boundary consists of orbits of strictly smaller
dimension by O1. In particular containment with equal dimension
forces equality, as required for OrbitSeparation.

## O3. The upper bound and a dense parabolic orbit

For a parabolic $P$ with nilradical $\mathfrak u$ put
$m=\dim G/P=\dim\mathfrak u$. The equality follows by counting
the opposite root spaces. This includes $P=B$, with $m=N$.
The partial flags have the usual affine opposite charts. For
example take the orbit of the grading flag of the adjoint
representation. Its infinitesimal stabilizer is the nonnegative
part (apply a negative component to the grading element),
and the group stabilizer contains $B$. The product with the
opposite strictly negative root group is open by the tangent
calculation in O1, and the latter meets the stabilizer trivially
by the triangular grading. The multiplication has a regular
inverse there. It is generically invertible. Indeed O1 gives a finite field
extension in dimension zero over the generic point. Use the
primitive generator there and clear denominators on the base,
also in the expressions for the source coordinates in that generator.
Off the discriminant each fibre of that open presentation has as
many points as the degree. Injectivity therefore gives degree one.
Now translations by
the opposite group and by the stabilizer carry an inverse chart
to all points of the product. The flag orbit is projective since
it is the image of the projective full flags. The nilradical
bundle is the cotangent bundle by the invariant pairing,
$\mathfrak p^\perp=\mathfrak u$.

The diagonal group has finitely many orbits on flag pairs by
the full flag calculation F2 and passage to partial flags.
Over each pair the space of common nilradical elements is
$\mathfrak p_1^\perp\cap\mathfrak p_2^\perp$. Its dimension is
the codimension of the pair orbit in the product. Indeed the
kernel of the dual to the orbit derivative consists of pairs
$(x,-x)$ of just this kind. Consequently the variety $Z_P$ of
two flags and a common element has dimension $2m$, with each
pair stratum a vector bundle of that dimension by the constant
rank minor charts. For a nilpotent orbit $O$ of dimension $2d$
meeting $\mathfrak u$, let $b$ be the dimension of the partial
flags above a member of $O$. O1 on the projection of $Z_P$ gives
$2d+2b\le2m$. The single-flag incidence over $O$ has dimension
$2d+b=m+\dim(O\cap\mathfrak u)$ by its two projections. Thus
$$
          \dim(O\cap\mathfrak u)\le d,\qquad b\le m-d .
$$

By O2 some orbit meets $\mathfrak u$ in a dense open subset,
since there are finitely many locally closed pieces. Here $m\le d$
and $d\le m$, so $b=0$. For $y$ in this intersection the connected
centralizer $G_y^0$ fixes the flag since its orbit in the finite
fibre is a point. The differential stabilizer of $y$ in the
parabolic is therefore all of $\mathfrak g^y$. Subtract
dimensions to obtain $\dim[\mathfrak p,y]=2d-m=m$. This subspace
is contained in $\mathfrak u$, hence is all of it. This gives
the dense parabolic orbit used next without assuming a dimension
formula for Springer fibres.

## O4. The lower bound, including non-even orbits

We spell out the two-degree argument for distinguished elements,
following the observation attributed to Jantzen in
[Invariants and Slices, §2.10.4](https://www.wisdom.weizmann.ac.il/~gorelik/agrt_files/slices4.pdf#page=47).
Use the Levi of O2. First work in its derived algebra, now denoted
by $\mathfrak s$, where $e$ is distinguished in the sense that
its centralizer has no nonzero semisimple element. In the triple
grading the map
$[e,-]:\mathfrak s_0\to\mathfrak s_2$ is onto and its kernel
is the space of trivial strings, the centralizer of the triple.
The restriction of the Killing pairing to the trivial strings
is nondegenerate. They pair to zero with every nontrivial string
by invariance and the absence of an invariant functional there.
But every element of the kernel is nilpotent, so its quadratic
Killing value is zero. Polarization gives a zero restriction,
forcing the kernel zero. Hence $\dim\mathfrak s_0=\dim\mathfrak s_2$.

Use O3 for the parabolic of nonnegative degrees in $\mathfrak s$.
Write its dense element as $y=y_1+y_2+\cdots$. If
$\mathfrak s_1\ne0$, surjectivity of brackets to degree one
forces $y_1\ne0$. To reach the sum of degrees one and two,
only the degree zero and one inputs matter. The map from their
direct sum is
$$
 (a,b)\longmapsto ([a,y_1],[a,y_2]+[b,y_1]).
$$
Its source and target have the same dimension and it kills
$(0,y_1)$, a contradiction. Thus $\mathfrak s_1=0$ and all
odd grades vanish by the strings. The distinguished element is
even. Then $[e,\mathfrak s_{\ge0}]=\mathfrak s_{>0}$ and
$\mathfrak s^e$ is contained in the nonnegative part. Its orbit
has dimension $2\dim\mathfrak s_{>0}$ by subtraction, and the
intersection with a compatible positive nilradical contains an
open part of $\mathfrak s_{>0}$. Write the half dimension as
$d_L$. This includes a zero derived Levi, where $d_L=0$.

Now restore the full algebra with parabolic decomposition
$\mathfrak u^-\oplus\mathfrak l\oplus\mathfrak u$ from O2.
Choose the positive system extending that just used on the Levi.
The rank $a$ of $\operatorname{ad}e$ on $\mathfrak u$ equals
that on $\mathfrak u^-$ by the nondegenerate dual pairing.
Thus $d=d_L+a$. Starting with the open part in the Levi, conjugate
by the exponential of $\mathfrak u$. The results lie in
$O\cap\mathfrak n$. At $(1,e)$ the derivative contains the full
$d_L$-dimensional Levi direction and the independent image
$[\mathfrak u,e]$ of dimension $a$, since the open part above
can be taken through $e$. By O1 this gives dimension at least
$d$. Conjugate the Borel to the prescribed one. With O3 this
proves
$$
 \dim(O\cap\mathfrak n)=
 \dim(\overline O\cap\mathfrak n)=d,\qquad
 \dim\mathcal B_e=N-d.
$$
Indeed the boundary is a finite union of slices of strictly smaller
dimension, and the second formula follows from the single-flag
incidence. Every closed irreducible subset of dimension $d$
in the closed slice is an irreducible component, necessarily
meeting $O$ in a dense open subset. These are precisely the
closures of the top-dimensional components of $O\cap\mathfrak n$.
This proves the required assertion for every orbital in
[the definition](../../../CombUnipotent/Annihilator/Orbit.lean).
Each such closure is stable by the Borel and by scalars since
these groups are connected and permute the finitely many
components. No connectedness of $G_e$ was used.

## O5. A single connected orbit from an arbitrary primitive ideal

Here we adapt the [two-coordinate argument P2–P5](../ac/annihilator.md)
to the connected adjoint group in every type. For a primitive
ideal $J$ put $R=U/J$, with quotient word filtration,
$B=\bigoplus_{n\ge0}R_n t^n$ and $A=B/tB$. The ring $B$ is
prime. For two nonzero polynomials choose an intervening coefficient
in $R$ making the product of the leading coefficients nonzero,
by primeness of $R$, and lift it homogeneously to $B$. The
central element $t$ is regular. Filter $B$ instead by the number
of factors $tx$ for Lie letters $x$, allowing $t$ in degree zero.
The relation $[tx,ty]=t(t[x,y])$ gives a commutative graded
quotient of a polynomial algebra over $\mathbb C[t]$. Leading
generators lift by induction on that filtration, proving both
Noetherian conditions. Reducing the original graded algebra by
$t$ gives the degree $n$ quotient $R_n/R_{n-1}$ in each degree
and no others. Thus $A$ is exactly $S(\mathfrak g)/\operatorname{gr}J$.
In presentations using a redundant list of generators, the
degree-one symbol of a scalar is zero and linear relations hold
on symbols. A functional is therefore determined by its restriction
to the actual Lie letters and extends uniquely by these linear
relations. This identifies the same closed PBW variety.

By D6–D7 the points $X$ of $A$ lie in the null cone. They
are $G$-stable since $J$ is a two-sided ideal and root
exponentials are finite on each PBW step. Choose an orbit $O$
of maximum dimension in $X$. It is open in $X$ since the finitely
many closures of the other orbits miss it by O2. The complement
is a closed cone by O2. Let $I$ be its radical ideal in $A$.
Some element of $I$ is nonzero at a point of $O$. Put
$T=\bigcup_m(0:I^m)$ and $C=A/T$. The ascending union stabilizes
by Noetherianity, so $C$ has no $I$-power torsion. Both ideals
are homogeneous and $G$-stable. The points of $C$ are exactly
$\overline O$. Indeed $T$ vanishes on $O$ since an element of
$I$ is invertible locally at each such point. If $p$ vanishes on
$\overline O$, then $pI$ vanishes on all of $X$ and some power
of this finitely generated ideal is zero. Thus a power of $p$
lies in $T$.

It is the boundary **in the points of $C$** that is now at
issue. Its dimension is at most $\dim O-2$ by O2, even if the
initial complement in $X$ contained another orbit of the same
dimension. If $\dim O=0$ then $X$ is the origin by scaling.
Otherwise write $k=\dim O\ge2$. Choose $k$ homogeneous positive
degree elements of $C$ cutting out the origin, the first two
from $I$. At step $j$ avoid vanishing identically on any current
component of dimension $k-j+1$. For $j=1,2$ such a component
cannot lie in the boundary, so homogeneous elements of $I$
suffice. If the ideal is the whole ring use a positive-degree
coordinate. At other steps use all positive coordinates. Take
powers to a common degree and avoid finitely many proper linear
subspaces. O1 shows that the maximum dimension drops as required.
In a vacuous step an arbitrary element of the prescribed ideal
and degree would do. The final common zero set is a
zero-dimensional cone and hence the origin.

The elements freely generate a polynomial algebra $P$ over which
$C$ is finite. Indeed the quotient by them is finite dimensional
by the radical test on the positive-degree generators. Lift a
homogeneous basis and induct on degree. A relation among the
$k$ elements would give transcendence degree less than $k$ on
the reduced cone by finiteness. Also $C$ is torsion free over
$P$. If a nonzero element were killed by a nonzero polynomial
of $P$, its cyclic support would have dimension at most $k-1$
by finiteness. The ideal generated by its translates has the
same bound since finitely many suffice by Noetherianity. It
is $G$-stable and so misses $O$. A power of $I$ kills it by
the radical test, a contradiction. The first two coordinates
$f,g$ of $P$ are relatively prime and have lifts in $I$.

## O6. Saturation and separation

We include the filtered argument to rule out other components
of $X$. Use the preimage $H$ of $I$ in $B$ and set
$$
       G_n=\{b\in B:H^m b\subseteq t^n B\text{ for some }m\}.
$$
These are decreasing homogeneous two-sided ideals. For homogeneity
use homogeneous test elements of $H^m$ and take each degree of
$b$ separately. For left multiplication use $H^m B\subseteq H^m$.
If $H^a b\subseteq G_n$, finitely many left generators of $H^a b$
have a common clearing exponent, giving $b\in G_n$. Also
$G_iG_j\subseteq G_{i+j}$. Indeed first clear the left factor
by $H^a$, then multiply by a further $H^b$ on the left. After
extracting $t^i$, what acts on the second factor belongs to $H^b$
since this is an ideal. Finally $(G_{n+1}:t)=G_n$ by regularity.

Each $D_n=G_n/G_{n+1}$ is an $A$-module and multiplication by
$t$ embeds it in $D_{n+1}$. The initial module is $D_0=C$ since
$G_1/tB=T$. No $D_n$ has $I$-power torsion by the saturation just
proved. Each of its elements is carried into the embedded $C$ by
a power of $I$, since after clearing it is represented by an
element of $t^n B$. It follows that $T$ kills every $D_n$.
For a nonzero $p\in P$, if $p y=0$ in $D_n$, first multiply
$y$ into $C$ by a power of $I$, apply torsion freeness there
and then use saturation. Thus $p$ is injective on each $D_n$.

Choose a fraction-field basis and clear denominators of the finite
generators to embed $C$ in a finite free $P$-module. For $y\in D_n$
choose $a$ with $f^a y,g^a y\in C$. For corresponding coordinates
$u,v$ we have $g^a u=f^a v$. Since $f,g$ are distinct polynomial
variables, $u/f^a=v/g^a$ lies in $P$. These extended coordinates
are independent of $a$, linear and compatible with the embeddings
by using common powers. Injectivity follows by multiplying by
$f^a$. Hence the ascending $D_n$ stabilize by Noetherianity.
For some $r$ and all $n\ge r$,
$$
             G_{n+1}=tG_n+G_{n+2}.
$$

The intersection $L=\bigcap_n G_n$ is zero. Otherwise take
finite right generators $x_i$ of $L$. The left module map
$b\mapsto(bx_i)_i$ into a finite free module is injective by
primeness, since $bL=0$ implies $bBL=0$. In its cokernel
the kernels of powers of $t$ stabilize at some $a$. If
$(bx_i)_i=t^{a+1}v$ then $t^a v$ is already in the image.
Thus $b\in tB$ by injectivity. But a common power of $H$
takes all $x_i$ into $t^{a+1}B$. This would make a power of
$I$ zero, contrary to its nonvanishing on $O$.

Inducting in the recurrence yields
$G_{r+j}\subseteq t^jB+G_{r+j+1}$ for $j\ge1$ since
$tG_n\subseteq G_{n+1}$. In any fixed original degree $q$
the levels therefore stabilize once $j>q$, and the stable part
is zero by the intersection assertion. Descend in that degree
to obtain $G_{r+1}\subseteq tB$. Since
$G_1^{r+1}\subseteq G_{r+1}$ this proves $T^{r+1}=0$. It
follows that $X=\overline O$ for the single **connected** orbit
chosen in O5. This proves the assertion
[SingleOrbit](../../../CombUnipotent/Annihilator/OrbitInput.lean)
for every primitive ideal.

## O7. Dimension of a good symbol and growth

For a finite graded module over a polynomial ring with variables
of degree one, the exponent of cumulative dimension is precisely
the dimension of its support, provided the module is nonzero
and the grading is bounded below. Here are details permitting
simultaneous weight gradings as used below. A finite module
graded by degree and by a lattice has a finite filtration by
shifted quotients by homogeneous prime ideals. Among annihilators
of nonzero homogeneous elements choose a maximal one by
Noetherianity. It is prime on homogeneous products since a
nonzero homogeneous multiple of the chosen element has the same
annihilator. It is prime on all products by using a translation
invariant lexicographic order on the grading group and taking
the highest terms in the quotient. Iterate on the quotient by
the cyclic submodule so obtained. The lifted chain terminates
by Noetherianity. A common weight shift can be removed first.

For the growth exponent alone use [I179](../lifts/finite-projection.md)
on the entire module. The faithful action of its
annihilator quotient on a finite list of generators
supplies the matching lower bound, including nilpotent
layers. Here is also the calculation using the filtration.

For each such domain quotient choose $a$ linear coordinates
over which it is finite by [I178](../lifts/finite-projection.md).
They are independent and $a$ is the dimension by O1. Its cumulative
growth is bounded below by the polynomial ring on them and
above by a finite sum of shifted copies via homogeneous generators.
These bounds have degree $a$. The exact graded sequences and the
union of supports by localization prove the assertion. This works
also with no lattice assigned. A cyclic vector in an arbitrary
module uses the cyclic submodule and word filtration only, and
the zero vector has zero growth. This proves the bound in
[CyclicGrowth](../../../CombUnipotent/Annihilator/OrbitInput.lean).
In particular the word exponent of $U/J$ equals the dimension
of its PBW variety including in the presence of nilpotents.

## O8. The cyclic numerator with its generic lengths

Allow any nonzero highest generator of shifted parameter $\nu$,
without simplicity. With $X=Uv$ give it the filtration $U_jv$.
It is a quotient of an ordinary Verma, and weight spaces have
finite dimension by PBW. The symbols of the Borel kill the
graded cyclic generator and hence the entire graded module by
commutativity. Thus the symbol is a graded cyclic module over the
ring of the $N$ negative root variables on $\mathfrak n$, of
weights $-\alpha$. Write $Y$ for its support and $a$ for its
dimension. The graded weight multiplicities sum to those on
$X$ by exhaustiveness and finiteness in each weight. With the
top generator assigned weight zero its weight series must be
multiplied by $e^\nu$ to give the shifted profile, since label
$\mu$ means actual weight $\mu-\rho$.

Apply the prime filtration of O7. Each factor is a shift of the
coordinate ring of an irreducible closed cone $Z$ stable under
the Cartan. Its weight dimensions are the dimensions of the
spans of the monomials of that weight restricted to $Z$, because
the defining ideal is homogeneous and radical. Use
$$
 D=\prod_{\alpha>0}(1-e^{-\alpha}),\qquad
 q_Z(x)=\sum_{\mu}(D\,\operatorname{ch}\mathbb C[Z])_\mu
                                  \mu(x)^{N-\dim Z}.
$$
For precision, multiplication by $D$ gives finite support. In the
polynomial ring use a degree-first monomial order. The leading
ideal is generated by finitely many monomials and each leading
relation can be taken homogeneous for both gradings, by selecting
the degree and weight of the leading term. The normal monomials
give a basis by reduction, since a nontrivial relation would
contradict normality of its leading monomial. Cut each exponent
at a threshold larger than every minimal leading exponent in
that coordinate and separate the finitely many smaller values
into singletons. The complement of the leading ideal is a
disjoint finite union of translated coordinate orthants. Each
orthant series has denominator a subproduct of $D$ with the
remaining coordinates fixed. This proves finiteness as an
identity of coefficients. Every coefficient is a finite sum by
positivity of the simple-root heights.

The maximum number of free coordinates is $\dim Z$ by unweighted
growth and O7. After multiplying by $D$ the formal exponential
substitution of [L6](lines.md) gives first degree $N-\dim Z$.
For each largest orthant the coefficient at a direction $x$ is
the product of the positive roots on the fixed coordinates, so
the sum is strictly positive for every strictly positive real
direction. In degree $j$ the moment equals $j!$ times this
exponential coefficient. In particular $q_Z$ is exactly the
[coordinate moment](../../../CombUnipotent/Annihilator/CoordinateSeries.lean),
including the factorial. Shifts multiply by an exponential with
constant term one and do not change first terms.

The degree $N-a$ moment of $D$ times the shifted profile is
therefore
$$
       \sum_{\substack{Z\ \text{component of }Y\\ \dim Z=a}}
         \operatorname{length}_{\mathfrak p_Z}
         ((\operatorname{gr}X)_{\mathfrak p_Z})\,q_Z .
$$
Indeed every prime of dimension $a$ in the filtration gives a
top component by strict drop in O1, and localization at that prime
leaves exactly the factors with that same prime, each once over
the residue field. The formula is nonzero by positivity, and all
lower moments vanish. It gives [CyclicTerms](../../../CombUnipotent/Annihilator/CycleInput.lean)
with the required profile for arbitrary complex $\nu$, also for
a point support and for an empty set of roots.

## O9. The orbit of a highest weight label before Springer

Let $J$ be primitive at a dominant $\nu$. Choose a live $w$ by
C-3.16, and put $X=L(w\nu)$. By O5–O6 the PBW variety of $J$
is $\overline O$ for one connected orbit. Its dimension is $2d$
where $d$ is the word exponent of $X$ by the finite window and
O7. The symbol support of $X$ is contained in
$\overline O\cap\mathfrak n$ by the Borel relations and the
annihilator symbols. It has dimension $d$ by O7. Thus all of
its top components are orbital closures of $O$ by O4.

Write $\Gamma(O)$ for the span of the $q_Z$ over **all** the
orbital closures of dimension $d$. By O8 the first moment of
$X$ is nonzero in $\Gamma(O)$. The translated Verma expansion
and the live rule identify it with $B_w(-,\nu)$ of order
$m=N-d$ by L6, since the shifted Verma numerator is just
$e^{g\nu}$ for label $g$. Rank one and the nonzero coefficient
therefore give
$$
           0\ne p'_w\in\Gamma(O).
$$
This proof uses the actual singular evaluation. It does not
require an assertion of constancy of the orbit on a parameter
grid. In the first-degree image of L10 the vector $p'_w$ belongs
to the irreducible ambient type $j_H^W S_D$, where $D$ is the
double cell of $w$. Indeed it is the value of its matrix on
the regular reference power, with the same polynomial used for
$\nu$. Hence any proof that $\Gamma(O)$ is simple for $W$
identifies it with this very subspace by the common nonzero
vector. The geometric identification of $\Gamma(O)$ is the
remaining step in that argument.
