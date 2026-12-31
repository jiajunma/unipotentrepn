# From invariant equations to the primitive ideal

We use a polynomial calculation for the input to
[the Verma comparison](../../../../papers/BMSZ_annihilator_varieties.tex#L657).
All enveloping algebras and coordinate rings are over $\mathbb C$.
Use the connected adjoint group $G$, the Killing identification on
the derived algebra and a nondegenerate form on the centre. The
group can be trivial. The central coordinates are independent linear
invariants. Delete them for D1–D5 and restore them by setting them
to zero in the graded quotient.

## D1. Restriction and homogeneous generators

Write $r$ for semisimple rank and $N$ for the number of positive
roots. Restriction of invariant polynomials from $\mathfrak g$ to
$\mathfrak h$ is injective. The map $(g,h)\mapsto ghg^{-1}$ has
surjective derivative at $(1,h)$ for regular $h$ by the root
decomposition. A polynomial vanishing on its image therefore vanishes
on an open ball. For surjectivity in degree $d$, powers $\lambda^d$
of root lattice directions span the homogeneous polynomials by
polarization and interpolation in integer coefficients. Average
over $W$. Each resulting orbit sum with its repetitions extends by
the trace of the $d$-th power in a virtual finite module, by the
finite character argument of [W2–W4](weights.md). This works also
in degree zero. Infinitesimal invariance and invariance by $G$ agree
since the adjoint root exponentials generate $G$.

We prove polynomiality of the Weyl invariants using the weight lattice
$P$ of the semisimple algebra here, regardless of the allowed $Q$.
The orbit sums of the fundamental weights generate $\mathbb C[P]^W$
freely. A monomial in these sums has highest dominant weight equal
to the sum of the indicated weights, with coefficient one. Each
other dominant weight in it is strictly below that sum, since
a dominant weight minus any orbit translate is a sum of simple
roots with nonnegative integral coefficients. To see this last
fact, ascend from the translate by reflecting in negative simple
coordinates. Pairing with a fixed strictly dominant direction
increases at each step and the orbit is finite. Every dominant
weight has unique nonnegative fundamental coordinates. There are
only finitely many smaller dominant weights below any fixed one
in root order, by the coroot height bound. Triangular elimination
gives the assertion including algebraic independence.

Here are details of the passage to polynomials. Put $B=\mathbb C[P]$
and $\mathfrak a$ the augmentation ideal. Its invariant subring
$A$ has maximal ideal $\mathfrak m=A\cap\mathfrak a$. Each Laurent
generator and inverse is integral over $A$ by its orbit polynomial,
so $B$ is finite over $A$. Invariant functions separate distinct
finite orbits by interpolation followed by averaging. Thus
$\sqrt{\mathfrak m B}=\mathfrak a$ and some power of $\mathfrak a$
is contained in $\mathfrak m B$. Averaging is an $A$-linear
projection, so $A\cap\mathfrak m^k B=\mathfrak m^k$ and averaging
lifts invariant residue classes. Consequently the completion
$\widehat A_{\mathfrak m}$ is the invariant part of the formal
power series ring at the identity. The substitution
$e^\lambda\mapsto\sum_{d\ge0}\lambda^d/d!$ is $W$-equivariant
and invertible there by the formal logarithm in each fundamental
coordinate.

For the graded polynomial ring of the Cartan the same orbit
polynomials give finiteness over its invariant subring $C$.
This invariant subring is finitely generated. Generate the ideal of
positive invariants in the polynomial ring by a finite homogeneous
list of such invariants. Average the coefficients of an expression
in that list and induct on degree. The same completion argument
at the origin shows that the completion of $C$ at $C_+$ equals
$\widehat A_{\mathfrak m}$. Hence $\dim C_+/C_+^2=r$, by reduction
of the two completions modulo the squared maximal ideal and the
polynomial presentation of $A$. Homogeneous lifts of a basis
generate $C$ by induction on degree. There is no relation among
them. Integrality gives transcendence degree $r$, since adjoining
the coordinates is algebraic on fraction fields. Denote their
invariant lifts by $p_1,\ldots,p_r$.

## D2. The zero set and the Jacobian

Every element lies in a Borel. The incidence condition is closed
over the projective flag variety and its projection is closed and
contains the dense union of regular Cartans. For the closed projection
assertion, at an empty projective fibre a power of the homogeneous
coordinate ideal belongs to the specialized ideal by the affine
radical test. Surjectivity onto the forms of this degree persists
where the same full size minor is nonzero. The flags, their charts
and the opposite cell coordinates are constructed in
[the flag proof](../casian/flags.md).

In a Borel conjugate by positive torus powers contracting the
nilradical, using a strictly dominant integral cocharacter. Values
of invariants agree with those on the diagonal part. The invariant
equations thus vanish exactly on the union of the nilradicals,
since invariants separate finite orbits. This is precisely the
nilpotent cone. In the triangular adjoint matrix the diagonal entries
are the roots on the diagonal part and zeros, so nilpotence is
equivalent to its vanishing in the semisimple Cartan. The cone is
irreducible, being the image of $G\times\mathfrak n$. Its function
field has transcendence degree at most $2N$ since the bundle of
nilradicals has a dense chart with $2N$ coordinates. Indeed $G$
is irreducible by the open product chart and connectedness, the
bundle trivializes on flag charts, and a dominant map injects
function fields.

On the Cartan the Jacobian of the $p_i$ is a nonzero constant
times $\prod_{\beta>0}\beta$. For a point with trivial stabilizer,
any first jet is the jet of an invariant polynomial there. Prescribe
its translates at the finite orbit by Chinese remainders for powers
of the distinct point ideals and average. Hence the differentials
span, by D1. At a generic point of one mirror use second jets
invariant under its stabilizer of order two. The stabilizer statements
follow from chamber freeness, applied to the real part and then to
the imaginary part. Prescribe tangential linear coordinates and
the square of a normal coordinate. The resulting determinant has
a simple zero in the normal direction. It is a polynomial multiple
of the Jacobian by D1 and the chain rule. The Jacobian vanishes
on that mirror by invariance and therefore has order exactly one
there. No other factor is possible by factorization and the radical
test. Empty products are one.

Let $\pi$ be the linear bivector $\pi_x(a,b)=(x,[a,b])$ and fix
a volume form on the algebra. The form is invariant since the
adjoint operators have trace zero. Contract it with $\pi^N$,
using exterior power. On regular Cartan elements this is a nonzero
constant times $dp_1\wedge\cdots\wedge dp_r$. Both forms kill
orbit directions and the paired positive and negative root lines
give precisely the Jacobian product on the complementary Cartan.
Equality follows everywhere by conjugation and density. Take
$e=\sum_{\alpha\ \mathrm{simple}}e_\alpha$ and
$h=2\rho^\vee$. Normalize the negative simple vectors by
$[e_\alpha,f_\alpha]=\alpha^\vee$ and take the coefficients
of $f$ to be those of $h$ in the simple coroots.
The cross brackets vanish and $e,h,f$ satisfy the three
$\mathfrak{sl}_2$ relations. Every weight of $h$ on the algebra
is even. In each irreducible string exactly one vector has weight
zero and one is killed by $e$. Thus the centralizer of $e$ has
dimension $r$ and the rank of $\pi_e$ is $2N$. The differentials
$dp_i$ are independent at $e$. For $r=0$ the assertion follows
directly for the one-point cone.

## D3. Why the equations give the reduced ring

We give the commutative algebra explicitly. Suppose $S$ is a
polynomial ring on $m$ variables, and $I$ is generated by $r$
homogeneous forms $p_i$ of positive degrees with nonempty irreducible
zero set of transcendence degree at most $m-r$. Assume their
differentials are independent at a point of the set. Then $I$ is
prime, and $S$ is free over the polynomial algebra on the $p_i$.

In the reduced quotient choose $d$ linear forms over which it
is finite, by the following elimination. If the coordinate images
are dependent, choose a nonzero homogeneous relation, and take
the last coordinate direction where the form does not vanish.
A linear change and rescaling makes the relation monic in this
coordinate. Delete it and repeat in the subring generated by
the other coordinates until they are independent. Thus $d$ is
the transcendence degree of the reduced quotient. Setting the
$d$ surviving coordinates equal to zero leaves only the origin,
since a finite homogeneous quotient over the field has nilpotent
positive-degree ideal. Complete the list to $m-r$ linear forms
$y_j$, initially allowing even repetitions if necessary.

The $m$ forms $f=(p,y)$ generate an ideal containing all $z_i^a$
for one positive $a$, where $z_i$ are the polynomial variables.
Use the exterior Koszul complex with differential contracting
by the list. The complex for $z_i^a$ has homology only in degree
zero, by tensoring the one-variable injective complexes over the
field. In the tensor over $S$ of the two complexes this gives
zero total homology in degrees $>m$. In detail one can remove
an outermost term of a cycle by a boundary along the exact
direction, starting with largest $f$-degree, and descend since
each such term has strictly positive power-complex degree.

If $i>0$ is maximal with nonzero homology for $f$, choose a
nonboundary cycle there times the top exterior generator for
the powers. Each $z_j^a$ acts trivially on this homology, by
exterior multiplication for an expression in the $f$'s. The
power boundary is thus an $f$-boundary. Correct it in bidegree
$(i+1,m-1)$ with the sign of the tensor differential. At every
later step the new error is an $f$-cycle above $i$, by
anticommutation, so can again be corrected. This ends in a
total cycle of degree $i+m$ which cannot be a boundary by
its top power component. This contradiction proves exactness
in positive degrees.

Deleting the last entry gives the exact homology sequence of
the cone of multiplication by it. Multiplication is surjective on
positive homology of the shorter list. Positive degree and the lower
grading bound force that homology to vanish. In degree zero the same
sequence gives injectivity of multiplication on the previous quotient.
Induct to get regularity of the entire list, in any order. Thus the
Hilbert series of $S/(p)$ equals that of $S/(p,y)$ divided by
$(1-t)^{m-r}$. Lift a homogeneous basis of the latter quotient.
Over an abstract polynomial ring in the $y_j$ the resulting free
module surjects onto $S/(p)$ by degree induction, and equality
of the series gives injectivity in every degree. The identical
argument with the $p_i$ and the corresponding degrees shows
that $S$ is free over $\mathbb C[p_1,\ldots,p_r]$ by lifting a
homogeneous vector space basis of $S/(p)$.

Write $T=S/(p)$. At the specified point with independent
differentials complete the $p_i$ by affine coordinates to a
formal coordinate system, solving successive homogeneous degrees
using the invertible linear part. The completed local quotient
is a power series ring. The local ring injects into it by
[the separated completion argument](../ac/eigenflags.md), so
has no nilpotents. Any nilpotent of $T$ is therefore killed by
an element nonzero at that point. Inverting the nonzero polynomials
in the $y_j$ makes $T$ a finite dimensional algebra over their
fraction field. Its reduction is a nonzero domain, hence a field,
by irreducibility and freeness. The killing element remains nonzero
in this field since the reduced ring is a domain. It is a unit in
the finite algebra, by lifting the inverse across nilpotents.
Freeness over the $y_j$ now forces the original nilpotent to be
zero. This proves the claim, including $m=r$ and the empty list
with the evident empty complexes.

In D2, $m=r+2N$. All the hypotheses apply, so the ideal of the
cone is generated by the $p_i$. The proof gives a graded free
decomposition before any choice of infinitesimal character.

## D4. Algebraic action on the finite modules used here

If a finite semisimple-algebra module has weights in the root
lattice, it has an algebraic action of $G$ with the given differential.
We include a descent proof. On the open chart
$\bar N D N$ of the connected adjoint group ($D$ the adjoint torus)
put the negative, torus and positive matrices in that order.
Use exponentials of the root operators, which are polynomials by
the weight strings, and Laurent monomials on the weight spaces,
well defined by the lattice condition. Call the resulting regular
invertible matrix $A(g)$. For each factor, conjugation by the matrix
acts on the Lie operators by the corresponding adjoint action,
by the commutator series on a root group and the weight shifts on
the torus. Consequently
$$
 dA\, A^{-1}=dE(dg\,g^{-1})
$$
on the chart for the given differential $dE$. Indeed for a product
the right logarithmic derivative is the sum of each factor's right
logarithmic derivative conjugated by its predecessors. For a torus
monomial this derivative is the linear weight.

For $g,h$ sufficiently near one, $A(gh)=A(g)A(h)$ by differentiating
in $g$ and using the value at one. Two solutions of the same right
logarithmic equation have constant ratio with the inverse on the
left. This equality holds as a rational identity on $G\times G$
by irreducibility and the open chart. In particular it holds
whenever all three entries lie in that chart. For a given $g$
choose $h$ with $h,gh$ in the chart, possible by irreducibility,
and use $A(gh)A(h)^{-1}$ on the corresponding open neighbourhood.
The definitions agree on overlaps by the rational identity and
density of the chart. They give a regular map on the whole group
and the multiplication identity extends by density. This proves
the assertion without making a choice of a cover of $G$.

## D5. Multiplicities on the cone

Choose regular $a\in\mathfrak h$ with the distinct root values
pairwise different, by avoiding finitely many proper hyperplanes.
The common fibre $p_i=p_i(a)$ is the orbit of $a$ as a set.
Indeed in a Borel the diagonal is a Weyl conjugate of $a$ by
D1 and separation. Eliminate each remaining root coefficient
in order of increasing height by a root exponential, dividing
by the nonzero root value. The stabilizer is $D$, since it
normalizes the Cartan centralizing $a$ and no nonidentity Weyl
element fixes $a$.

We need regular functions on this closed orbit. A regular choice
of a conjugating element exists on an open cover. To see this,
for $x$ in the orbit form the sum of the zero eigenspace and the
eigenspaces of $\operatorname{ad} x$ with eigenvalues
$\alpha(a)$ for positive roots. The projector onto this sum is
a polynomial in $\operatorname{ad}x$ by interpolation, with
constant denominators and constant rank. Its image is a regular
map to the flags by the nonzero minor charts. It is the conjugate
of the specified Borel. Choose a lift in a flag chart and pull
$x$ back to that Borel. The diagonal there is $a$, since any
two lifts differ by the Borel group. The elimination just given
supplies a regular correction in its nilradical group. Thus
$gD\mapsto gag^{-1}$ has a regular inverse in these charts.

For a finite simple $E$ with $E_0\ne0$ all weights belong to the
root lattice by the highest weight construction. D4 gives the
action of $G$. Evaluation at $a$ identifies
$\operatorname{Hom}_{\mathfrak g}(E,\mathbb C[G a])$
with $(E^*)^D$. In fact a Lie intertwiner commutes with root
exponentials on each finite polynomial degree, and the inverse
sends $\ell$ to $v\mapsto(g a\mapsto\ell(g^{-1}v))$, regular
by the local lifts. Here $g a$ denotes the adjoint action.
The coordinate ring has the quotient filtration by polynomial
degree. Passing to the graded ring preserves the multiplicity
by splitting every finite step. Its graded ring is a quotient
of the cone ring since $p_i-p_i(a)$ vanish on the orbit and D3
identifies the whole ideal of the cone. Finite homogeneous
pieces split, giving multiplicity at least $\dim E_0$ on the
cone. For $E_0=0$ this lower bound needs no integration.
The same reasoning works after restoring the centre. When
the derived algebra is zero use the single point directly.

## D6. Central reduction and ordinary Vermas

Use PBW symmetrization for the $p_i$ and a basis of linear central
functions. Symbols of central elements are invariant. By D1,
subtracting polynomials in these central lifts decreases degree,
so the lifts generate the centre and are algebraically independent
by the associated graded calculation. The map from the centre to
shifted invariant polynomials is also an isomorphism. Its associated
graded map is restriction by the PBW scalar calculation of the
central character criterion. D1 and induction on degree give both
directions. In particular every character occurs. Evaluate its
values on the Cartan quotient by lifting the maximal ideal to
the polynomial ring, which is integral finite over invariants.
Explicitly the ideal generated upstairs is proper since averaging
would otherwise put one in the original ideal. A point in its
zero set gives the desired parameter.

For $M=M(\mu)$ put $\mathfrak m=\ker\chi_\mu$. The graded ideal
of $U\mathfrak m$ contains the invariant equations, since one
can subtract the central values. In the other direction order PBW
with negative root vectors first. An operator killing the highest
vector has no pure negative term in its top symbol. This follows
by projecting to the top negative degree of the free negative
module generated by that vector. Terms containing Cartan factors
lose degree, and positive factors on the right vanish. Thus the
symbol vanishes on $\mathfrak b^\perp$. If the whole module is
killed, adjoint stability under the root exponentials gives
vanishing on the union of its conjugates, the cone of D2 with
the central coordinates zero. D3 forces equality of the graded
ideals of $U\mathfrak m$ and $\operatorname{Ann}M$. Successive
subtraction in the PBW filtration gives
$$
 \operatorname{Ann}M=U\mathfrak m,\qquad
 \operatorname{gr}(U/U\mathfrak m)=\mathbb C[\mathcal N].
$$
This argument applies at singular characters too.

## D7. A dominant Verma detects exact-block ideals

Write $A_\chi=U/U\ker\chi$ and let $M$ be an ordinary dominant
Verma at $\chi$. For every two-sided ideal $J$ over $\chi$
one has $\operatorname{Ann}(M/JM)=J$. In particular, if
$J$ is primitive the simple-layer argument gives a highest
weight witness. Use [the finite endomorphism calculation](../../../../papers/BMSZ_annihilator_varieties.tex#L746)
and [the projective lift](../../../../papers/BMSZ_annihilator_varieties.tex#L802).
In the first calculation D5 supplies the lower bound and D6 supplies
the kernel. For the upper bound, if a nonzero $c$ kills a vector
modulo a torsion submodule and $b$ kills its image under $c$,
then $bc$ kills the original vector and is nonzero by PBW.
This justifies the torsion extension step. For the projective
lift choose a basis of the adjoint span containing the given
element if it is nonzero. Its column then expresses the element
in $J$ modulo $U\ker\chi$, proving the assertion for every such
ideal before using primeness. Only endomorphisms of ordinary
Vermas occur.

Here is also why the central character restriction accounts
for all primitive ideals. A simple is cyclic and has at most
countable vector space dimension by PBW. Its commuting endomorphism
division algebra embeds as a vector space by evaluation at a
generator. If one element $T$ were transcendental, all
$(T-c)^{-1}$ for $c\in\mathbb C$ would be linearly independent,
by clearing finitely many denominators and evaluating the
resulting polynomial at each pole. This contradicts the dimension
bound. A split polynomial annihilating $T$ forces one linear
factor to vanish in a division algebra. Thus the centre acts by
a character, which occurs by D6.

On a simple admissible finitely generated pair choose a simple
$U$-quotient by the maximal submodule principle. The union of
a chain of proper submodules stays proper since the finite
generating set cannot be covered. The ideal of the quotient is
stable under every inner automorphism by the adjoint PBW
filtration, hence under every compact component in the prescribed
class. Its action on the original pair has image in the intersection
of all compact translates of the kernel. This intersection is a
proper subpair and so is zero. Therefore the two annihilators
agree. This last assertion uses the full compact group throughout.
