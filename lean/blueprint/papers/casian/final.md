# Which surviving parameters give final characters?

[Counting v4, Remark 4.3](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=29) · [#735](https://github.com/jiajunma/unipotentrepn/issues/735) · [ABV, Chapter 11](https://math.mit.edu/~dav/abv.pdf#page=73) · [Flag coordinates](coordinates.md) · [Rank-one tests](cross.md) · [Continuation](families.md)

The dominance test (3.3) concerns **integral** root
pairings. The definition of a limit character tests the
sign on **every** positive imaginary root. On a cover
these tests can disagree even at a regular parameter.
Consequently the last map in C-4.3 needs a chamber
convention. We prove the corrected bijection for every
group in §4, and the stated map for linear groups. The
proof uses affine charts, modules on a projective line
and two finite triangular matrices. It does not require
a classification theorem at singular parameters.

## H1. The data and the correction

Use the pair category of §4 with the entire compact
group. Work at a stable Cartan $H=T A_s$ and up to
real conjugacy as in L1. A marked parameter
$(H,\xi,\Gamma)$ has physical positive system
$P=\xi\Delta^+$, imaginary subsystem $I$ with
positive part $I^+$, real subsystem $D$ with positive
part $D^+$, and $\lambda=\xi\nu$. Use (4.2) for
$\delta(P)$ and L1 for $p(P)$ as a character of $T$.
For a real root $a$ write $r_a$ for rotation by
$\pi$ in the rank-one group, with the convention of
[W2](cross.md). Use additive notation for tensoring
a type by a character. Put
$$
       \sigma_P=\Gamma_\nu|_T+p(P),\qquad
       e_P(a)=\langle\rho(P)-\rho(D^+),a^\vee\rangle .
                                                               \tag{H1}
$$
Call a singular real root a parity root if the
eigenvalues of $\sigma_P(r_a)$ all equal
$-(-1)^{e_P(a)}$.

An ordinary final character of infinitesimal
character $W\nu$ consists, up to real conjugacy,
of $H$, $I^+$ and an irreducible $H$-type $F$.
Recover $\lambda=dF-\delta(I^+)$ in the given
infinitesimal orbit. Require

* $\lambda$ nonnegative on the positive imaginary
  coroots,
* each simple root of $I^+$ singular at $\lambda$
  noncompact,
* no singular real parity root, using $F$ for
  $\Gamma_\nu$ in (H1) and any system extending
  $I^+$.

A point is called ordered here if on every positive
coroot its pairing is zero or has positive real
part or has zero real part and positive imaginary
part. In particular the positive singular roots
are a standard parabolic subsystem's positives.
For a dominant point in (3.3), choose $w$ with
$w\nu$ ordered and carrying the positive roots
vanishing at $\nu$ to positive roots. On the
simple coherent family $B$ attached by (4.4) to
a surviving label use the label of
$$
        (wB)(z)=B(w^{-1}z)\quad(z\in w\Lambda)
                                                               \tag{H2}
$$
in the new coset. Apply the displayed map in
C-4.3 there, evaluating at $w\nu$. This is the
correction. The change in (H2) is a change on
**simple families**. It is not prescribed to be
the cross action on standards.

## H2. Comparing the two character conventions

The imaginary pairings are real. Indeed the coroot
multiplied by $i$ is in the real compact Lie algebra
and the compact differential is skew-Hermitian.
The shift is a real root sum. Both half sums in
(H1) pair integrally with a real coroot, by the
simple-coroot calculation in their respective root
systems. Conjugation by $t\in T$ fixes $r_a$ or
takes it to its inverse according to $a(t)=1$ or
$-1$. Thus the eigenspace for either specified
sign is stable under $T$ and is zero or the whole
type. The rotation has finite order by W2–W3, so
there is no unipotent part. Its inverse gives the
same test.

For an integral root character $\beta$ one has
$\beta(r_a)=(-1)^{\langle\beta,a^\vee\rangle}$,
by integrating the adjoint strings of the real
rank-one triple. This applies also to lattice
characters through $\iota$, by the same finite
strings in the defining complex group. Reversing
one simple real root does not change $p$, and
changes the two half sums by the same root.
Reversing a simple complex $\beta$ loses $\beta|_T$
in $p$. Either a positive pair is broken or a
negative one contributes its negative restriction.
This change on $r_a$ is precisely the change of
the sign in (H1). Any two systems extending $I^+$
can be joined by these steps. Use a segment between
generic chamber points, retaining the strict
imaginary inequalities and avoiding intersections
of distinct walls. This proves choice independence.

Here is the identification with
[ABV (11.2)–(11.6)](https://math.mit.edu/~dav/abv.pdf#page=73)
and [(11.10)–(11.13)](https://math.mit.edu/~dav/abv.pdf#page=77)
in the domain of (11.1). Use ordinary representations
of the group itself, or retain the specified type
on its central cover. Start with an order testing
the split coordinates first, extending $D^+$ and
then $I^+$. A generic split vector in the given
real chamber exists by avoiding the remaining
nonzero restrictions. No pair $\beta,\theta\beta$
of complex roots is then positive together. On
the compact part $\rho(P)$ has differential
$\rho(I^+)$, and $p(P)=2\rho(I_c^+)$, with $I_c$
the compact subsystem. Thus on the Cartan cover
$$
       (\Lambda^{\rm can}+\rho(P))|_T=F|_T+p(P).
                                                               \tag{H3}
$$
In fact either side determines the other. Pull the
right side back and subtract the rational half sum
on the torus cover. On the split vector group
use differential $\lambda$ for $\Lambda^{\rm can}$.
Its compact differential is also $\lambda$,
since $\delta=\rho(I^+)-2\rho(I_c^+)$. The kernel
type is the original type times the inverse of the
half-sum type, equal to that type times $z(\rho)$
since twice the half sum is integral. Explicitly
one may pull back by the squaring isogeny of the
complex torus and use the character $2\rho(P)$
there. Products or differences with integral
characters then descend on the original torus.
This works for a noncommutative inverse image
of the Cartan as well, by tensoring its representation
with these scalar characters.

On changing a split-first order to another such
order the reversed complex roots occur in conjugate
pairs $\beta,-\theta\beta$, trivial together on $T$.
The reversed real letters contribute their sign
characters, exactly (11.4). Thus changing the
auxiliary real order with the twist of (11.6)
keeps $F$ fixed, and conversely. At a fixed real
order the complex reversals proved above give
(H3) for arbitrary extending $P$. Formula
(11.10)(g) at a singular real root now gives
(H1), since the two exponential signs agree.
This proves the comparison including the equivalence
relation. For the larger Harish-Chandra class
the ordinary description makes sense directly
by F3–F4 without a choice of an algebraic real
group in (11.1).

## H3. Ordinary extension at arbitrary scalar

We will use the following algebraic version of the
[regular flag argument](../klv/extensions.md). In
this section the group need not be classical and
the scalar parameter need not be rational.

Use the algebraic compact group $J$ of F1. Each
orbit inclusion in the flag variety $Y$ is affine.
Indeed in the diagonal orbit of $(y,\theta y)$ the
map to the first flag has affine-space fibres and
is a product over each of the translated F2 charts,
by the root elimination of E1. The orbit therefore
maps affinely to the product by the graph argument
of E1. Pull back by $y\mapsto(y,\theta y)$ and take
the open and closed components forming the orbit.
For this last assertion the orbit of the pair is
preserved by interchange followed by $\theta$ in
both factors. At a fixed point its invariant tangent
is the image of $\mathfrak k$ by averaging. The
fixed set is smooth there, using the average of
local coordinates with their transforms by the
tangent involution. Hence the $J$-orbits are open
in it, and closed since the others are open. They
are algebraically closed there by constructibility
and ordinary density in their algebraic closures.

On an orbit $O$ use an irreducible type $\sigma$
of L1 and the homogeneous module of L5, with the
normal determinant as in (18). Use normal extension
off the boundary, then ordinary open push across
the boundary. There are no higher pushes. On each
affine chart the normal order quotients live on an
affine part of $O$, and cohomology commutes with
the filtered union by the finite open calculation
D4. The result is quasi-coherent over functions
and strongly equivariant as in L6. We prove
coherence over operators without a monodromy
restriction.

In an opposite chart of dimension $n$ the ring is
the Weyl algebra by P1 at the fixed scalar. Over
each component of the orbit in this chart take
the function field $L$ of transcendence degree
$d$ and put $c=n-d$. A section injects into the
sum of these generic normal modules. Indeed it has
bounded normal order on the orbit by quasi-compactness,
the top symbol is in a vector bundle there and
a section vanishing on the open domain of ordinary
push is zero. A component of the generic module
has the unique expressions
$$
                 \sum_{b,i}\partial_z^b(f_{bi}v_i),
                 \qquad f_{bi}\in L,                            \tag{H4}
$$
with $v_i$ a basis of the kernel of the equations
and $\partial_z$ a choice of $c$ constant coordinate
directions projecting to a basis of the normal space.
For instance choose $d$ restrictions $x$ of the
remaining coordinates giving a separating
transcendence basis, so projection is étale near
the generic point. Then the equations are locally
$z_j-z_j(x)$ in étale coordinates, and D1 or the
normal-order symbols give (H4).

Multiplication by a coordinate commutes to the
right in (H4), lowering normal order in the
commutator. Constant derivatives commute with
$\partial_z$. On a coefficient vector a derivative
in $x$ is a tangent derivative along the graph
minus a sum of multiples of $\partial_z$ with
coefficients $\partial_x z_j$. Tangent derivatives
preserve the kernel, by the commutator with an
equation, and act there by field derivations plus
fixed matrices. In these descriptions lift field
coefficients independently of $z$ in the étale
chart. In particular each letter increases normal
order by at most one and uses only a fixed finite
list of rational coefficients and first derivatives
in $L$.

Take a field basis over $\mathbf C(x)$ and express
the multiplications and the derivatives of basis
vectors by matrices over $\mathbf C(x)$. Fix a
nonzero polynomial $D$ clearing all denominators
in this finite list. We need a
degree bound with slope **independent** of the
initial set. For this enlarge $D$ once as follows.

Localize the ambient chart on a common dense
principal open of each component where its part
of $O$ is closed smooth, the chosen projection
is étale and the kernel basis regular. On that
open the ambient sections already lie in the
module (H4) with coefficients regular there.
Indeed use the global constant normal derivatives
on the chart and remove the top order successively
by the regular inverse of the normal projection
and the kernel basis. The coefficient ring of this
principal open on the component is a finitely
generated algebra. Include the multiplication
matrices of its finitely many generators in the
list defining $D$. All possible initial entries
now belong to $\mathbf C[x,1/D]$ in the field
basis, increasing $D$ for the unit vector if
necessary. Such opens exist by deleting the
closed boundary and the degeneracy loci near
each generic point.

Consequently at length $k$ one may use denominator
$D^{Ck+C_0}$ with numerator degree and normal order
at most $Ck+C_0$, for a fixed $C$ and an initial
$C_0$. Differentiate $P/D^u$ by the quotient rule,
increasing the exponent by one and the degree by
at most $\deg D$ before multiplying by the fixed
matrices. Enlarging the common exponent with its
corresponding numerator cost proves the bounds
inductively. The number of monomials in $x$ and
normal derivatives gives growth of degree at most
$d+c=n$, with a bound on the degree-$n$ coefficient
independent of the initial set.

For clarity, in any nonzero finitely generated
Weyl module with word filtration $F_k M$ on finite
generators the action gives an injection
$$
      F_k A_n\hookrightarrow
           \operatorname{Hom}(F_k M,F_{2k} M).
$$
If an operator killed $F_k M$, a commutator with
one letter would kill $F_{k-1}M$. Successive
commutators on a nonzero top monomial give a
nonzero scalar in at most $k$ steps, impossible.
The dimension on the left has degree $2n$.
The dimensions on the right use the eventual
polynomial of a finite graded module over the
polynomial symbol ring. One obtains this polynomial
by induction on the variables, taking kernel and
cokernel of multiplication by the last variable
and summing first differences. Thus the degree
of growth of a nonzero module is at least $n$,
and in degree $n$ the leading coefficient is at
least $1/n!$ by finite differences. This holds
for induced good filtrations too since two finite
good filtrations bound each other up to constant
shifts, by expressing their finite leading generators.

In a chain of finitely generated submodules of
the sections take induced filtrations from the
largest. These are good by graded Noetherianity
and the leading coefficients add. Each strict
step costs at least $1/n!$. The uniform bound
above bounds every finite chain. Taking finite
sets of sections successively therefore terminates
at the entire module, which is finitely generated
and of finite length. Finite presentations localize
by P1. This proves coherence and finite length
on all charts, including $n=0$.

## H4. The two regular bases for §4

Take the flag with roots $R=-P$ for the submodule
convention. Its physical scalar at $q\in\Lambda$
and its flat type, before the normal determinant
of L5, are
$$
   t=\xi q-\rho(P),\qquad
   \sigma_R=\Gamma_q|_T-2\delta(P)+p(-P).                         \tag{H5}
$$
These are (K12) and L1 with the changed imaginary
signs. The shift $-2\delta$ uses integral root
characters, including on the components. Write
$\mathcal I_\gamma(q)$ for H3 on this label.

It has a unique simple subobject
$\mathcal L_\gamma(q)$, in the category with
$J$ action. A nonzero subobject must meet the
leading orbit by the definition of ordinary push.
There the equivariant module is simple by (18)
and transitivity, so two nonzero subobjects have
nonzero intersection. Finite length gives the
claim and every other factor lies on the proper
boundary. Conversely a simple equivariant module
is obtained this way. Its support is closed by
using the support of its coherent order symbols
projected along conic fibres, equivalently testing
intersection with the zero section. On a maximal
orbit of the support, after removing the other
closures and the boundary, the module is given by
(18). Indeed functions vanishing there act locally
nilpotently by localization, and D1 takes the
common kernel. It is coherent over functions on
the orbit since the tangent letters are generated
by compact fields, and on a finite set of generators
the group translates suffice. More explicitly,
the normal basis makes the kernel finitely generated
over tangential operators by expanding operator
generators. Choose an equivariant coherent
function submodule containing those finitely many
generators locally. Such submodules exhaust any
equivariant quasi-coherent sheaf here. Twist to
clear denominators on finitely many flag opens as
in L3 and take finite algebraic group spans of
sections as in L4, using a linearized projective
embedding. The same argument works on a stable
open by extending quasi-coherently by ordinary
push first. The submodule is stable under the
compact fields and therefore all tangential
operators. It is a homogeneous bundle by pulling
back to the group. Its stabilizer action has the
prescribed scalar differential after removing
the determinant by (18). The connected unipotent
part is trivial and the component algebra is
semisimple by compact averaging. Project to an
irreducible summand and use restriction adjunction
to embed the original simple into the corresponding
ordinary push. This proves exhaustion. Restriction
recovers the orbit and the type uniquely.

Evaluation of sheaf cohomology with alternating
signs gives two coherent families $I_\gamma$ and
$B_\gamma$. Here is the argument at all twists.
Cohomologies have finite generation, admissibility
and the required central action by D4, L2 and the
bounds of L4. Tensor by a line of weight $\xi\beta$
for $\beta\in Q_\iota$ shifts $q$ to $q+\beta$,
by (H5), the diagonal differential and the inverse
line twist. This carries ordinary pushes and simple
subobjects to their counterparts. The lines exist
on the same flag since the complex group of §4
has the same derived flag variety by the hypotheses
on $d\iota$. The compact action through that group
is algebraic on $J$ by F1. Filtering the trivial
bundle of a finite tensor through $\iota$ by its
Borel weight lines gives the tensor equations as in
[W1](../klv/families.md). At a regular dominant
$q$ in (3.3) the system $-P$ is antidominant in
the sense of L3. All higher cohomologies vanish
and L4 identifies these sections with the two
regular bases of pairs. For the simple basis this
also uses the fact that a simple of generalized
character has exact character. The matrix of
the ordinary sections has ones on the diagonal,
nonnegative entries and only proper boundary
terms off the diagonal. C-4.1 transfers this
matrix and both bases to families on the whole
coset.

## H5. Comparison with the submodule standard

We explain the identification with (4.4) in the
generality of §4. This also specifies how to use
the regular formula with nonreal parameters.
The [compact Cartan](../klv/compact.md) and
[parabolic](../klv/standards.md) calculations
Z1–Z7 use rational frames at one step and lines
as the inducing types. The following modifications
prove the assertion without either restriction.

First, on a partial flag use P1, dividing out
the moving parabolic radical and the derived
algebra of its Levi, setting the remaining
central Lie generators equal to the prescribed
scalars. On any parabolic chart the section
calculation of P1 gives ordinary operators. Lifts
differ by the scalar on the logarithmic derivative
of a Levi transition. Thus, on a projection to
these flags when the twist is zero on the derived
fibre, there is ordinary relative differentiation.
The projection and base changes of (K50) use
ordinary operators on each base chart. Replacing
a horizontal lift adds a vertical field and the
same scalar on source and target. The field acts
null homotopically by contraction, so all formulas
descend at arbitrary scalar. The same argument
works for a product projection with a twist pulled
back from either factor, taking the other as the
fibre. For an equivariant pullback under an action
map, keep the moving Lie letters. In coordinates
$x=jx'$ a derivative in $j$ holding $x$ fixed
acts on the $x'$ module by the infinitesimal
letter at $x'$ for the motion by the inverse
group element, with the action sign of P1.
Indeed $\partial_X$ at $j\exp(uX)$ becomes the
derivative at fixed $x'$ plus the letter $X$
on $x'$, and a target letter $Z$ becomes
$\operatorname{Ad}(j^{-1})Z$. These substitutions
preserve commutators, kill the moving radical
and preserve the vertical scalar. They give inverse
changes of operators.

For the Levi centralizing $A_s$ set
$s=\# I_c^+$ and use $F_q=\Gamma_q|_T+2\rho_c$
in (K57)–(K59), with $\rho_c=\rho(I_c^+)$.
The negative Borel point module now has
$\dim F_q$ copies of the same Verma module
nonequivariantly. Their map into (K57) induced
by the identity on $F_q$ is an isomorphism.
Apply the L2–L4 simplicity argument of Z1 to one
scalar copy and compare PBW weight spaces. The
map is equivariant since the negative augmentation
is $T$-invariant. On the closed orbit the kernel
of its equations has full type $\Gamma_q|_T$
by the two determinant computations in Z1.
The compact functor complex (K59) uses the
whole type by the $T$-equivariance in Z2.

To compare this complex with sections, use
$D_0=J_L/T_{\mathbf C}$ of Z3, affine by the closed
semisimple tuple in F3. On $D_0\times Y_L$ move
the point module by $j$ and use the change of
operators above with twist from $Y_L$, the flag
of the Levi. This descends from $J_L$ since the
derivative for a variable right $T_{\mathbf C}$
change cancels the stabilizer action on the point
module, exactly its strong equivariance. In detail
one may use étale sections of the smooth group
map, glue by this change on double intersections
and descend the underlying modules by the faithfully
flat equalizer. Differentiation commutes with étale
pullback. This module is the normal extension from
the graph of $jT_{\mathbf C}\mapsto jy$. The flat
factor on the graph is the pullback of the closed
orbit factor by the same group change. This can
be checked on the group product in moving coordinates,
where the graph is a constant point and the normal
basis is that of L5. In particular it is the flat
factor **before** the normal determinant that pulls
back. Projection on the graph has fibre $N_c^-$,
an affine $s$-space by root coordinates, with
étale product charts. Its polynomial de Rham
cohomology is the constants by contraction with
the Euler field in positive total degree.

Normal extension and this projection compose by
(K32) on each target chart. Hence projecting gives
the closed orbit module shifted by $[s]$ as in
(K60). Computing by the projection on the product
instead, before the shift $[2s]$, gives (K59).
Indeed along $Y_L$ the point has no higher
cohomology by its normal filtration. The remaining
terms on the affine $D_0$ are the equivariant
functions with those values and the exterior form
indices of Z2. Differentiating in the moving
variables above gives the coefficient action
and the left invariant form differential gives
the bracket term of (K59). By L3 the closed
orbit has only sections at the indicated regular
point. Thus the unique cohomology is in degree
$s$, precisely the closed orbit sections, with
the original compact group and the central
split character. The sections are simple by
H4 on this closed orbit. At strict imaginary
dominance the lowest connected compact type of
Z4 has multiplicity space $F_q-2\rho_c$ on the
highest line. Its stabilizer modulo the connected
compact group is represented by $T$ since the
shifted weight plus $2\rho_c$ is regular in $I$.
The space is irreducible for this stabilizer
with the connected action included, by irreducibility
of $\Gamma_q|_T$. Translates in other components
are distinct on the connected group. This gives
the same lowest full compact convention.

Finally take a regular $q$ with strictly dominant
real part, possible by adding a sufficiently large
multiple of $2\rho$. In Z5 use $\operatorname{Re}\xi q$
in the real root coordinates, leaving the central
directions out. All imaginary pairings are real.
Every crossed letter in that argument has pairing
$b$ outside the positive integers. The comparison
in Z6 holds on each vector of the new highest
space $\sigma-\beta|_T$ for a crossed letter
$\beta$. The raising coefficient $i(b-i)$ is
scalar on this whole space. The identity on it
intertwines $T$, and the connected unipotents
are handled by exponentiation. The partial
stabilizer calculation uses only F4 and the
fixed root spaces in the rank-one quotient.
The open partial orbit in Z7 has stabilizer
$J_L$ by F1 and the split grading element, with
all components. Conjugation acts by inner
automorphisms on the complex Lie algebra in §4.
The normalizing character there is trivial on
the full compact Levi, and the compact-finite
induction uses algebraic matrix coefficients by
F1. Substitution of the closed orbit calculation
therefore proves (K61) with this new Levi pair.
This is exactly the pair standard with the
submodule convention of (4.4). Its simple
submodule is that of H4 by exact localization.
One regular evaluation determines both families
by C-4.1. At all other regular dominant points
of (3.3) the same marked construction works
using the fixed strict real direction of Z5,
since the excluded values of $b$ are still
positive integers.

## H6. A wall as a projective line

Take a singular simple root $a$ of $P$, put
$\beta=-a$ simple in $R$ and use the corresponding
abstract reflection $s$. In this section $q$ is
regular dominant and
$$
         h=-\langle\xi q,\beta^\vee\rangle \in\mathbf Z_{>0},
         \quad \tau=1-h,\quad
         \langle\omega,\beta^\vee\rangle=1
$$
with $\omega$ the fundamental weight in $R$.
Denote the projection forgetting the simple
letter by $\pi:Y\to Y_\beta$. Its fibres are
projective lines by the root group charts of
F2 and the two-cell decomposition of the rank-one
quotient.

Here and below for a **temporary** fundamental
line one can lift $J$ along a central isogeny.
For completeness, for each fundamental module
of the derived algebra take the pairs of an
inner automorphism and a determinant-one matrix
implementing it in that module. Take the fibre
product over the inner group. This is a closed
algebraic group by the intertwining equations.
The kernel consists of finite scalar groups by
simplicity. The identity component maps onto the
inner group since the differential is onto by
the given traceless Lie actions. It is a finite
cover. Indeed the implementing matrices in
each projective group are obtained regularly
by solving the linear intertwining equations of
constant nullity one. Normalize one nonzero
entry locally and adjoin the roots needed to set
the determinants to one. The fundamental modules
exist by the dominant string construction of
Z4 applied to the derived roots. The highest
lines are Borel lines of the required weights.
Pull this cover back along $J$ and use the **full**
preimage. Its kernel acts by a specified scalar
on each line. In particular changing the twist
by a line and back recovers the original action.
Strong equivariant modules with trivial extra
kernel descend by the same finite local products.

Let $M$ be an object at the regular twist (H5)
and put
$$
       M^0=M\otimes\mathcal B_{-\tau\omega},\qquad
       U M=(\pi^*\pi_+M^0)\otimes\mathcal B_{\tau\omega}.
                                                               \tag{H6}
$$
Here $\pi_+$ is the relative de Rham image shifted
by $[1]$ and $\pi^*$ the ordinary unshifted
pullback on left modules. The twist of $M^0$
vanishes on the fibre coroot, so H5 applies.
These operations have bounded coherent cohomology
by the induced resolution of [F1](../klv/image.md)
on base charts and the product expression for
pullback. They retain strong equivariance by
(K50). The central kernel acts trivially after
the last twist. Consequently all classes after
that twist can be read in the regular pair block.

Under identification by this regular evaluation,
$$
                      s-1=[U].                                  \tag{H7}
$$
Indeed it suffices to test the ordinary basis in
H4. The line in the return twist has degree $h-1$,
with no higher images. The Borel weights of its
fibre sections on the projective line are
$\tau\omega+i\beta$, $0\le i<h$, by the binary
forms calculation. By projection and (K50) the
Euler class of $UM$ is obtained by tensoring the
two relative terms $M^0,\Omega^1_\pi\otimes M^0$
in degrees $-1,0$ with the pullback of that bundle
of sections. This works on all charts and for
the diagonal pair action by H5. The cotangent
has weight $\beta$. Filtering by the Borel lines
in the two terms leaves just the twists $h\beta$
and zero with signs $+,-$, respectively. These
give evaluation at the reflected $q$ and at $q$
by H4, since $h\beta$ belongs to the root lattice.
This proves (H7) without a topological comparison.

The negative eigenspace is the coordinate span
of the simples whose normalization $M^0$ is
pulled back. Here are the details. Pullback from
the partial flag is exact and fully faithful
with image closed under subobjects and quotients.
Over a product with an affine fibre chart a
subobject of the pullback is determined by its
constants. Differentiate a polynomial vector to
extract its top coefficient and descend by
subtraction. The constants are intrinsic as
horizontal sections and agree on the overlapping
charts, by connectedness of the line and the
Leibniz rule. The same argument on morphisms
and equivariance proves the assertions. Any
partial object occurring in (H6) has finite
length since its faithful exact pullback followed
by the return twist does, by L4 and finite length
of the regular pairs. The kernel action is the
prescribed one on all factors. Hence the image
of $s-1$ is contained in the indicated span.
Conversely a pullback gives twice its negative
under $U$ by the de Rham cohomology of the line.
For instance its two standard affine charts give
constants in degree zero and the class $dz/z$
on their intersection in total degree two, with
no other classes. Projective transformations act
trivially on both, the latter by invariance of
the trace residue, or by contraction for the
connected group. The shift contributes the
minus signs. Since $\operatorname{im}(s-1)$
is the negative eigenspace, the assertion follows.

## H7. Deciding descent on the leading orbit

Let $S$ be the partial orbit and work over it first.
The projective image of the partial stabilizer is
computed by projecting $\mathfrak k$ in the
parabolic on its rank-one quotient. The fixed
letters are the compact imaginary letters and
the diagonals for pairs present together, as in
[R3](../klv/frames.md). The torus contributes
the restriction of the simple root to the compact
Cartan. The full group normalizes its connected
image. Consequently the four possibilities at
the chosen flag are as follows.

* For a compact imaginary letter the image is
  transitive on the line. For a noncompact
  imaginary letter the image of the identity
  component is diagonal and the chosen flag an
  endpoint. A disconnected group can join the
  two endpoints but they still have dimension zero.
* For a complex letter the image of the identity
  component is a Borel. The flag is its fixed
  point when $\theta a$ is positive in $P$,
  since then both $\beta,\theta\beta$ occur in
  the parabolic. Otherwise the opposite letter
  contributes with its mate and the flag belongs
  to the affine orbit. In both cases the full
  group preserves the unique fixed point.
* For a real letter the fixed line in the
  rank-one algebra is the rotation direction
  of W2. Its two eigendirections are the fixed
  points, and our real flag is in the complementary
  punctured line.

A simple normalized module descends exactly when
its fibre orbit is dense in the projective line
and the normalized flat system there extends as
a constant system along the line. To see necessity
restrict a simple pullback over its leading partial
orbit. For sufficiency it is enough to have the
extension equivariantly from the partial orbit.
Take its simple extension on the base by the
ordinary push and socle proof of H3–H4. On a
partial flag the same F2 charts use opposite
radical coordinates outside the Levi, by normality
of that radical and projection from full charts.
Only the bound (H4) and absence of subobjects
on the boundary are needed here. Neither uses
affineness of the partial orbit inclusion. The
leading partial object is simple since a proper
subobject pulls back to one on the dense fibre
orbit. Pullback to $Y$ is simple by H6 and
agrees on the leading orbit, so uniqueness of
simple extension gives the claim. These comparisons
use the **flat** type in (H5). For a dense fibre
orbit the normal space is pulled back from the
base. The determinant in (18) is therefore exactly
the one already used for that base.

Here is the equivariant extension test in detail.
On the partial stabilizer Lie algebra the required
flat differential is the scalar of the Levi center,
zero on the derived algebra and radical. The
normalized scalar on the flag stabilizer is its
restriction, by (H6) and (18). For the affine
orbit any point is reached uniquely by the
translations, which lift in the partial stabilizer
by the exponential of the fixed sum of the two
root letters. The other letter is in the radical,
so the sum is nilpotent. At a full projective
orbit use the connected compact-root group with
its two root unipotents. In both cases extend
the type by trivial transport along these groups.
For precision, in the complex case use the kernel
of the projective action and the lifted translations.
The stabilizer of the original flag and this
translation group generate the partial stabilizer
by transitivity. A conjugate of a translation by
the flag stabilizer is another translation modulo
the connected kernel with zero central differential
on the discrepancy. Indeed both lifts have the
same rank-one projection after scaling the
parameter and lie in the product of the rank-one
group and parabolic radical. Their discrepancy
lies in the radical, and the intersection of that
radical with the stabilizer is connected unipotent
by exponential coordinates. It acts trivially.
This proves the multiplication rule. In the compact
imaginary case the rank-one group is normalized
by the flag stabilizer modulo the same radical
by Levi projection. Its intersection with that
stabilizer is its connected Borel, which acts
trivially at zero coroot twist. These constructions
are algebraic, using the translation coordinate
or the two line charts with root group sections.
The same proof gives the extension at the fixed
point in the complex case since the two stabilizers
there coincide.

In the real case the lifted rotation torus is
transitive on the punctured line. The full partial
stabilizer is generated by it and the real flag
stabilizer. Modulo the connected unipotent kernel,
the latter acts on rotations through $T$ by the
sign $a(t)$ of W2. Their intersection in the
lifted group is generated by the lifted $r_a$,
since exactly the multiples of $\pi$ stabilize the
line. The normalized type therefore extends with
trivial rotation action precisely when it is
trivial on this intersection. The product formula
just given proves sufficiency, with algebraicity
by taking local roots of the coordinate on the
punctured line. Necessity follows from zero
differential on the connected rotation torus.
This argument includes the kernel of the temporary
fundamental cover.

Evaluate the normalized type on this generator.
Equation (H5) at $q$ differs from its value at
$\nu$ by $(-1)^h$, and the normalization line
contributes $(-1)^{h-1}$ by the rank-one strings.
At $\nu$ the value equals $\sigma_P(r_a)$ since
imaginary roots are orthogonal to $a$, $p(-P)=-p(P)$
and integral root characters take signs there.
The normalized value is thus $-\sigma_P(r_a)$.
Since $a$ is simple both in $P$ and in $D^+$, one
has $e_P(a)=0$. This proves that the real descent
test is precisely parity. An eigenspace for $1$
in the normalized test is either zero or the
entire space, as in H2.

Together H6 and this test give the complete list
of $s B_\gamma=-B_\gamma$ at these simple walls.
It consists of compact imaginary roots, complex
roots with $\theta a$ negative in $P$, and real
parity roots.

## H8. Standards on singular galleries

Keep the physical $\lambda$ and $F=\Gamma_\nu$
fixed. Two markings at $\nu$ differing by a
singular simple complex reflection give **equal**
ordinary standard values at $\nu$. To prove this
take the member at the point of the complex line
as the first marking, and use the same abstract
$q$ on both. Moving from it to the affine member
changes the physical increment $\xi(q-\nu)$ by
$h\beta$. The flat term $p(-P)$ loses $\beta|_T$.
Imaginary signs stay fixed. In (H6) the new
fundamental weight is $s_\beta\omega$, so the
normalizing character changes by $-(h-1)\beta$.
Thus the two normalized flat labels agree on the
common Cartan and are matched by H7. The
differentials on the partial Levi center are
also equal.

At normalized twist write $I_l^0,I_u^0$ for
the ordinary extensions at the point and on
the affine line. On the bundle over $S$ the
pullback of the common partial object has
class $[I_u^0]-[I_l^0]$ using the corresponding
fibre objects. Indeed on the line the quotient
of functions with arbitrary poles at the point
by regular functions is the point module. In a
coordinate $z$ there its generator $z^{-1}$
is killed by $z$, transforms by the normal
determinant and generates all negative powers by
differentiation. The identification is intrinsic
on the kernel and extends uniquely, hence holds
with the stabilizer action. Moreover the partial
object equals the de Rham push of the point object,
with no shift left over, by composition for the
section. Apply normal extension and derived open
push from $S$. These calculations still hold by
(K32), since ordinary pullback along the smooth
projection commutes with the open push by flat
chart base change and with normal extension by
the normal basis. The full orbit pushes have no
higher cohomology by H3. The partial push is also
bounded coherent, being the projective push of
$I_l^0$. We have proved
$$
             [\pi^*\pi_+ I_l^0]=[I_u^0]-[I_l^0].
$$
Return the twist and use (H7). It says $sI_l=I_u$
on families, so their evaluations agree at $\nu$.

At a singular simple compact imaginary letter
the normalized ordinary extension itself is pulled
back by H7, since the entire fibre lies in the
orbit. Ordinary open push commutes with pullback
by the same equalizer. Hence $s I_\gamma=-I_\gamma$
and $I_\gamma(\nu)=0$. At a singular simple real
letter without parity one has $s I_\gamma=I_\gamma$.
Indeed on the punctured line the normalized system
is obtained by a power map of the rotation torus
and the representation of its finite kernel. Its
de Rham cohomology vanishes, since the cover has
only the trivial deck type on cohomology. In
Laurent monomials the differential is multiplication
by the exponent in the basis $dz/z$, so only
exponent zero survives. There is no trivial type
by H7. Compose pushes as above and apply (H7).

We also need the comparison of the **two markings**
across that real letter. Put $m=\exp(\pi k/2)$
in the notation of W2, so $m^2=r_a$. It
represents the reflection, preserves the imaginary
positives pointwise and fixes $\lambda$. It fixes
the isomorphism class of $F$. In fact $p(P)$ is
preserved, since the simple real reversal does
not change the summands of $p$ and $\theta$
commutes with the reflection. On
$\sigma=\sigma_P$ write $A=\sigma(r_a)$. The
operator $1+A$ is invertible by failure of parity.
It intertwines $\sigma(t)$ with
$\sigma(mtm^{-1})$. For $a(t)=1$ this is
commutation. For $a(t)=-1$ the conjugate is
$r_a t$ and $A\sigma(t)A=\sigma(t)$, giving the
claim by expansion. Remove $p(P)$ and use the
fixed split differential to obtain the assertion
for $F$. This shows even conjugacy of the two
marked labels at this step. All extensions to
the coset are forced by the increments (4.2).

## H9. From the simple test to all roots

Suppose first that $\nu$ is ordered. The physical
weight has the same property in $P$. In real
root coordinates represent its order by
$v=\operatorname{Re}\lambda+\epsilon\operatorname{Im}\lambda$
for sufficiently small positive $\epsilon$.
Finitely many pairings suffice. Its zero roots
are precisely the singular roots $\Phi_0$, and
their positive system is generated by the simple
roots of $P$ that vanish there. Indeed a positive
root is a nonnegative simple combination, so a
zero pairing requires every term singular.
These simple roots are also simple in the
integral system. Every positive singular root
is integral. Hence C-4.7 tests survival precisely
by absence of the negative eigenvalue of H7 on
these walls.

Take a surviving label. For every simple singular
nonreal root its $\theta$-image is positive by
H7. In fact every positive singular nonreal
root has positive image. Its expansion includes
a nonreal simple root, and the sum of the
images of the nonreal terms has some positive
coordinate outside the span of the singular real
simples. Otherwise each such positive image
would be in that span, hence its inverse image
there too since $\theta$ negates the span. The
real terms contribute only inside it. Thus
the image has a positive coordinate, proving
the assertion. The same argument shows that
**every singular real root is in the subsystem
generated by the singular real simples**. In
detail it has only such simple terms, so the
ordinary parabolic subsystem test applies.
Reflecting a nonsimple positive member in a
simple member with positive pairing reduces
height and stays in that subsystem. Every
singular real root is therefore conjugate to
one of its simple roots up to sign.

All these simple real reflections are represented
by elements of the compact group preserving the
tuple $(H,I^+,F)$ by H8, since there was no
simple parity root. The parity test is invariant
under their transport by H2. This rules out
parity on **all** singular real roots.

Now keep that tuple fixed and vary the chamber
extending the order of the nonzero pairings.
Any two such chambers extending $I^+$ are joined
by a gallery of singular complex and real steps
only. Perturb $v$ in the two chambers and use
a generic segment keeping the strict signs and
the chosen imaginary inequalities. The physical
weight stays fixed. Each chamber determines a
unique marking over the same abstract $\nu$,
since the changes use reflections fixing the
weight. Each incidence with $F$ extends by
the given increments. H8 proves equality of
the ordinary standard evaluations at every
step, because no singular real parity root
exists.

A singular simple root of $I^+$ can be made
simple in such a chamber. In the singular system
choose a perturbation zero on this one root,
strict on the other simple singular imaginary
roots and off every remaining hyperplane except
its opposite. The strict inequalities are
compatible by linear independence, and a
different hyperplane cannot contain their
relative open set in the chosen wall since the
root system is reduced. Choose the adjacent
side with this imaginary root positive.
Singular imaginary positives are generated by
the singular simples of $I^+$ by the same face
argument. If our chosen root were compact,
the resulting standard would evaluate to zero
by H8. But the original standard has a surviving
simple term with coefficient one and all other
terms have nonnegative coefficients in the
simple classes by H4 and C-4.7. This contradiction
proves the last required condition. The tuple
is final.

## H10. Existence and uniqueness of the surviving lift

Given any final tuple at this infinitesimal
character, choose its physical weight $\lambda$
as in H1. To choose the signs use $v$ of H9
first. Among its zero roots take the sign of
the pairing with $\theta v$ when nonzero. Among
the remaining roots use a generic compact vector
positive on the prescribed singular imaginary
positives, then a generic split vector for the
real roots. These choices exist since the
restrictions of nonreal roots to the compact
space are nonzero and one avoids finitely many
proper hyperplanes in the open imaginary chamber.
Use a positive invariant metric preserved by
$\theta$ for the pairings. Successively small
perturbations realize this lexicographic order
as a chamber $P$. It extends the prescribed
imaginary system by the nonnegative condition.
Every singular positive complex root has positive
$\theta$-image. If the second test decides,
the image is positive by the first. If both
tests vanish, the compact test agrees on the
root and its image.

The unique isomorphism of marked Cartans taking
the abstract chamber to $P$ has $\xi\nu=\lambda$.
Indeed in a Weyl orbit the ordered representative
is unique. First order the real part and then
use its stabilizer generated by the vanishing
simple roots to order the imaginary part. This
also describes the remaining stabilizer by
the same closed-chamber argument. Set
$\Gamma_\nu=F$ and extend by (4.2). Each singular
simple imaginary root of $P$ is simple in its
imaginary subsystem, since any decomposition
in that subsystem would be one in $P$. It is
therefore noncompact. There are no real parity
roots at zero by hypothesis. H7 and C-4.7 prove
survival.

For uniqueness align two lifts of the same
conjugacy class by the stable Cartan comparison
of L1. The tuples and physical weights are then
the same. Their ordinary standard values at
$\nu$ agree by the gallery proof in H9. Write
the two triangular expansions of H4 at a common
regular point and specialize. By
[V5](tensor.md) the surviving simple terms have
distinct values, and every other term vanishes.
Thus if the labels were different, each of
their leading orbits would have to be in the
proper boundary of the other. This is impossible
by strict dimension decrease. This proves the
bijection at ordered parameters, with no
assumption on the number of components of a
Cartan. The same reasoning covers the empty
systems and the point flag.

## H11. Changing the coset and retaining the original label

For general dominant $\nu$ order the real and
imaginary parts as in H10 and break remaining
ties by the original positive system. The resulting
$w$ of H1 exists and is unique by simple transitivity
on chambers. All positive roots integral at $\nu$
go to positive roots. Indeed a nonzero integral
pairing is positive by (3.3), and zero pairings
were preserved by the tie rule. Integrality is
constant on a coset. Thus $q\mapsto wq$ identifies
the regular dominant points in the two cosets.
Precomposition (H2) preserves the tensor equations
since the weight multisets are Weyl invariant.
It is a bijection of simple bases by regular
evaluation and H4, also if $w$ does not stabilize
$\Lambda$. It preserves the value at the specified
point. H9–H10 now prove the corrected rule at
every dominant point. In particular the identity
suffices at every ordered point, also on covers.

We prove the stronger unmodified rule for linear
groups. Each imaginary coroot has integral pairing
with $\lambda$. Indeed the coroot circle in the
compact torus has period dividing $2\pi$ in a
faithful finite-dimensional realization by the
integral strings of the complex triple. Hence
$d\Gamma_\nu$ pairs integrally with it, and so
does $\delta$, by the imaginary root system
and its compact root sum. For a real letter the
rotation has period dividing $2\pi$ for the
same reason. These two period properties are
all that is needed here.

Pass between the two physical chambers
$\xi\Delta^+$ and $\xi w^{-1}\Delta^+$ by a
minimal gallery. Only nonintegral roots are
reversed. No imaginary sign changes. Keep the
physical weight and $\Gamma_\nu$ fixed, so at
the other end the new label is
$$
       (H,\xi w^{-1},\ z\longmapsto\Gamma_{w^{-1}z}).
                                                               \tag{H8}
$$
We show this gives the label in (H2) by comparing
ordinary sections at regular $q,wq$. For a complex
change use Z6 from the point side. Its scalar
$b$ is nonintegral whichever side is the point,
so all coefficients used there are nonzero.
The partial comparison of H5 applies.

For a real change work in the quotient line with
the letters $e,f,h_0,D,X,Y$ of W2 for the old
simple $\beta$ in the **negative** system, and
put $b=\langle\xi q,\beta^\vee\rangle$ using the
fixed physical parameter. On the two real flags
the flat type $\sigma$ is identical by (H5),
since $p$ is unchanged. Use the same old
$h_0=[e,f]$ in both calculations. The ordinary
sections on the open line are algebraic sections
on the rotation torus modulo its stabilizer.
Evaluation at the chosen flag identifies weight
$j$ of $D$ with the $e^{i\pi j}$-space of
$\sigma(r_\beta)$, for $j\in\mathbf Z$. Indeed
evaluation determines a weight section by the
torus action, and the indicated condition is
exactly descent through the stabilizer, including
any shortening of the period. The image of a
section of weight $j$ under $X,Y$ is read at
the next weights $j+2,j-2$ in these same spaces.

At the old flag $h_0$ acts on values by $b+1$
and $e$ by zero. At the opposite flag the
corresponding values are $b-1$ and zero for
$h_0,f$. The relations $h_0=-X-Y$,
$-2ie=D+X-Y$, $2if=D-X+Y$ give the coefficients
$$
 \begin{array}{c|cc}
     &X&Y\\ \hline
 \text{old}&-(b+1+j)/2&-(b+1-j)/2\\
 \text{new}& (1-b+j)/2&(1-b-j)/2 .
 \end{array}
$$
All are nonzero. Map the first model to the
second by the scalars
$$
          u_{j+2}/u_j=(b-1-j)/(b+1+j).
$$
This intertwines both letters by substitution.
Take $u_0=u_1=1$. The ratio at $-1$ is one
and the ratio at $-j-2$ is the reciprocal of
that at $j$, so $u_{-j}=u_j$. Elements of $T$
preserve or reverse $j$ and act by the same
$\sigma$ at the two chosen flags. Thus the
map respects them as well as rotations. The
unipotent kernel and the Levi center act the
same by the calculation over the partial orbit
in Z6. More explicitly, on this line the
parabolic radical lies in every flag radical,
and on the common base normal factor the action
is identical. The partial stabilizer is generated
by rotations and the flag stabilizer by H7.
Consequently the fibre map extends by the
commuting partial derivatives of Z6 to the
ordinary direct images, giving isomorphic
sections.

These comparisons give isomorphic ordinary
standards at the two ends, so their unique simple
submodules agree. Regular evaluation proves (H8)
for (H2), as claimed. Since its imaginary system
and actual $F$ were preserved, the original map
in C-4.3 follows in this range.

## H12. Why the sign qualification matters

For every $n\ge2$ take the genuine metaplectic
group over $\operatorname{Sp}(2n,\mathbf R)$
with the compact Cartan, and the lattice of the
projection to the linear symplectic group. Order
type $C_n$ in the usual decreasing coordinates
with positive long roots $2e_i$. Take
$$
           \nu_i=n-i+\tfrac12\quad(i<n),\qquad
           \nu_n=-\tfrac12 .
$$
Every positive short pairing is a strictly
positive integer since $\nu_{n-1}=3/2$ and the
earlier coordinates are larger. The long pairings
are nonzero half-integers. Thus $\nu$ is regular
dominant for (3.3). All roots are imaginary, the
compact positives are the differences, and
$\delta_i=(n+1-i)-(n+1-2i)=i$. The torus in
the maximal compact is the determinant double
cover. Equivalently one winding in any one
coordinate changes sheet. Hence the genuine
characters have all coordinates half-integral
modulo the integers, by taking the square root
of the determinant times arbitrary integral
characters. Take $\Gamma_\nu$ of differential
$\nu+\delta$ and extend by the lattice. This
is a parameter by (4.2), and H4 gives a nonzero
simple value at this regular dominant point.
But the last positive imaginary long coroot
has pairing $-1/2$. Therefore the printed map
does not even take values in (11.2)(d).

This affects the marking of a surviving family
by a final character. The two bases and their
evaluation at a fixed marking in H4–H5 are
unchanged. In particular C-4.5 uses the flag
coordinates and C-4.7 uses simple or zero
specialization. The two-block comparison C-6.14
identifies the submodule standards at one strict
regular point and extends by unique continuation.
C-6.16 uses the surviving simple basis and the
evaluation projector, as in
[Z8–Z9](../klv/standards.md). The induction
comparisons of §9 use those same families.
None of these steps requires the unmodified
map on a nonintegral imaginary wall.
