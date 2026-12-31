# The real and Cartan coherent spaces

Work with the actual pair classes of [C1–C2](README.md),
[the shifted lattices](../joseph/weights.md) and
[projected tensors T1–T7](../joseph/tests.md). Write $H_0$ for
the integral reflection group, $A$ for a real Cartan subgroup
and $\widetilde W$ for the full coset stabilizer. Let $V$ be
the real coherent space and $E$ the highest weight one.
A basal real family means the lift of a simple class at a regular
dominant point. We first prove that this prescription is independent
of the point. In particular the results apply to every labelling
by simples in (4.4). Constructing standard modules with prescribed
Cartan parameters is a different assertion.

## R1. The regular basis and the matching label

At a regular dominant $\nu$, let $b$ lift a simple pair $X$.
Choose a separated regular dominant output $\eta$ by T4. At the
input the multiplicity column for $L(\nu)$ has just one nonzero
entry, at $M(\nu)$ and equal to one, by the dominant projective
test. Hence $T_1$ in T6, with subscript the identity of $H_0$,
is the identity. Thus $b(\eta)$ is a nonnegative integral
combination of simples. Separation of regular points is reciprocal.
Indeed the orbits of $\nu-g\eta$ are those of the negatives of
$\eta-g^{-1}\nu$ after applying $g^{-1}$ to the first expression.
For two arbitrary regular dominant points choose one output
separated from both. The two evaluation isomorphisms and their
inverses through this point preserve the free positive monoids.
They preserve the indecomposable nonzero elements, exactly the
simple classes. This proves the basis assertion without any
parametrization or finiteness of the set of simple labels.

At one such point D7 gives $k\in H_0$ with
$\operatorname{Ann} b(\nu)=\operatorname{Ann}c_k(\nu)$.
For every $y\in H_0$, T6 implies
$$
             T_y b=0\quad\Longleftrightarrow\quad T_y c_k=0 .
$$
Repeat at another point with $k'$ in place of $k$.
Since each of $T_k,T_{k'}$ detects its own label, each detects
both labels. The transpose calculation T7 gives mutual left
reachability. By the forward order, $c_k$ and $c_{k'}$ have the
same annihilator at every dominant point. Thus the one chosen
$k=k(b)$ works at every **regular** dominant point. The left
cell is unique by the reverse order. Each $T_y$ has a nonnegative
integral matrix on this basis, by T6 at one regular point and
the basis assertion at its separated output.

## R2. Matching at a singular point

Let $\nu$ be dominant. Apply the isolating tensor from a regular
dominant point to $\nu$. By coherence and isolation the projected
class is $b(\nu)$. By the corner calculation it is simple or zero.
If it is zero while $k(b)$ is live, T6 applied to that live column
would give $T_{k(b)}b=0$, contradicting R1 and detection.

If the value is simple, choose a live $y\in H_0$ with the same
annihilator there. Indeed D7 supplies a representative in $H_0$
and the live replacement stays in $H_0$ since $W_\nu\subseteq H_0$.
Then $T_yc_y\ne0$ gives $T_yb\ne0$ by T6 at $\nu$. Applying R1
gives $T_yc_{k(b)}\ne0$. Thus $k(b)$ reaches $y$ on the left.
The forward order forces $k(b)$ live since the unit ideal cannot
be contained in a proper ideal. Now $T_{k(b)}b\ne0$ transfers
back at $\nu$ to $T_{k(b)}c_y\ne0$. Hence $y$ reaches $k(b)$.
The cells coincide, so the annihilators agree also at $\nu$.

With the convention $\operatorname{Ann}0=U$, this proves C-4.6
at every dominant parameter, including the uniqueness already
forced at a regular point. It proves the evaluation rule of C-4.7
for $\tau^+$, the positive-root set in T5.

## R3. Negative eigenspaces without a point on the wall

For $f\in V^*$ put
$$
            \Phi_f(v)=\sum_{g\in H_0} f(gv) M_g\in E .
$$
Here $M_g$ is the Verma family. Reindexing shows
$\Phi_f(hv)=h\Phi_f(v)$ for the right continuation action since
$h M_g=M_{gh^{-1}}$. The coefficient at $M_1$ is $f(v)$, so
these maps jointly separate vectors, by extending a nonzero
vector to a basis. The coefficient at $c_y$ is $f(T_yv)$ for
$y\in H_0$ and zero for other $y$ by linkage. For $v=b$ all these
images lie in the basal left span of $k(b)$, by R1 and T7.
There is a choice of $f$ with nonzero $c_{k(b)}$ coefficient,
since $T_{k(b)}b\ne0$.

Fix an integral simple $s$. In $E$ the $-1$ eigenspace for $s$
is exactly the coordinate span of $c_w$ for which $w\alpha_s>0$.
Use the full weight extension and the single wall constructed in
T5. There the kernel of evaluation is spanned by killed labels
since the live images are distinct simples. This kernel is exactly
the negative eigenspace by averaging and evaluation at the fixed
point. Restrict back to obtain the asserted coordinate description.
The negative eigenspace is stable under the entire left action.
It follows that if $k(b)\alpha_s>0$ then all the $\Phi_f(b)$
are in this eigenspace and $s b=-b$ by joint separation.
Conversely $s b=-b$ forces the $\Phi_f(b)$ there, including one
with nonzero $c_{k(b)}$ coordinate. Thus
$$
             s b=-b\quad\Longleftrightarrow\quad
                   s\in\tau^+(k(b)).
$$
This proves the right-action test after (4.7). No new tensor
or cover for the real group was used. The extension to the full
weight group only concerned the highest weight families.

## R4. Stability of the cutoff and the double cell

Let $S$ be a union of highest weight labels closed under both
basal reachability relations. Take the span of real $b$ with
$k(b)\in S$. Membership is independent of the integral
representative. For such a $b$ every $\Phi_f(b)$ is supported
in $S$ by R3. Hence so is $\Phi_f(T_y b)=T_y\Phi_f(b)$.
If $b'$ with $z=k(b')\notin S$ occurs in $T_y b$, the zero
$c_z$ coefficient for every $f$ implies $T_z T_y b=0$. But
$T_y$ and $T_z$ have nonnegative integral matrices by R1.
This would force $T_z b'=0$, contrary to detection. Thus every
$T_y$ preserves the indicated real span. The $T_y$ for $y\in H_0$
span the group algebra, since $d(g,y)$ on the integral block
is unitriangular. This proves stability under $H_0$, in particular
C-4.8 for the two-sided span of any double cell.

A Harish-Chandra cell uses the right action of $H_0$. Apply this
stability with $S$ the two-sided span generated by one matched
label. Every reachable real basis vector has its matched label
in $S$. Mutual reachability gives both inclusions of the two-sided
spans and hence the same double cell. Each associated left cell
is contained in that double cell by the path description. Real
cells are nonempty and the double cells partition the basis, which
proves uniqueness in C-4.12.

## R5. The Cartan basis and the corrected shift

Fix $A,\mathfrak b'$ and use $\xi=\xi_{\mathfrak b'}$.
Every element of $A$ maps into the Cartan of the auxiliary
connected group, since it fixes the Cartan algebra pointwise
and the torus preimage in T1 is connected. The character on a
root line is the actual pullback of the corresponding root,
by differentiating conjugation. The same description holds for
each weight in a finite simple tensor. For an irreducible $A$-type
$\sigma$ with differential $\xi(w\nu-\rho)$, use the shift
$$
    \Gamma_{\nu+\beta}=\sigma\otimes\xi(w\beta),\qquad\beta\in Q .
$$
Here $\xi(w\beta)$ denotes the pulled-back **character**. It exists
because $Q$ is Weyl stable. Its differential is precisely the
difference of the required two differentials. This verifies C03
before (4.13), including all components.

There are only finitely many simple Cartan types of any fixed
differential. After real conjugation write $A=T\exp\mathfrak a_0$
as in the polar decomposition of the flag proof. The split
factor is central in $A$ and acts by a scalar character fixed by
the differential. The restriction to $T^0$ is also fixed and
scalar, since the identity component is central. The induction
of this character from $T^0$ to $T$ is finite dimensional by
finite index. Every eligible type embeds by the formula
$v\mapsto(t\mapsto\ell(t v))$ for a nonzero functional $\ell$,
using right translation on functions. The kernel is a proper
subrepresentation and therefore zero. This proves finiteness
even for nonabelian component groups.

Split classes by $Q$-orbits $\Omega$ of such types under character
twists. More explicitly take the compact isotypic decomposition
and the simultaneous generalized split weight spaces. On each
compact isotype the split operators commute with the compact
action. The generalized decomposition can be taken on the finite
Cartan span of each vector and is independent of that span by
primary decomposition. Combining terms in the same $\Omega$
gives functorial exact projections. Root operators shift them
inside the same orbit by the character calculation above, and
all allowed tensors preserve the decomposition. Distinct twists
in one orbit have distinct differentials by injectivity of $\xi$
on $Q$. In particular the type at a prescribed differential in
one orbit is unique if present.

For a type $\sigma$ induce the Verma with $\mathfrak n'$ acting
by zero at the top and $A$ acting by its adjoint action on negative
words and by $\sigma$ at the top. The simple head is the sum of
$\dim\sigma$ copies of the ordinary head as a Lie module.
Indeed use the canonical quotient by the sum of all Lie submodules
missing the entire top space, which is $A$-stable. Its kernel is
the ordinary Verma radical tensored with the top space, as one
sees by projecting onto each ordinary factor using a basis of
$\sigma$. A nonzero Lie submodule in the quotient is a sum of
copies of that simple, so has a nonzero highest subspace. For a
subpair that subspace is stable under $A$ and thus all of
$\sigma$. Conversely the highest weight argument in W3 gives
a simple $A$-subspace of highest vectors in any nonzero simple
of the Cartan category. Take a maximal weight and joint eigenvectors
there. These are stable under $A$, since its adjoint action
fixes the Cartan and preserves the root spaces. Its induced
module surjects. The generated top cannot be lost, proving that
the simple is the stated head. The underlying finite Lie length
bounds the length in the Cartan category. It follows that in
each $\Omega$ forgetting is injective on classes and preserves
the annihilator of each simple. Distinct labels inside $\Omega$
go to nonzero multiples of distinct ordinary simples.

## R6. Coherence and the Cartan embedding

In a given $\Omega$ the Verma classes attached to the corrected
shifts at R5 give coherent families as in (4.13). After forgetting
they give $\dim\sigma$ times the corresponding ordinary Verma
family. This factor is constant under twisting. Forgetting commutes
with tensor and projection, and is injective on that orbit, so
the ordinary equations lift. At a regular dominant point these
families are a basis in the block. There is one for every possible
simple head, and their matrix is unitriangular by the ordinary
character computation since the top dimensions are constant on
$\Omega$. For singular evaluation the same construction starts at
that point with any eligible top and a label $w$ for its parameter,
so gives surjectivity there as well. Regular injectivity follows
from the projection argument of W4, using T1 and the Cartan
block decomposition. Across all $\Omega$ only finitely many
orbits can contribute. Indeed at one regular point there are
finitely many highest differentials and finitely many types at
each by R5. A projected family with zero value there is zero
everywhere. This also proves finite dimensionality.

Invert the Verma matrix in each orbit at the regular dominant
point. After forgetting, the resulting families go to the same
constant positive integer times $c_w$ by regular injectivity.
At every other regular dominant point the values are the simple
heads at the corresponding corrected shifts, since these have
the indicated images under forgetting. This proves (4.14).
At any dominant point the corresponding head exists by twisting,
and T5 gives its class or zero, so annihilator matching is
exactly that of $c_w$. Changing the Borel to the fixed model uses
an inner conjugation taking the Cartan and positive system to
the prescribed ones. The induced map respects shifted parameters,
both actions on the ordinary families and every two-sided ideal,
by the root exponential argument.

Let $S$ be the two-sided span of a double cell. The Cartan cutoff
in each orbit sends its basal elements to positive multiples of
the ordinary basal elements with indices in $S$. Conversely no
other basal element in that orbit can enter the preimage of this
coordinate subspace by independence. Forgetting commutes with
right continuation, so the cutoff is stable, with an equivariant
injection into the ordinary span. Take one copy per occurring
orbit. This proves C-4.9, allowing zero copies for the zero
space.

## R7. Restricting the Casian map

Apply [C-4.11](README.md) at every parameter of a coherent family.
The central power assertion preserves its block, tensor compatibility
preserves every translation equation and precomposition commutes with
the map. It is injective since it is injective on classes at every
point. For a real basis element in the cutoff of a double cell
$D$, evaluate at one regular dominant point. The value is simple
with ideal $I$ matching the chosen left cell by R1. Every Cartan
simple appearing with nonzero net coefficient has annihilator
containing $I$. Indeed in (4.15) the class belongs to the image
of the category killed by $I$, all of whose simple factors are
killed by $I$. Cancellation can only remove coordinates.
By R6 each target coordinate belongs to its own Cartan basal
family at this regular evaluation. Its annihilator is that
of the corresponding ordinary label. The reverse order C-3.19
places that label in the generating left span, hence in the
two-sided span of $D$. Thus the *family* belongs to the sum of
the Cartan cutoffs. Summing the finitely many injections of
C-4.9 over the finitely many Cartans proves C-4.10, with the
required integral Weyl action.

All spaces being embedded are finite dimensional, including
the full real coherent space by the unrestricted Cartan embedding
and R6. In particular the simple basis of a regular block is
finite. The same holds at every singular point by C-4.1.
The proof uses the Casian injection before the restriction to a
cutoff, so there is no dependence of the injection on matching,
finite block cardinality or the desired embedding.
