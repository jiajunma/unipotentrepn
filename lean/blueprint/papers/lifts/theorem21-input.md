# Putting the original action into the packet in Theorem 2.1

[JAMS (2.1), (2.2) and Theorem 2.1](https://doi.org/10.1090/jams/1082) ·
[Original quantifiers](../../../CombUnipotent/Theory/JAMSUnitarity.lean) ·
[Special](../../../CombUnipotent/Theory/JAMSPacket.lean) ·
[#313](https://github.com/jiajunma/unipotentrepn/issues/313) ·
[#707](https://github.com/jiajunma/unipotentrepn/issues/707) ·
[Packet proof U1–4](full.md)

Fix a partition $x$ and **one** given action $X$ satisfying
the membership test for (2.2). Write $F=X.V$. Use $d$ for
the complex dimension of the defining space of the group
acting on $F$, and $d^\vee$ for the defining dimension on
the dual side. In particular neither is defined to be the
rank of a quaternionic space. We make the application of
[chapter 43](../../src/chapters/written_finitepair.tex)
to [U3](full.md) explicit. The use of maximality below is
separate from the deduction of scalar central equations
for the action.

## I21. The two lists in the action tests

Use [the half-neutral strings](../parabolic/trace.md) and
[the root coordinates Z2](../ac/trace.md). In the order of
the diagonal in [Family.weight](../../../CombUnipotent/Theory/JAMSCharacter.lean)
the list in the witness for the original action, divided
by two, represents the parameter of (2.1) up to the Weyl
action and the full orthogonal symmetry. More explicitly
the three sizes are as follows, with $r$ the length of
that stored list.

| Row | $d$ | $d^\vee$ | $r$ |
|---|---:|---:|---:|
| $A_{\mathbf R}$ | $n$ | $n$ | $n$ |
| $A_{\mathbf H}$ | $2n$ | $2n$ | $2n$ |
| $A,\widetilde A$ | $p+q$ | $p+q$ | $p+q$ |
| $B$ | $2n+1$ | $2n$ | $n$ |
| $D,D^*$ | $2n$ | $2n$ | $n$ |
| $C,C^*$ | $2n$ | $2n+1$ | $n$ |
| $M$ | $2n$ | $2n$ | $n$ |

The size and partition conditions in the constructors
are imposed on the indicated dual spaces. For a row of
length $s$ write $a_j=s-1-2j$ for $0\le j<s$. These
are the eigenvalues of the neutral letter itself on the
string. In type A the summand of
[parameter](../../../CombUnipotent/Unitary/Infinitesimal.lean)
uses [twice](../../../CombUnipotent/Orbit/Neutral.lean)
on exactly those indices. Multiset addition retains
all repetitions and sorting changes only the order.
It follows that linearValues is the whole list, with
no extra sign reversal of just one block.

On the six other rows the positive terms of this string
have exactly the indices $0\le j<\lfloor s/2\rfloor$.
Thus there is no truncated subtraction in
[rowWeights](../../../CombUnipotent/Analysis/IntegralTenNeutral.lean).
The opposite indices $s-1-j$ give the negatives, and the
remaining index exists exactly for odd $s$ and has value
zero. With $o$ the number of odd rows, the total number
$u$ of positive entries satisfies $2u+o=d^\vee$.
The number of appended zeros is
$\lfloor d^\vee/2\rfloor-u=\lfloor o/2\rfloor$.
Consequently [values](../../../CombUnipotent/Analysis/IntegralTenHarishChandra.lean)
has length $\lfloor d^\vee/2\rfloor=\lfloor d/2\rfloor$.
It records one entry per opposite pair, omitting just
the unpaired middle zero when $d^\vee$ is odd. For $M$
use the half trace on the paired diagonal, where each
pair contributes its coordinate once. This gives the
same coordinate rule. If a skew list is unsorted, a
permutation of the pairs suffices. In even orthogonal
type a sign change on one nonzero entry can be offset
on a zero when one exists. Without a zero, the two
sign classes have the same value on the **full fixed**
centre. Conjugation by the other component interchanges
them. We use this last equality only for that centre.

For $0\le i<r$ the stored twiceRho is $d-1-2i$ in
type A, $d-2-2i$ on the orthogonal side and $d-2i$
on the symplectic side. These are exactly twice the
coordinates of Z2 after changing its indices to start
at zero. Hence on upper triangular letters Family.weight
is the functional $\lambda-\rho$ for the stated choice
of $\lambda$, vanishing on the strictly upper letters.
The other diagonal entries of a skew matrix are already
forced and are not counted a second time. This includes
the one-dimensional Cartan of the orthogonal plane,
where $\rho=0$, and an empty list. In particular the
rank-zero dual odd orthogonal space contributes no
stored coordinate.

## I22. From a maximal witness to the stable greatest ideal

For any of the witnesses in I21 the ideal in
[Family.Killed](../../../CombUnipotent/Theory/JAMSCharacter.lean)
is the stable greatest ideal $I_\lambda^{\rm st}$
of [Z1](../ac/trace.md), transported to the chosen
coordinates. This identifies *every* maximal witness.

Indeed every matrix in the full complex matrix group
acts on the prescribed Lie algebra by conjugation.
The inverse matrix induces the inverse enveloping
map. Conversely the equation $yg=gx$ in Family.Adjoint
forces that conjugation on each generator. Since the
generators and the scalars generate the entire algebra,
this is exactly the list of automorphisms used by Z1.
In the linear case the Gram condition is empty because
the Gram matrix is zero. In the other cases it includes
all isometries of the antidiagonal form. Invariance by
inclusion for every such automorphism is equality, by
also using its inverse.

Let $J$ be the Verma left ideal in the test and $v=1+J$.
By I21 and the ordered negative root basis, $v$ is
nonzero, spans the highest line and generates $U/J$.
A central element $z$ acts there by its scalar
$\chi_\lambda(z)$. In particular
$$
 z\in J\quad\Longleftrightarrow\quad zv=0
       \quad\Longleftrightarrow\quad\chi_\lambda(z)=0 .
                                                               \tag{I21}
$$
The group-fixed elements of $U$ are central by
differentiation. Thus the additional central and fixed
tests in Family.kernel select precisely the kernel on
$Z_0=U^{G_{\mathbf C}}$. For completeness, the scalar
on this algebra does not depend on ordering the list.
For a simple reflection and a positive integral value
$m=\lambda(h_\alpha)$ the vector $f_\alpha^m v$ is
nonzero by the ordered basis. It is highest of weight
$s_\alpha\lambda-\rho$ by the rank one commutator
and commutation with the other simple raising letters.
The two central values agree there. Each is polynomial
in $\lambda$ by ordered projection, so equality on all
these parallel hyperplanes implies equality everywhere.
For the remaining orthogonal sign use the antidiagonal
middle interchange preserving the diagonal and positive
root system, with the full fixed test on $z$. In
dimension two it reverses the sole diagonal coordinate
and there are no roots.

It follows that Family.Over is exactly the set of
proper stable ideals containing this invariant kernel.
By Z1 their sum is a proper member containing every
member. Hence a maximal member equals that sum. This
proof does not assume that an arbitrary maximal ideal
over one extension of the character is stable. In
particular when the two Pfaffian values are nonzero we
obtain the intersection of the two exact greatest ideals
by [the stable core calculation](../parabolic/trace.md).
The splitting of a module into its two Pfaffian images
is made in U2 only **after** this identification. Changing
adapted basis conjugates the entire test by one of the
same full isometries, which fixes this ideal even if
it interchanges the images. At zero Lie algebra $U$
is the scalar field, the Verma module is the line and
the stable ideal is zero.

## I23. One packet on the original compact-finite space

Apply [M6–8](trace-finiteness.md) to the given action,
with [V1–2](../ac/passage.md). The actual compact-finite
space $M_F$ is nonzero, simple and admissible. The
following facts check the input of U3 simultaneously.

* In the four type A rows, use the positive compact
  frame of the indicated defining map. In the six other
  rows the compact group and the height come from the
  native frame. The adapted basis only specifies the Lie
  algebra coordinates for the ideal. It need not be
  orthonormal in a positive metric. Equating the compact
  groups by using the same positive-coordinate formula
  in an arbitrary adapted basis would be unjustified.
* In particular the space of the finite-length test is
  $M_F$. Evaluating the given differential at the
  exponential of a real letter, the scalar identity
  for every continuous functional is the derivative
  of this very orbit map. Separation and V2 give the
  same operator on $M_F$. These letters complexify to
  all the required letters, so their products and
  linear combinations give the prescribed enveloping
  action. Thus I22 and the annihilation in the original
  witness apply to this pair. The scalar equations used
  before proving equivalence of the ideals require
  only [M5](trace-finiteness.md).
* On the [unitary cover](../../../CombUnipotent/Theory/TypeAPacketDeck.lean)
  the two elements over the identity have second
  coordinate $1,-1$. The tested character gives those
  respective scalars. Without the cover the kernel is
  trivial. In [the six native rows](../../../CombUnipotent/Analysis/IntegralTenGenuine.lean)
  the only nontrivial requirement is the scalar $-1$
  at the nonidentity element over one in $M$. Each
  element lies in the compact preimage and hence has
  that same action on $M_F$. The real and quaternionic
  linear groups use the ordinary action. At dimension
  zero the compact group is the whole group, possibly
  the two lifts, and the prescribed simple pair is the
  corresponding single line.

It follows that $M_F$ belongs to the packet of U3
on the original full group. In particular the use of
U3 requires no surjectivity of a list of **topological**
actions onto (2.2). Use $M_F$ itself in U3. Its
simplicity already follows from M4.

If using only
[F1](forms.md) instead of simplicity in M8, every simple
pair quotient of $M_F$ still satisfies these tests by
passing the operators to the quotient. That weaker
argument also suffices for the next step.

## I24. The form in the original quantifiers

By I23 take $S=M_F$ and $r=1$ after transporting the
positive form from [U3](full.md) along the pair isomorphism. It
is invariant under the full compact group and every
real letter acts by a skew operator. By [I5](polar.md) the unitary
completion has exactly this compact-finite pair. In
particular the choice of a unit in one compact isotype
in I146 is possible even when the trivial type is absent.

Use [I146–148](one-coordinate.md) with this choice, with the same scalar
equations as in I30–32. Apply [I149–151](one-coordinate.md) on the finite
compact span of each input vector. The exponent and
the constant are independent of this span. Thus I152
gives the desired extension and the form on the
original space, continuous on the product, linear
in the first variable, positive with sign $1$ and
invariant under every group element. This applies
to each of the four constructors of Special and
gives exactly the conclusion in [form_iff](../../../CombUnipotent/Theory/JAMSUnitarity.lean).

### Alternative using compact summation

Use [U3](full.md) on $M_F$, or on a chosen simple
quotient $r:M_F\to S$ as in I23. In the first case
write $S=M_F$ and $r=1$. There is an important
distinction between an invariant form on one of the
constructed models and continuity for the given
topology. Here is the complete transfer at this
application.

Choose a **pair** isomorphism from $S$ to the
representative in the positive construction.
Transport the form by that map. It is positive
definite, skew for every real infinitesimal letter
and invariant for the whole compact group since
the isomorphism respects precisely these actions.
Apply [I0–I5](polar.md), using the [compact completion and word radius](../../src/chapters/written_hilbert.tex),
to this form. It gives an irreducible unitary
completion $U$ on $\mathcal H$ with compact-finite
space $S$, on the specified group with the prescribed
kernel. In particular a type occurring in $S$
has a nonzero compact projection $e$ on $\mathcal H$.
Fix just one such type. This does not assert that
the trivial type occurs.

For each compact type $E$, the map $T_E=r e_E^F$
is continuous on $F$ with finite-dimensional image,
by I23 and M0. Apply [the coefficient identity (UF2) in L5](local-casimir.md)
on $M_F$.
Its hypotheses hold for this $U$ and $r$ because
the real trace Casimir is fixed under the full
adjoint action and hence has the same scalar on
$F$ and on $S$ by (I21). It follows for the one
chosen type, with exponent $a\ge0$ and continuous
seminorm $q$ from (UF1) applied to that $T_E$, that
$$
 p(r v)=\sup_g H(g)^{-a}\|eU(g)r v\|\le q(v)
                              \qquad(v\in M_F).                 \tag{I22}
$$
The compact finite multiplicities, real trace
equations and original frame give exactly the
hypotheses of [(UF3) in S8](one-frequency.md). Use [I30–32](frequency-application.md)
for the smooth domain, trace coefficients and the single real
conjugation in that argument. The calculation
in [L6–L9](compact-sum.md), with the conventions of
[(UF8)–(UF9)](../../src/chapters/written_givenform.tex), yields a
continuous linear extension $J:F\to\mathcal H$ of
$r$ intertwining these actions. In particular the
nonzero projection used in (I22) stays fixed as
the summation type in (UF8) varies. A choice of
moderate growth exponents separately for infinitely
many types would not give this conclusion.

The kernel of $J$ is closed invariant and proper
since the image contains $S$. Thus
[the original simplicity condition](../../../CombUnipotent/Theory/Continuous.lean)
gives $\ker J=0$. Use the inner product linear
in its first variable and set
$$
                         Q(v,w)=(Jv,Jw) .
$$
This is a [Hermitian form](../../../CombUnipotent/Orbit/Hermitian.lean)
with continuous joint evaluation by composition.
On every nonzero $v\in F$ its real diagonal value
is $\|Jv\|^2>0$, giving Definite with sign $1$ on
the whole space. For every $g$, unitarity of $U(g)$
gives equality of the two values of $Q$ in
[form_iff](../../../CombUnipotent/Theory/JAMSUnitarity.lean).
This includes all component and kernel elements.
Since the image contains the dense space $S$, the
completion for $Q$ is the same irreducible unitary
representation. If no such pair exists, I23 excludes
an input $X$ for those data. This proves the
conclusion for each constructor of Special with no
extra model parameter.
