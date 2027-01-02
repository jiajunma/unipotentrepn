# The first deletion of an arbitrary ordinary member

[A-2.1](../THEOREM21.md) · [Records](good-records.md) · [Chapters 33](../../src/chapters/written_goodcount.tex) and [40](../../src/chapters/written_tailtests.tex) · [#457](https://github.com/jiajunma/unipotentrepn/issues/457) · [#458](https://github.com/jiajunma/unipotentrepn/issues/458) · [#461](https://github.com/jiajunma/unipotentrepn/issues/461) · [#497](https://github.com/jiajunma/unipotentrepn/issues/497) · [#498](https://github.com/jiajunma/unipotentrepn/issues/498) · [#707](https://github.com/jiajunma/unipotentrepn/issues/707)

## I93. The base of the ordinary upper bound

Keep the full compact group of each ordinary good
list and count its simple pairs in the specified
stable packet. A nonzero pair in this packet has
a signed top by [I40](packet-growth.md) and
[SR](../ac/single-reduction.md). In the absence
of any signed top the construction of [I87](doubled-pairs.md)
also precludes any record. Suppose the ambient
top is zero. Then the associated graded of the
stable quotient is the scalar algebra. Indeed its
support is the origin and by SR its localization
there is the reduced point. The positive-degree
ideal is a finite module with zero localization
at every maximal ideal, so vanishes. Hence the
filtered quotient itself is one-dimensional.

By [H2](../ac/histories.md) the lists in question
are empty $B,D,M$, a singleton in $B,C$, and
$(x,1)$ in $D$. In fact a nonempty alternating
list has to leave no second column. A strict
positive pair or a positive tie supplies one,
as does a lone positive even row. After the
initial orthogonal column the remaining list
must contribute size zero, leaving precisely the
cases stated. In particular $[1]$ in $C$ is
included. For each signature I88 provides a
record. In $D$ at $(x,1)$ the two tests use
$a=P,b=Q,\beta=0$. The only nontrivial
choices in the zero-orbit cases are the two
orthogonal bits when $P,Q>0$, the final one
on a nonzero axis and none at zero dimension.

Each simple is finite dimensional since the
Lie algebra acts by fixed scalars and the compact
span of any nonzero vector is a subpair. Take
one of the positive constructions. Its class at
the origin, by [the positive cuts](../../src/chapters/written_tailtests.tex),
is a single compact line. Indeed at an orthogonal
step there are only one-chains and both counts
are fixed by the signature. At an alternating
step the same conclusion follows from the empty
input. At the origin the full class is the
compact module by splitting the filtration.
Tensoring any other simple with the inverse
of this line cancels its Lie action and its
covering scalar. It is therefore an irreducible
representation of the components of the compact
matrix group. There is one independent sign
per nonzero orthogonal block and none for a
unitary block, by rotations and diagonalization.
The specified genuine line at empty $M$ has
already been divided out. The upper bound thus
equals the number of complete records. The
injection (PT5) proves exhaustion here.

## I94. The algebra of a single deletion

Consider a positive first row in ordinary good
type $B,C,D,M$. Write $W$ for the target matrix
space and $V$ for its successor in [H2](../ac/histories.md),
with their opposite form types. Use $G,G'$
for their full complex isometry groups and
$K$ for the compact complexification at the
given target, retaining its specified cover.
Write $B,B'$ for the respective stable greatest
quotients of the enveloping algebras, and put
$$
 E=\operatorname{Hom}(W,V),\qquad
 \mathcal A=\mathcal W(E)\otimes B',\qquad
 x=f^*f,\quad y=ff^*,\quad f\in E.
$$
Use the trace form and the [two Weyl maps](../ac/oscillator.md)
$\mu,\mu'$ with leading symbols $x/2,-y/2$.
Give Weyl letters degree one and smaller
enveloping letters degree two. Write $z$ for
the smaller coefficient symbol. Set
$$
 j(Y)=\mu'(Y)\otimes1+1\otimes Y,\quad
 Q=\mathcal A/\mathcal A j(\mathfrak g'),\quad
 D=Q^{G'} .
$$
Here $G'$ acts by the matrix action on $E$
and conjugation on $B'$. For an arbitrary simple
pair $M_0$ at the target, killed by the stated
ideal and genuine where specified, use $M=M_0$
in [OQ2–4](../ac/coupled.md). The same letter
$M$ as a type denotes the metaplectic group.

## I94a. The two proper quotients

The invariants $D$ of the left quotient act
on $Q$ on the right. Every invariant class has
an invariant representative by exact averaging
in its finite orbit span. The representative
commutes with $j$, hence normalizes the left
ideal for right multiplication. A different
lift changes the product by an element of that
left ideal. The same argument defines the
multiplication on $D$.

[SR1–5](../ac/single-reduction.md) apply to the
smaller stable quotient itself. They give the
strict surjections
$$
         U(\mathfrak g)\ \longrightarrow\ D\
                            \longrightarrow\ B
$$
in degrees $i,2i,i$. Indeed the first map is
induced by $\mu$. The moment equations eliminate
$z$ and all invariant symbol generators lift by
quadratic pairings. The unit survives by the
first symbol relation calculation at a joint top.
The kernel is proper and stable over the outside
invariant character by transfer from $B'$, so
is contained in the greatest stable ideal.
This proves the indicated direction of the
second arrow. Thus $M_0$ has a $D$-action with
its original enveloping operators.

## I95. Passage to the coupled simple

Use I94a and take the quotient $N$ of $Q\otimes_D M_0$ in
OQ2. Its equivariant isomorphism class determines
$M_0$. By I93 and OQ3, on **every** contributing
signed orbit and at every joint point above it
the symbol fibre of $N$ has a nonzero invariant
under the complementary isometry group. In
particular this works at excess one before we
know whether the smaller pair is a construction.
OQ3 uses $x/2=e,z=y/2$. For the reducedness
argument, conjugate the odd $x$ by the graded
chain calculation on $W$, with the identity
when $x$ is fixed. Extend the isometry on
$\operatorname{im} f$ on $V$ with no grading
condition there. Thus the [joint equations](../ac/regular.md)
use precisely $K\times G'$ here. A lift through
a compact cover changes no equation. A deck
element still acts on the resulting fibre.

## I96. The two actual maxima

Use I95 with an alternating target of type
$C,M$. Let $W=W_+\oplus W_-$ be its dual
isotropic spaces, each of dimension $r$, and
put $n=\dim V$. On the joint space write
$X_\pm=f|_{W_\pm}$. These are opposite
positions. Their trace pairing identifies
the derivative variables of one with the
other up to a fixed scalar and transpose.
Write $K_\pm$ for the maximum of the rank
on the corresponding coordinate support of
$N$. At a joint point over a contributing
signed top let $a_\pm$ be the actual ranks.

The compact equation $x\in\mathfrak p_W$
means the images are orthogonal. Their sum
is nondegenerate of codimension $d$ by OQ3.
Any vector in their intersection or in either
radical is then zero. We have
$$
 a_++a_-=n-d,\qquad a_\pm\le K_\pm,\qquad
                       K_++K_-\le n.
$$
For the middle assertion use the dilation of
the column group in each polarization and the
[first part of DL5](../ac/differential.md).
The position degree is zero in the order
filtration. Projection onto positions detects
the actual support by the first nonzero
localized order level. The coefficient algebra
$B'$ has finite PBW levels and is fixed by
this dilation. A common offset of the generator
weights in the genuine sector is harmless,
since the weight comparison uses only the
shifts by the operators. The presence of the
joint point in I95 thus gives both inequalities.

For the last assertion take an ordinary simple
summand as in OQ2. All summands have the same
two maxima. Indeed, isomorphic summands have
the same coordinate supports, and translates
by $K\times G'$ preserve both ranks. Let $R$
be the column space selected as position.
The action on positions is $X\mapsto hXg^{-1}$
with $g$ on $R$, $h$ on $V$. Symmetrizing
the pullback field of $g$ adds
$(n/2)\operatorname{tr}$ by commuting each
of its $n$ rows once. Remove this term by
$\det_R^{-n/2}$. In $C$ the size $n$ is even.
In $M$ it is odd and the column determinant
root on $W_-$ is the inverse of that on $W_+$.
The original deck scalar in $N$ is the one on
$M_0$, since the other factors are matrix actions.
It cancels the scalar on this character. The
ordinary summand is stable under the connected
column group by the Lie condition, and under
the deck scalar. Thus after the correction
it carries the strong matrix action required
in [I69](arrow-rank.md). That result gives
the last inequality with coefficient algebra
$B'$. At $r=0$ the ranks are zero directly.

## I96a. A smaller pair at an attained maximum

By I96 one of $a_\pm$ must equal its maximum
since $d\le1$. Choose such a sign $\sigma$.
The nondegenerate position orbit in that
polarization meets the support at its largest
rank. Apply [SC2–3](../ac/symplectic-source.md)
there with the normal trace of I60. We obtain
a smaller simple $T$ on the **ordered** orthogonal
group and a contributing signed top for it.
Here we use only the existence of a dense
position orbit in the chosen polarization.
The other polarization may attain its maximum
elsewhere.

## I97. The residual reflection with its actual sign

Suppose $d=1$ and the smaller $T$ of I96a is an
I87 construction. This assumption will be used
only after proving coverage on all shorter lists.
The defining space for $T$ has the image of
$X_\sigma$ of sign $-\sigma$ and its perpendicular
of sign $\sigma$. The unused line has sign
$\sigma$ and contributes in length one by SC3.
Its reflection acts trivially on the corresponding
line at the shortened signed diagram of $T$.
Here is the equivariant comparison, following
[GD3](../ac/uniform.md) with the shorter
construction in place of an assertion about
all multiplicities.

On the maximal position chart take the normal
kernel $J$ of I59. Filter it by transporting
a good stabilizer-invariant filtration on the
fibre before the column twist of (SC2). Write
$J_j$ for these levels. The filtration in DL4
with normal derivative monomials has the
intrinsic expression
$$
                \sum_{i+j\le h}\mathcal A_i^{\rm ord}J_j
$$
in order $h$. Indeed the normal monomials are
allowed operators, and the converse is the
tangent and normal order calculation of DL4.
Thus the levels are equivariant and glue.
The shifted Bernstein levels of DL5 are
equivariant too, by centrality of the column
dilation. On the position open the order
lattices are bounded by shifts of each other.
One obtains common shifts on a finite cover
by taking the largest bounds on local generators.
By OQ4 their ungraded equivariant classes on
the joint top agree. More explicitly take the
quotient lattice killed by a power of the
parameter. The kernel and cokernel for that
parameter have equal classes by intersection
refinement. Restrict to the joint orbit and
use the orbit ideal filtration of B4 on each
term. This retains the whole stabilizer
representation class even for nonreduced
intermediate modules. Reindexing the weights
in DL5 preserves the actions.

In the DL4 calculation, normal degree zero
gives the natural map from the symbol of $J$
to the symbol of $N$. After evaluation at the
joint point this map identifies the smaller
symbol fibre with the joint fibre. Indeed the
normal derivative symbols are freely adjoined
and the tangential symbols are determined by
(DL6), so evaluation leaves just the coefficient
fibre. This is equivariant by inclusion of the
intrinsic kernel. For the reflection under
consideration the column element is the
identity. The determinant correction in (SC2)
is therefore one. By (PT3)–(PT4) and I87
the smaller coefficient at this orbit is a
single line. Its fibre computes that coefficient
by [I42](open-fibre.md) and SR. Since I95 gives
a nonzero invariant at this joint point, the
reflection must act by $+1$ on this line.
By the [primitive sign rule](../ac/marks.md)
this is exactly a positive mark in coordinate
$\sigma$, **after** the final determinant of
$T$ if present.

## I98. A strict alternating step

Fix the good list, ordered group and sector at
the target. Suppose the first two rows satisfy
$x>y$ in $C,M$, including a missing second
row. For a simple competitor $M_0$ use I96a
with positive positions. Both ranks at the
chosen point are maximal since $d=0$. The
smaller ordered signature is
$$
               (u,v)=(n-K_+,K_+),\qquad K_-=u .
$$
There is only one possible $M_0$ up to
isomorphism for each isomorphism class of $T$
at its ordered signature. Indeed that signature
fixes the rank and hence the nondegenerate
position orbit. Undoing the same column
character in (SC2) identifies the stabilizer
modules for two equal outputs. By I60 and
I58 this identifies the equivariant simples
$N$ and by OQ2 the original pairs.

If each shorter orthogonal simple is a constructed
one, use its inner record with its final bit as
the selection $\delta$ in I88. This gives an
injection into the complete alternating records.
The final bit is fixed at zero on empty $D$ and
is free even for the orthogonal line below a
lone row of $M$. The counting record need only
determine $M_0$ up to isomorphism. It need not
be its record in the positive construction.

## I99. Removing a relative frame

Here are two details of the [frame comparison](../ac/rectangular.md).
Keep differential modules with a commuting coefficient
algebra as in I57a. On a product of a frame open and
a base, suppose a general linear group acts transitively
on the frame variable, trivially on base and coefficients,
with differential its pullback fields. The frames are
onto maps from a fixed column space, or the dual
injections. Then a module with this algebraic action is
the ordinary pullback from the base.

Indeed the frame stabilizer is a general linear group
times a free rectangular parameter as a variety. It
acts trivially on the fibre since its derivative there
vanishes. To see this for a module over a base, pull
back the action isomorphism as in [I60](arrow-charts.md),
leaving the base variable unchanged. For a member of
the stabilizer Lie algebra the vertical field vanishes
on specializing at the fixed frame, including its
coefficients on any derivatives. Each matrix value of
the action on a section has zero derivatives by the
group law. Write its finite expression in independent
complex vectors. A rational function of the frame
stabilizer parameters with zero partial derivatives
is constant. This works over each base chart even
if there is torsion in the base. Local sections of
the orbit map are given by completing a pivot. Their
transports therefore identify the module with functions
times the same base module, independently of the
completion. In this identification the differentials
in the frame variable are ordinary derivatives since
the infinitesimal fields span them. The horizontal
derivatives and the coefficient action commute with
transport and act on the base factor.

We also need the converse **for submodules** of an
ordinary pullback with free coordinates, without an
equivariance assumption in those coordinates. On a
product chart with frame coordinates localized at a
pivot and any further polynomial free coordinates,
clear the pivot denominators of a section of a
differential submodule. Write the result as a
polynomial in these variables with base coefficients.
Differentiate by the multi-index of a term of maximal
total degree. This recovers the coefficient times
a nonzero factorial, with all other terms of that
degree killed. Subtraction and induction recover
each coefficient. The converse inclusion follows by
multiplication. Thus every such submodule is a
pullback. On two frame pivots the intersection in
the frame variable is nonempty and detects nonzero
base modules by tensoring over the ground field.
In the changes used here the free variables change
by affine substitutions over the frame and the
base. The constant inclusion of the base module
is unchanged, so the recovered submodules agree.
An action on the product preserving the pullback
structure therefore preserves a submodule exactly
when it preserves the corresponding one on the
base. Apply [I58](arrow-charts.md) to compare
two simple extensions from a common surviving open.

## I100. Data for complementary maxima

Use I96a for a first tie $x=y>0$. Choose the side
attained at a contributing point. Let $R$ be its
column space of dimension $r$ and identify the
nondegenerate image with $P$ in $V=P\perp Q$.
Here the block letter $Q$ is a space, distinct
from the left quotient of I94. Write $k$ for the
attained maximum and $l=n-k$, so the two spaces
have dimensions $k,l$. Under sign reversal $P$
has sign opposite to the chosen position, and
$Q$ has the chosen sign. In the joint module keep
the full block group $H=\mathrm O(P)\times\mathrm O(Q)$
and the coefficient algebra $B'$.

The joint module is simple also for this equivariance.
Every ordinary submodule is stable under the connected
groups by OQ2, and $H$ meets both components when
$n>0$. One may reflect in any nonzero block. The
column group in positive rank is connected on matrices
and its kernel acts by a scalar. At zero rank only
the scalar remains. Thus an $H$-stable submodule is
already stable under the original groups. Through the
partial exchanges keep the original $H$ operators
on vectors.

The defining dimension two deletions down is $2\ell$
with
$$
                     \ell=n-r-1 .
$$
Indeed $2r=n+x-1$ and $2\ell=n-x-1$ by H2.
Suppose the smaller pair $T$ is one of the positive
orthogonal constructions. Its twist in block order is
$\chi=\det_P^{e_P}\det_Q^{e_Q}$, including its final
bit. There is a preceding polynomial projection onto
this very $T$ by I87. The first two displayed sizes
explain why the product rank bound in [GP5](../ac/rectangular.md)
and the derivative minors in [GR5](../ac/rotation.md)
have consecutive thresholds.

## I101. An alternating tie

Suppose all shorter orthogonal simples in their good
packets at all signatures are the constructions.
For the current alternating tie put
$$
                  (u,v)=(n-K_+,K_+).
$$
The sum of the maxima in I96 is $n-1$ or $n$.
We prove that there is a maximal positive position
chart giving a smaller pair $T$ of signature $(u,v)$
in either case. Its inner record $\rho$ has
$t_+(\rho)=1$ and final determinant exponent zero.

* If the sum is $n-1$, both ranks are attained at
  the chosen joint point. Use the positive position.
  The unused line in the smaller diagram is positive
  and has a positive mark by I97. In the inner class
  before the total determinant all first coordinates
  in length one are nonnegative. A total determinant
  would reverse any such mark. Hence its bit is zero,
  and the presence of the positive mark gives
  $t_+=1$ by (PT3). Here $K_-=u-1$.
* If the sum is $n$, first take the attained side
  of I100. By [GP2–4](../ac/rectangular.md) the
  other side also has its full nondegenerate chart,
  with the same smaller pair in the same sign order.
  In particular we have the positive chart. If the
  first side was negative, its image had dimension
  $K_-=u$ in the positive part of $V$. This verifies
  the asserted signature without requiring the
  positive chart over the same top point.

  In sign order the two exponents of the smaller
  orthogonal construction are
  $(e_+,e_-)=(e,e+\epsilon_\rho)$ modulo two,
  with $e$ its total determinant bit. If
  $\epsilon_\rho=1$, [GR2–5](../ac/rotation.md)
  applied to the polynomial presentation in I100
  bounds the mixed product rank by $\ell$.
  The simultaneous frame open of GP4 gives a
  product of rank at least $n-r=\ell+1$ by GP5,
  a contradiction. Thus $\epsilon_\rho=0$.
  In particular $t_-=t_+=1$ by I88. The two
  block exponents are equal. On the **originally
  attained** side I97 gives a positive mark in
  the corresponding coordinate. Before the two
  twists the orthogonal lift adds the unmarked
  length-one pair by M3–4. This forces the common
  bit to be zero. The argument includes $\ell=0$.

The positive chart now determines the original
simple from $T$ by exactly the stabilizer and
extension argument of I98. This prevents a
collision also **between** the two rank sums.
By I88 one can use the shorter inner record,
with $\delta=0$, to count the present simple.
In both cases the additional bound for the
next step is
$$
     K_+=v,\qquad
     K_-\le u-[\,t_-(\rho)=0\,].
$$
If the bracket is one then $u\ge1$. This is
the point of ruling out the full rank sum for
opposite determinant exponents.

## I102. The exact alternating induction step

Assume good exhaustion in ordinary orthogonal type
for all shorter lists and signatures. For $C,M$
with a nonempty list, I98 and I101 inject the
isomorphism classes into the finite records of I88.
In each case the record determines the shorter
ordered group and constructed pair $T$. To choose
the relevant finite data it suffices to make
the construction for a finite family of distinct
simples. Each such family has size at most the
number of records, so this also bounds all classes.
The opposite injection is (PT5) on I87. Thus every
simple is a positive construction. The empty orbit
cases are already covered by I93.

Keep the **counting** injection as well. For each
such simple of positive alternating size write
$\rho$ for its shorter orthogonal record without
the final determinant, on $(u,v)$. With $x,y$
its first two dual rows before deletion we have
$$
  K_+=v,\qquad K_-\le
          u-[\,x=y>0\ \text{and}\ t_-(\rho)=0\,] .
$$
For a positive size with zero orbit in $C$ the
smaller space is empty, so these inequalities say
$0=0$ and follow directly from the zero position
space. The empty $C$ space with list $[1]$ has
the same convention. This statement requires
no equality between the two injections.
