# From a common annihilator to the individual polynomial lines

Use the [finite window and the row comparison](../../src/chapters/written_lines.tex)
with [the actual matrix and ideal tests](tests.md). Work over
$\mathbb C$. In this proof $R$ denotes a primitive quotient, $H$
is the integral Weyl group and $N$ is the number of ambient positive
roots. For $g\in W$ write $M_g$ for the standard family. In the
group algebra identify $M_g$ with $g$ and $c_w$ with the corresponding
row of the inverse matrix. For the first nonzero degree $m$ put
$$
 B_w(x,\nu)=\sum_{g\in W}a_\Lambda(w,g)\langle x,g\nu\rangle^m .
$$
Use the bilinear pairing, including the centre. A priori both $m$
and the polynomial could depend on the whole row.

## L5. Filtrations in the row calculation

Give $X=L(w\eta)$ its highest vector $v$, with $\eta$ regular
dominant. For any real Cartan direction $x$ with strictly positive
integral simple-root values put $X[n]$ equal to the sum of the
weight spaces of height at most $n$ below the highest weight.
Let $b$ be the maximum of one and the positive-root values.
PBW gives
$$
 X[n]\subseteq U_n v\subseteq X[bn] .
$$
Thus the exponent $d$ in the window calculation is the ordinary
word growth exponent of $X$, independent of the direction.
For any finite module over $R=U/\operatorname{Ann}X$ use a word
filtration by finitely many generators. All such growth exponents
are at most $2d$ by the finite free presentation and the window
estimate for $R$. The coefficient $e$ at degree $2d$ is rational,
a nonnegative multiple of $1/(2d)!$. The reason is that the
surviving orthants of unweighted word exponents in a free
presentation contribute one such multiple per orthant of dimension
$2d$. In particular no discreteness assumption on a real-valued
dimension is needed in the maximization step.

For an exact sequence start with good degrees on the middle
module and take the induced submodule and quotient levels.
The graded submodule is finite over the polynomial symbol ring.
Lifting its homogeneous generators gives a good filtration by
descending degree. Bounded shifts preserve top coefficients,
so $e$ is additive. This justifies applying the argument to
the submodules, quotient rows and images of maps occurring in
the comparison, even if an entry of a matrix has positive
filtration degree.

For the essential-ideal argument, a nonzero left ideal in the
prime ring need not be essential. What is used for a nonzero
coordinate $r$ is that $RrR$ is essential, which gives positive
$e(Rr)$ by finite generation. In the construction of a left
regular multiplier, if $\sum r_i b_i=0$ then multiply on the
right by the first $b_i$ with nonzero $r_i b_i$. All later terms
kill it, and the chosen equality of annihilators forces $r_i b_i=0$.
This verifies directness with the indicated sidedness.
The argument works in degree zero, where $e$ is ordinary dimension.
For the last step of (L1), when $e(P)>0$ choose positive integers
$a',b'$ with $a'e(P)=b'e(R)$. Apply the two opposite row maps
to these direct sums. The resulting bounds for $a'$ times the
column dimension lie between $b'\dim X[n-C]-o(n^d)$ and
$b'\dim X[n+C]+o(n^d)$ for one constant $C$. Divide by $a'$.
When $e(P)=0$ the row summand is zero, hence so is the matrix.

## L6. Computing the first coefficient without a limit

For a live translation to a dominant $\nu$ in the coset, the
single projection from T5 is given on all the labels with the
same annihilator by the very same idempotent over $R$.
Use the common annihilating product on the Verma tensor in T2.
The dimensions on the column side of (L1) use the filtration
by the original heights. A finite weight basis changes every
cut by at most a fixed integer, by adding its finitely many
weight differences to the old highest weight and subtracting
the new one. These differences in the chosen summand have root
lattice coordinates. Equivalently restrict first to the finitely
many contributing tensor weight spaces and use their height
shifts. The diagonal Cartan weight decomposition is respected by
the projection. Intersecting with the image therefore bounds the
translated height dimensions above and below by these shifted
cuts. The same calculation for the zero projection gives the
zero coefficient. A nonzero projection gives a nonzero row module
in a finite free module and has strictly positive $e$. Consequently
the translated simple has exponent $d$ and its coefficient is
multiplied by $e(P_{\eta,\nu})/e(R)$, independently of $x$ and
the chosen label in the left cell. Here $P_{\eta,\nu}$ is the
row summand of the common projector. This is (L2).

For the numerator calculation we can work in formal Laurent
series throughout. After removing the top exponential, an orthant
of leading-word exponents at height offset $c$ and with free
heights $b_1,\ldots,b_j$ contributes
$$
          e^{-tc}\prod_{i=1}^j(1-e^{-tb_i})^{-1}
$$
to the weight character at $tx$. This substitution is made in
the **rational expression** for the character. Indeed before
substitution the monomial boxes are rational functions in the
simple-root variables with denominators of constant term one
in those variables. The Verma identity holds in that power
series ring after factoring out the highest weight, or after
multiplying by one common monomial if needed. Multiply by the
finite denominators to get a Laurent polynomial identity. Each
denominator after substitution has a nonzero first term since
all positive-root heights are strictly positive. No summation
of infinitely many formal exponentials is required.

The contribution has pole order $j$ and leading coefficient
$1/\prod_i b_i$. Summing the boxes of dimension $d$ gives
$d!\,b_x$ by the same simplex count as in the finite window.
The highest exponential and the shift by $\rho$ have constant
term one. Clearing the full Verma denominator contributes exactly
$t^N\prod_{\alpha>0}\alpha(x)$ to first order. Thus all moments
of degree less than $m=N-d$ vanish and
$$
 B_w(x,\nu)=m!\,d!\, b_x(L(w\nu))\prod_{\alpha>0}\alpha(x)
$$
on a live dominant translation. On a killed translation every
moment vanishes. This is the normalization of (L3) for (3.10).
The case $d=0$ uses point boxes. For a torus $N=d=m=0$.

To pass to polynomial identities first remove the central
exponential common to the entire row. Arbitrary fixed imaginary
parts do not affect interpolation on the real lattice grid.
Add to one regular dominant point arbitrary nonnegative integer
multiples of each sufficiently divisible ambient fundamental
weight. The shifts lie in the root lattice and remain strictly
positive on the integral simple coroots. Thus these evaluations
are dense in the complex semisimple weight space, by repeated
one-variable interpolation. Positive integral directions are
dense in the semisimple Cartan by the same argument. All lower
polynomials vanish identically. Restoring an arbitrary central
exponential leaves the first coefficient unchanged and all lower
ones zero. In particular the integer defined by (3.10) really
is $N-d$, and at every regular dominant point its evaluation
at every positive integral direction is strictly positive.

## L7. Rank, descent and independence

At a fixed positive integral direction $x_0$ and regular dominant
$\eta$, use
$$
   p'_w(x)=B_w(x,\eta),\qquad
   p_w(\nu)=B_w(x_0,\nu)/B_w(x_0,\eta).
$$
The denominator is nonzero by L6. For every positive integral $x$
and every regular dominant $\nu$ the two ratios in (L2) agree,
so $B_w(x,\nu)=p'_w(x)p_w(\nu)$. The polynomial density argument
extends this to every pair. Both factors are homogeneous of degree
$m$, their normalization is common on the weight side within
one left cell by (L2), and evaluating another factorization at
$\eta$ and $x_0$ makes the reciprocal scalar ambiguity explicit.

For an invariant homogeneous differential operator of positive
degree $j\le m$ on the weight variable, its symbol takes the same
value at all the $g^{-1}x$ occurring, since $g\in wH$ by linkage.
In the other variable use $g\nu$ and the group $wHw^{-1}$.
The remaining sum is a scalar times the moment of degree $m-j$,
hence zero. Larger degrees kill each summand individually.
Each homogeneous part of an invariant operator is invariant.
Taking out the other nonzero factor gives the required harmonicity,
also for constants. This proves C-3.8.

The group acts on the weight variable by inverse substitution.
If $s c_w=-c_w$ then its moment gives $s p_w=-p_w$.
Conversely that sign on $p_w$ forces vanishing at the full
weight-coset wall of T5. The moment polynomial and the positive
directions are unchanged on enlarging the coset by C-3.4 and the
constant regular transition matrix. On a live value L6 at this
wall would be strictly positive. Thus the label is killed,
$w\alpha_s>0$ and $s c_w=-c_w$ by T5. In particular the
original $\tau$ in C-3.14 agrees with $\tau^+$ on the initial
coset. It is constant on the left cell by the common weight
factor. This proves the remaining implication of C-3.13.

For the converse on whole lines use the representation of
$\mathbb C W$ on $P_m=\operatorname{Sym}^m(\mathfrak h^*)$.
The moment is the matrix coefficient obtained by pairing the
action on $\nu^m$ with $x^m$. Both sets of pure powers span
by polarization. Hence for a basis vector of order $m$ the row
space in $P_m^*$ is exactly $\mathbb C p_w$, and a vector of
higher order has zero matrix. A proper decrease of a principal
basal left span strictly increases the order. In fact C-3.19
at regular evaluation gives a strict inclusion of ideals.
The corresponding proper quotient of the prime ring $R$ is by
a nonzero two-sided ideal, essential on the left by primeness.
The regular multiplier argument gives coefficient zero in
degree $2d$ in that quotient. The window formula for the new
primitive quotient forces its $d$ strictly smaller.

For any left ideal $J$ in the group algebra, the row space is the
image of $P_m^*\otimes_{\mathbb C W}J$ in $P_m^*$ by evaluation.
This map is injective because inclusion in the regular module
splits by averaging a linear projection. The tensor functor
preserves sums and intersections, by applying it to the split
exact sequence with terms $I\cap J$, $I\oplus J$ and $I+J$.
The row space of a principal basal left span of order $m$ is
one line, since the other cells in it have strictly larger order.
Intersect one such span with the sum of the spans from all other
left cells of order $m$. In the common simple basis every vertex
in the intersection belongs to a strictly reached cell, and hence
is invisible in degree $m$. Thus the line meets the sum of the
other lines trivially. This proves simultaneous independence.
Different orders give different homogeneous degrees. Consequently
equal weight lines are equivalent to equal left cells, even for
labels in different right cosets of $H$. Combining this with T7
gives C-3.12 and C-3.16 with all their original equivalences.

## L8. The four specialization statements

For clarity the order of deduction with the original labels is as
follows. By L7 the three tests defining $\tau$ coincide, including
when $\Lambda$ misses the wall. At any dominant $\nu$ the simple
walls generating $W_\nu$ are the ones through $\nu$ in the
integral chamber. Thus T5 gives the value $[L(w\nu)]$ precisely
if $\tau(c_w)\cap W_\nu$ is empty, and zero otherwise. This is
C-3.15 for the polynomial definition.

At any one regular dominant point equality of the two primitive
ideals implies mutual left reachability by T7. This implies
equality of ideals at every regular dominant point by the forward
order. There is such a point by W1. The common line and the
independence proof in L7 identify this equivalence relation with
equality of the weight lines. These are all four conditions in
C-3.12.

For arbitrary dominant $\nu$ realize an ideal by D7 and take the
unique live label in the fibre as in T7. This proves surjectivity
from the domain of C-3.16. On this domain the ideal equality is
exactly mutual left reachability by T7 and hence exactly equality
of the two polynomial lines. All labels in one cell have the same
live status by L7. Thus evaluation gives (3.12) and its inverse on
the stated cells. The common ideal of a dead cell is $U$. This
proves C-3.17 and justifies both maps in C-3.18. The containment
test in T7 involves these very same cells. The identification of
$\tau$ also applies to the full pair criterion of
[R2–R3](../casian/families.md).

## L9. The first matrix block on a double cell

The [coset matrix calculation](coset-basis.md) identifies the
regular cell spans and the [ambient right characters](coset-types.md)
determine which types occur on all copies.

The [regular support computation](support.md) identifies the unique
double cell carrying a fixed simple right type and calculates its
multiplicity. The first-degree comparison below also needs the
geometric identification.

First use $A=\mathbb C H$ with basis $c_u$ for $u\in H$.
In $\mathbb C W=\bigoplus_{d\in D(\Lambda)}dA$ each such
basis element is carried to $c_{du}$ by $d$ on the left.
Ambient left translation permutes the summands and then acts
inside by left $H$-translation, while the right action by $H$
preserves each summand. A left or two-sided basal span therefore
consists of all the $d$-translates of its intersection with $A$.
Conversely taking all translates of a basal span of the indicated
kind inside $A$ gives an ambient one, by the same formula. The
left and double cell partitions correspond under intersection
with $A$. The weight line and its degree are unchanged by $d$,
which acts invertibly in the first variable.

The order $m$ cannot decrease on a right edge. By T6 at a regular
dominant input each $T_y$, $y\in H$, has nonnegative integral simple
coordinates given at a separated output by an actual projected
tensor summand. Tensor with a finite representation has word
growth at most that of the initial module, by the diagonal
action on the tensor of a basis with filtered generators. Induced
filtrations give the same bound for subquotients by L5. The
exponent at the output computes the same order by L6. Since
the $T_y$ span the acting algebra, a nonzero coordinate of a
right translate is nonzero for some $T_y$. The left order
was proved in L7. Hence $m=m_D$ is constant on a double cell,
and every reachable label has order at least $m_D$.

Use the decomposition of $A$ into simple matrix algebras.
For detail, invariant complements are obtained by averaging,
and a simple endomorphism is scalar by taking an eigenvalue and
its kernel. Maps from the regular module to a simple are freely
determined by the value at one. Thus a simple occurs in the
regular module with multiplicity its dimension. The action map
from $A$ to the sum of endomorphism rings is injective by the
regular module and surjective by the dimension count. Two-sided
ideals are sums of entire blocks, by multiplying by matrix units.

For a cell $D$ of order $m$, let $J$ be its basal two-sided span
in $A$ and $J_0$ the span of the strictly reached vertices. For
each left cell in $D$ its basal left span has just one row line
on $P_m$ by L7. A nonzero action on two simple types, or on two
copies of one simple type, would give at least two independent rows,
since matrices act diagonally in the direct sum of copies. Hence
there is exactly one type of $H$ on which this left cell acts
nontrivially in $P_m$, and that type occurs there just once. Its
full block belongs to $J$. It cannot belong to $J_0$. Otherwise
the line of the left cell would be in the row space of $J_0$.
That space is spanned by the lines of left cells of order $m$
in $J_0$, since all other labels have larger order. This contradicts
the simultaneous independence in L7.

We verify the assertion also **across** an edge between different
double cells. Suppose an edge has source and target of the same
order $m$. A left edge stays in one left cell by L7. For a right
edge select $T_y$ detecting that coordinate, with its nonnegative
expansion, as above. Evaluate the order-$m$ moment at $x_0$ on
the first side. This is a row of the input matrix multiplied on
the right by an element of $A$, so it is supported on the one
input type. Terms of larger order give zero. Within one left cell
of order $m$ all the resulting rows are positive multiples of its
normalized line by L6 at $\eta$. Thus every occurring left cell
of that order has nonzero total coefficient. Each line belongs
to the dual of its own type in the direct sum of isotypic spaces.
Independence in L7 rules out a nonzero sum in any different type.
The target has exactly the input type.

A path with endpoints of the same order has that order throughout.
Consequently all vertices in $D$ give the same type, say $S_D$.
No strictly reached cell can have that same order. If it did, the
preceding path argument would give the same type there, putting
its full block in $J_0$, already excluded. It follows that $J_0$
is invisible on $P_m$ and the whole of $J$ is invisible below $m$.
The only block of $J$ acting at $m$ is the one for $S_D$, since
the actions of all basis elements of $J$ have just been determined.
In particular the lines indexed by the left cells in $D$ form a
basis of $S_D^*$, the row space of the full matrix algebra on its
unique copy. Complex conjugation preserves the real matrices of all
$c_u$ on the symmetric powers, so a different conjugate type would
give a second such block. An invariant Hermitian inner product
identifies the conjugate with the dual, giving $S_D\simeq S_D^*$.

## L10. Returning to the ambient group

The [generated span argument](generated.md) gives the truncated
induction step from a multiplicity-one occurrence on restriction.
It also identifies the actual subrepresentation realizing the
conclusion. The [matrix calculation](matrix-image.md) identifies
the action matrices on this generated simple constituent and
their restrictions along the copy of the input type. The [tensor comparison](tensor-image.md)
keeps both actions, including the inverse in the right action.
The [coset projection formula](coset-projector.md) provides a splitting
of the resulting map from the induced matrix block.

Let $a(\sigma)$ denote the first symmetric degree as in (3.14).
The fixed complement of the integral coroot space contributes
only in degree zero to that first occurrence. Indeed expand the
symmetric powers of a direct sum. A contribution of positive
degree from the fixed part would give an earlier occurrence.
Use a Weyl invariant positive form on the real root span and
an arbitrary nondegenerate symmetric form on central directions
to exchange the reflection representation and its dual.
A first occurrence exists for every type since polynomials on
a regular free finite orbit give the regular representation,
extend by interpolation and split by averaging.

For any $H$-type occurring once in its first degree $m$,
the $W$-submodule generated by that unique copy in $P_m$ is
irreducible. In a decomposition of $P_m$ into simple $W$-modules
the sum of the restriction multiplicities is one. Thus precisely
one summand contains that copy, with multiplicity one, and its
$W$-type occurs once. Any earlier occurrence of that $W$-type
would give an earlier occurrence on restriction. This proves the
truncated induction assertion used here. In particular the
$W$-span of $S_D$ is $j_H^W S_D$.

The map in (3.17) is the action matrix on $P_m$ paired with pure
powers in the two variables. It is equivariant because the group
algebra actions are ordinary left multiplication and right
multiplication by the inverse. By L9 it vanishes on every strict
lower cell, including after left translation by $W$. Its image
is the space of all maps from the single copy of $S_D$ to
$j_H^W S_D$, extended by zero on other $H$-types. Indeed the
block of $A$ acts by all matrices on $S_D$ and the ambient group
algebra acts by all matrices on the generated irreducible space.
Rank-one matrices and their left translates already span every
indicated map. Thus (3.19) has image $j_H^W S_D\otimes S_D^*$.
By L9 the latter factor is isomorphic to $S_D$ and is realized
by the weight lines themselves.

Any other right constituent of the two-sided span has strictly
larger first degree by the block test of L9, since dual types
have the same multiplicity in a self-dual symmetric power.
This gives the first-degree and uniqueness calculation in C-3.22(a)
and the polynomial basis of C-3.24 with the intrinsic label.
Identifying this label with the independently defined Lusztig
special representation requires a comparison with that definition.
No such identification was used to derive the matrix image,
strict inequalities or line independence.
