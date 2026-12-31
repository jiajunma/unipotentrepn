# The generic order from one-box restrictions

[Sommers, definition in §5](https://arxiv.org/pdf/math/0104162) · [#843](https://github.com/jiajunma/unipotentrepn/issues/843) · [The two color labels, B2–B4](../joseph/signatures.md) · [Generic degree convention, U5](../joseph/leading.md) · [Reflection traces, F1–F2](../joseph/classical.md)

For the kernel test the order at zero is enough. We compute
it by taking traces of two words in the next rank. This
avoids an assumption on the generic degree formula or on
a table of families. Partitions labeling symmetric group
modules here are written in **rows**. The first color is
trivial on its coordinate signs.

## A1. Branching for the individual labels

Write $M_\alpha$ for induction of the trivial character
from permutation blocks with sizes $\alpha_i$, zeros
allowed. Work with real characters and the ordinary
inner product. For two lists of equal total the inner
product of the two permutation characters counts all
nonnegative integral matrices with these margins. Indeed
it counts orbits on pairs of decompositions by averaging,
and the intersections determine each orbit. For different
totals set the inner product to zero.

Use $k$ variables each on the two sides. Put
$M(X)=\sum_{\alpha\ge0}M_\alpha X^\alpha$ and
$\Delta(X)=\det(X_i^{k-j})=\prod_{i<j}(X_i-X_j)$.
The orbit calculation gives
$$
 \langle\Delta(X)M(X),\Delta(Y)M(Y)\rangle
 =\Delta(X)\Delta(Y)\prod_{i,j}(1-X_iY_j)^{-1}
 =\det((1-X_iY_j)^{-1}).
$$
For the last identity clear the denominators on the
right. The numerator is alternating in each list and of
degree at most $k-1$ in each variable, so is a constant
times the two Vandermondes. The first nonzero degree
of the determinant before clearing uses the distinct
exponents $0,\ldots,k-1$ from the geometric series,
giving the two Vandermondes with constant one by
expanding in permutations. These manipulations are
coefficientwise finite.

For $\delta=(k-1,\ldots,0)$, the coefficients at
$X^{\rho+\delta}$ for row partitions $\rho$ of a
fixed size at most $k$ now form an orthonormal list.
Indeed in the determinant a strictly decreasing
$X$-list paired with a strictly decreasing $Y$-list
requires the same list and the identity permutation.
Each coefficient is $M_\rho$ plus a sum of signed
$M_\alpha$ whose decreasing rearrangements strictly
dominate $\rho$. In fact
$\alpha_i=\rho_i+\delta_i-\delta_{w(i)}$ and all
prefix sums are at least those of $\rho$, strictly
somewhere for nonidentity $w$. Omit negative indices.
By B2 and the crossed zero-one bounds, $M_\alpha$
contains only types with row partitions dominating
the rearranged list, and $M_\rho$ contains $S^\rho$
once. Therefore the coefficient contains $S^\rho$
with coefficient one. Norm one proves it equals
$S^\rho$.

Inducting $S^\rho$ with permutation sign on $j$ more
letters adds a vertical strip of size $j$, once for
each possibility. Here is the coefficient argument,
with $k$ at least the final total. The inner product of
$M_\alpha$ with the induction of $M_\beta$ and sign
counts nonnegative matrices of intersections as before,
with an extra column having $j$ ones and the other
entries zero. On this column the stabilizer sign is
trivial exactly for entries at most one. Hence
$$
 \langle\Delta(X)M(X),
     \operatorname{Ind}(\Delta(Y)M(Y)\boxtimes\operatorname{sgn}_j)
   \rangle=e_j(X)\det((1-X_iY_l)^{-1}),
$$
where $e_j$ sums the square-free monomials of degree
$j$. Take the coefficient of $Y^{\rho+\delta}$ and
a strictly decreasing $X$ exponent. Adding zero or
one to each entry of a permutation of $\rho+\delta$
cannot reverse an inversion to a strict decrease.
Thus only the original order works, giving exactly
the claimed strips. Transposing by sign gives the
horizontal strip rule for trivial induction. For $j=1$
the adjoint restriction removes one corner once. This
adjunction follows by mapping the summand at the base
coset and transporting to all cosets.

For the full signed group $B_n$, B3 now gives
multiplicity-free restriction to $B_{n-1}$ by removing
one corner of either row partition $(R,S)$. Indeed
partition the coloring spaces according to the color
of the forgotten letter. In each case the remaining
coloring stabilizer restricts just that symmetric
factor by one letter. This includes empty colors and
the restriction to the trivial group at rank zero.

## A2. The signed Hecke tower, including the fork

Order coordinates so that the first one has the
single sign generator and the remaining generators
are adjacent swaps. Let $q$ be an indeterminate.
Use $T_0$ with eigenvalues $Q,-1$ and $T_i$ for
$i>0$ with $q,-1$. For types B,C take $Q=q$.
For type D use the extended signed algebra with
$Q=1$. In all cases write $\tau$ for the coefficient
at the identity in the standard basis. Work first
over $\mathbf C[[q-1]]$ with square roots having
constant term one. Dividing a generator by the square
root of its positive parameter gives the normalized
basis of H1. Its construction by commuting left and
right rules works here as well. On a collapsed square
the two simple generators are conjugate, hence have
the same parameter. Along a shortest word the counts
by parameter are intrinsic since it crosses each
separating mirror once. Thus the unnormalized product
on a reduced word gives the corresponding standard
basis element. The normalized inverse-index basis is
trace-dual as in H1, so the trace is nondegenerate.

For $Q=1$ the even sign subgroup gives the ordinary
type D Hecke algebra. In fact $T_0^2=1$, and the
type D generators are the adjacent swaps and
$T_0T_1T_0$ when $n\ge2$. The sign generator
preserves the positive pair roots and exchanges
the two fork tips. To verify the basis claim, count
only the separating pair mirrors for D length.
For an adjacent swap the sign test for its simple
root is the same in both systems. The extra generator
is obtained by conjugation by $T_0$, which permutes
basis elements by multiplication on either side.
Thus the normalized multiplication rules on the span
of the even elements are exactly H1 for D. This proves
the claim including the trace. Adjoining $T_0$ gives
the other coset. For $n=1$ the even algebra is just
the scalars. At zero both algebras are scalars.

Here are details of specialization used in the tower.
Any of these finite free algebras reduces at one to
the split group algebra of B3 or L9. Lift a complete
set of diagonal matrix units to orthogonal idempotents.
For one lift $p$ replace it successively by
$3p^2-2p^3$, squaring the precision because the
idempotence error of this polynomial is divisible
by $(p^2-p)^2$. Take the limit and continue in the
complementary corner, taking the final complement.
Each corner between two lifts is free of rank zero
or one according to its reduction. Indeed the corner
projection splits the underlying free module. Lifts
of bases of its reduction and of the complementary
reduction together give a basis by the determinant
test. In each matrix block lift arrows to and from
one fixed diagonal position. Normalize their composite
at that position to one by dividing by a unit.
The opposite composite is an idempotent reducing
to the identity in a rank-one corner, hence the
identity. Products of the arrows give all matrix
units. This proves splitting over the stated ring.

The multiplicities on restriction are unchanged by
specialization, since each smaller diagonal unit
acts by a projector whose rank is unchanged by the
same basis test. Over the fraction field let $w_E$
be the coefficient of the matrix trace on the block
labeled by $E$ in $\tau$. Thus it is the trace of
each diagonal unit. In equal parameters this is
the reciprocal Schur element of U5 by the matrix
trace definition. The labels agree since the split
realization there is regular at one and each central
block projector has the prescribed specialization.
For $Q=1$ compare the two traces by restriction to D.
By B3 the two ordered lifts of an unequal pair have
equal $w_E$, since changing the sign of $T_0$ is a
trace-preserving automorphism interchanging them
at one. It acts on the basis by the parity of the
single sign letters. Thus the D weight for the
unordered pair is twice this weight. For an equal
pair each of the two D weights is the one extended
weight, by the two distinct constituents in B3.
The factor two has order zero. These facts let us
work throughout with the full tower.

## A3. A rational recursion for the trace weights

In the full tower let $L_1=T_0$ and
$L_{i+1}=q^{-1}T_i L_i T_i$. Up to its indicated
power of $q$, $L_i$ is the standard element for
changing the sign of coordinate $i$. Its word has
length $2i-1$, since it reverses that coordinate
root and both positive pair roots against each
earlier coordinate in this ordering. Their product
through $n$ therefore has length sum $n^2$, the
length of $-1$. Thus $L_1\cdots L_n$ is
$q^{-n(n-1)/2}$ times the central longest lift,
central by the two descent rules in H1.
On the generic simple with row partitions $R,S$,
$p=|R|$, $d=|S|$, the scalar is
$$
                (-1)^d Q^p q^{c(R)+c(S)},                     \tag{6}
$$
with $c$ as in F2. Indeed the specialization is
$(-1)^d$ by the coloring. To compute the determinant
of the longest lift, a letter contributes a power of
its positive parameter equal to the multiplicity of
the positive eigenvalue. The multiplicity is unchanged
at one by the two spectral projections. Conjugating
letters by prefixes counts each reflection once.
After division by the dimension, the sum of positive
multiplicities over coordinate reflections is
$(n+p-d)/2=p$, by F2. Over paired reflections it is
$n(n-1)/2+c(R)+c(S)$. The normalization cancels the
first term. Taking the power equal to the dimension
and comparing the constant terms proves (6), since a
unit of finite order with constant term one is one.

A path through the successive labels determines a
line by multiplicity-free restriction, starting with
the empty pair. The corresponding projector is the
product of their central block projectors, which
commute by nesting. On a step adding a box of row
$i$ and column $j$, in ordinary decreasing row order
starting at one, the eigenvalue of the new $L$ is
$$
             v=Q q^{j-i}\quad\text{or}\quad -q^{j-i}          \tag{7}
$$
in the first or second color, by dividing (6) for
the two ranks. Here adding the box changes $c$ by
$j-i$, by the row and column counts in F2. The same
numbers label removable boxes by reversing a step.
The addable and removable numbers at a fixed pair
are all distinct. Within a color the exponents of
the removable and addable ends strictly interlace
when scanning the successive runs of equal row
lengths. Between colors the signs distinguish them.

Fix a pair $\lambda$ at rank $n$ and write $A,R_0$
for its sets of addable and removable numbers.
For $v\in A$ put $p_v=w_{\lambda+v}/w_\lambda$,
where $\lambda+v$ means the indicated extension.
All weights are nonzero by the trace pairing.
There are two more addable than removable numbers.
We claim
$$
            p_v=
       \frac{\prod_{w\in R_0}(1-v/w)}
            {\prod_{u\in A\setminus\{v\}}(1-v/u)}.            \tag{8}
$$
Take a path projector $e$ at rank $n$ ending at
$\lambda$. In rank $n+1$ it breaks up as the sum
of the child projectors. Taking traces gives
$\sum p_v=1$. Also $\tau(eL_{n+1})=0$, since the
sign change of the new coordinate is outside the
smaller group and normalized inverse indices are
dual. Hence $\sum p_v v=0$.

For $w\in R_0$ choose the path so its last step uses
$w$. This is always possible by removing that box
and filling the remaining diagrams in row order.
Then $L_n$ acts on the path by $w$. The quadratic
relation and the definition give
$$
             T_n L_{n+1}=L_n T_n+(q-1)L_{n+1}.
$$
Compress to a child path projector. The diagonal
coefficient of $T_n$ is $(q-1)v/(v-w)$. As
$\tau(eT_n)=0$ by the same trace pairing, it follows
that $\sum p_v v/(v-w)=0$. These identities use
only the diagonal coefficients since the trace
vanishes on off-diagonal corners. The ratios $p_v$
depend only on the two end shapes by A2, so all
these equations hold for one list of unknowns.

Consequently $\sum_{v\in A} p_v v/(v-z)$ has value
one at zero, zeros at all $w\in R_0$ and order at
least two at infinity by the first moment. Its
denominator divides $\prod_{u\in A}(1-z/u)$.
The numerator with this denominator has degree at
most $|A|-2=|R_0|$. It must therefore be
$\prod_{w\in R_0}(1-z/w)$. Multiplying by $1-z/v$
and evaluating at $v$ proves (8). At rank zero
there are no removable boxes, and the two moment
identities suffice. In particular every $w_E$ is
a rational function of $q$ by induction from the
empty pair of weight one.

## A4. The order as a sum of minima

Write $\theta=1$ for the equal-parameter signed group
and $\theta=0$ for the D calculation. Pad the row
partitions to lengths $m+\theta,m$ and list them
in **increasing** order. In each color form the numbers
$$
                   z_j=\rho_j+j,
                         \qquad j=0,1,\ldots ,
$$
where $\rho_j$ is the row length at zero-based position $j$.
In the following sum combine the two lists, keeping
positions distinct. If $z^0$ denotes the lists for
empty diagrams with the same padding, then
$$
       a_{\rm L}(E)=
       \sum_{i<j}\min(z_i,z_j)-
       \sum_{i<j}\min(z_i^0,z_j^0).                           \tag{9}
$$
Here $i,j$ in the sums range over all positions in
any fixed enumeration. Adding one initial zero to
each list shifts all old entries up by one, with
the same change in the empty sum. Thus sufficient
padding for every step can be assumed.

Let $c_v$ be the exponent of $q$ in the signed monomial
$v$ of (7). The order of $1-v/u$ is
$-(c_u-c_v)_+$, where $x_+=\max(x,0)$. At equal
exponents distinct monomials have opposite signs.
For $g(a)=(a-c_v)_+$, (8) gives
$$
 \operatorname{ord}_0 p_v=
      \sum_{u\in A}g(c_u)-\sum_{w\in R_0}g(c_w)
   =\sum_i\big(g(z_i+1-m)-g(z_i-m)\big)+2g(-m).
$$
Indeed a potential addition in row $j$ gives exponent
$z_j+1-m$, a removal $z_j-m$, using $Q=q^\theta$.
Between equal adjacent lengths the inadmissible addition
to the earlier row cancels the inadmissible removal from
the next. The two formal removals at the initial zero
of each list account for the correction. This proves
the identity also for an empty color.

For the chosen addition at position $l$ we have
$c_v=z_l+1-m$. Hence $g(-m)=0$ and the increment
is the number of entries strictly greater than $z_l$.
This is exactly the increase in the first sum of
(9) when $z_l$ increases by one. Start at the empty
pair and induct. By A2 and U5 the order of the trace
weight equals the order of the generic degree, since
the length polynomial has constant term one. For D
the order is unchanged by the trace factor in A2,
for either half at equality. This proves (9).
