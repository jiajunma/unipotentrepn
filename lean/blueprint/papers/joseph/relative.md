# The operator between two graded summands

[Graded words](hecke.md) · [Signs and splittings](lefschetz.md) · [#721](https://github.com/jiajunma/unipotentrepn/issues/721) · [Counting v4 §3.6](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23)

We adapt the relative Hodge argument of
[Elias and Williamson](https://arxiv.org/abs/1607.03271).
We only need two factors and the auxiliary case of three
with a simple middle letter. We give the complex argument for
injectivity explicitly so that all subsequent tests use finite
graded real spaces and the two maps already constructed in H9.

## V1. Ordinary multiplicity spaces

For a finite graded sum $M$ of shifted summands let
$V_z^i M$ record the real multiplicities of $B_z(-i)$.
For a homogeneous map of degree $r$ keep the scalar blocks
$$
             V_z^i M\longrightarrow V_z^{i+r}N .
$$
Indeed a component into $B_t(-j)$ has underlying degree
$r+i-j$, hence vanishes for $j>i+r$ by H9. Equality
requires $t=z$ and a scalar on $B_z$. Consequently keeping
these blocks respects compositions, sums and identities.
Changing a splitting gives the unique comparison from the
identity map with its two splittings. Outside multiplication
on either side by any homogeneous polynomial of positive
degree acts by zero, since it preserves the actual summands.
The upper character of $M$ in the $C_z$ basis has coefficient
$\sum_i v^{-i}\dim V_z^i M$, by H2, H3 and H9.

A perfect symmetric invariant form as in H4 identifies $M$
with its graded right dual, with left action by transpose.
The dual of $B_z(-i)$ is $B_z(i)$ by its fixed form.
Applying the scalar blocks to the identification and its
inverse gives perfect symmetric real pairings between
$V_z^i$ and $V_z^{-i}$. In detail, transpose reverses
each matrix of components using the individual forms,
and transposes its degree-zero blocks over the reals.
Thus adjoints descend, also for maps of nonzero degree.
Multiplication by a linear form between two tensor factors
is self-adjoint by the tensor formula of H4 and has degree
two. The spaces of a product with factor lengths summing
to $n$ have the parity of $n-\ell(z)$, since the entire
word has parity $n$ and $B_z$ has parity $\ell(z)$.
These facts also apply to the polarized sums of H6 with
the indicated additional signs.

## V2. Vanishing in products of two-term complexes

Take bounded cochain complexes of the sums in V1,
with differentials of internal degree zero. Write
$$
                     T_s=[B_s\xrightarrow{m_s}R(1)]
$$
in cochain degrees zero and one. Tensor products use the
usual sign $(-1)^j$ for a differential to the right of
a term of cochain degree $j$, so the two cross terms
in the square cancel. We need the property
$$
                 H^j(V_z^i C)=0\qquad (i<-j) .             \tag{V}
$$
It holds for an unshifted sum in degree zero.

Here are details about cancellations used below. If a
differential between two decomposed terms has an isomorphism
$A$ as one block, invertible row and column operations turn
the matrix with rows $(A,B),(C,D)$ into the direct sum of
$A$ and $D-CA^{-1}B$. The adjacent differentials are zero
on the isolated pair by the square-zero relation. Deleting
this contractible pair preserves the cohomology of any
additive functor on the complex. The incoming differential
keeps its projections to the remaining source summands.
Tensoring the pair with a complex still gives a contractible
complex, by tensoring the inverse homotopy with the identity
and using the cochain signs.

Cancel scalar pivots between identical shifts and labels
until none remain, which terminates by the finite number
of summands. The $V_z^i$ differentials are then zero.
Consequently (V) gives a representative with each term in
degree $j$ a sum of $B_z(l)$ for $l\le j$. Tensor it on
the right with $T_s$. In a single row from $B_z(l)$, an
ascent gives only shift $l$ at $j$ and $l+1$ at $j+1$,
by H8. For a descent the $B_z(l+1)$ in degree $j$ maps
isomorphically to $B_z(l+1)$ at $j+1$ by (D), up to
the cochain sign. After cancellation only $B_z(l-1)$
remains. Thus every row satisfies (V), taking account of
the old cochain degree. The rows in decreasing old degree
give a finite filtration split on terms. On applying
$V_z^i$ the short exact sequences of complexes yield (V)
by their cohomology sequences. The left version follows
by reversal, since $m_s$ is unchanged. We have proved (V)
for a product of any number of the $T_s$ on either side
of an unshifted sum, also with just the unit in the middle.
It persists under all the cancellations above. In particular
in a nonnegative such complex the initial differential
induces injections on $V_z^i$ for $i<0$.

## V3. Isolating the two initial maps

We first compute the upper layers of a reduced product
$T_{s_1}\cdots T_{s_m}$ for $x=s_1\cdots s_m$. Take the
functorial upper layer of H2 at $u$ term by term, then
reduce on the left at zero. Its cohomology is zero except
at $u=x$ in cochain degree zero, where it is the single
generator of $\Delta_x$. Here and below all layer
comparisons respect the internal grading.

For the proof start with the unit and append $T_s$ to
a product for $x$ with $xs>x$. In H2 group an adjacent
pair $a<b=as$. On this subquotient the old layer $b$ is
a submodule with quotient the old layer $a$. This is an
exact sequence of complexes since the upper filtration
is functorial. Tensor with the two columns of $T_s$ and
take either new upper layer inside the pair. For the
first column this still gives a short exact sequence on
terms because the old sequence splits upon restriction
to $R^s$ on the right, as shown in H2. For the second
it is just the old layer or zero. Both remain exact
on left reduction by graded freeness of the quotients.
Multiplication preserves these sequences by naturality.
Other pairs do not contribute since each grouped layer
stays on its own pair and the ordering is the grouped
one of H2.

On each pure old layer this calculation is the reduced
old multiplicity complex tensored over the reals with the
two-column calculation for one copy of that graph. Indeed
maps between sums on one graph are matrices of left
polynomials, and extend in the first column by precisely
the same matrices. Thus an acyclic old layer contributes
nothing, by splitting the finite exact complex of real
spaces into pairs. The only surviving old index is $x$,
the shorter in its pair. For $\Delta_x B_s$ the projection
to the shorter graph by $m_s$ identifies that layer with
$\Delta_x(1)$. The larger layer is its kernel, a single
$\Delta_{xs}$ by H2. This proves the assertion by induction.
It applies unchanged after deleting contractible pairs.

Now choose a strictly dominant $\rho$ and take the nested
construction of (A) for it. We claim that by changes of
coordinates and such cancellations a reduced product
can be taken to have initial term $B_x$, with initial
differential
$$
                B_x\longrightarrow F_x(1)\oplus U,
                        \qquad (D_x,0).                     \tag{I}
$$
Here $U$ is allowed to contain unused terms. The assertion
for the empty word is immediate. Given it for $x$, append
$T_s$ in an ascent. In cochain degree zero one has $B_x B_s$.
In degree one the active terms are $F_x B_s(1)$ and
$B_x(1)$. Rescale the latter coordinate so that the
coefficient of $m_s$ is $\sqrt{\gamma}$ of H7 with $t=0$.
All components into $U B_s$ are zero.

For each descending $B_y$ in $F_x$ cancel the $B_y(2)$
in $B_y B_s(1)$ by the isomorphism to the corresponding
$B_y(2)$ in $F_x(2)$ in cochain degree two. These pivots
form one invertible block by (D) and the tensor
differential. The projections of the first differential
to the remaining terms are unchanged. Its active targets
are now unshifted copies $B_y$ from the descents and
copies $B_t(1)$ from the ascents and $B_x(1)$.
The initial term is a sum of unshifted copies, one
$B_{xs}$ and lower terms by H8.

For each $z<xs$ take the upper layer at $z$ and reduce
as above. Its differential out of degree zero is
injective by the layer computation. On the copies
$B_z$ of the initial term take their top generators of
internal degree $\ell(z)$. In $B_t(1)$ every reduced
generator on this layer has degree at most $\ell(z)-1$
by triangularity of $C_t$. In unshifted targets only
$B_z$ itself has such a degree $\ell(z)$ generator.
The unused targets have zero component. Thus on these
source copies the ordinary scalar matrix to the unshifted
copies with the same label is injective. Choose an
invertible square minor and cancel all these lower sources.
The top source has zero components to the pivot targets
by H9, so its components to the shifted terms are unchanged.
They are exactly the restriction in H9 after dropping
the descents. This gives (I), including the zero components
to any unused terms. It also proves the reversed version
for (A') using a reversed reduced word for $x^{-1}$ and
the positive form comparison in H8.

Denote the map in (A') by $D'_x$ with target $F'_x$.
Apply V2 to the two reduced products with the reversed
choice for $x$ and the forward choice for $y$, with
middle term either $M=R$ or $M=B_s$. Make the above
cancellations in the two factors. The complexes stay
nonnegative, and (V) persists by the tensor homotopies.
Ignoring zero components of their first differential
proves that
$$
        (D'_x M B_y,\ B_x M D_y)\ \text{on } B_x M B_y          \tag{W}
$$
is injective on every $V_z^i$ with $i<0$, raising $i$
by one. Rescaling either component by a nonzero scalar
keeps the injection. This argument needs no comparison
between complexes of different reduced words.

## V4. Isomorphisms in the middle

On $V_z(B_x B_y)$ take $L$ to be multiplication by
$\rho$ in the gap. On $V_z(B_x B_s B_y)$ take
$L=aL_1+bL_2$ for $a,b>0$, where $L_1,L_2$ use $\rho$
in the first and second gaps respectively. For either
product let $n$ be the sum of the lengths. We prove
the sign rule of H5 with index $n-\ell(z)$ in both
cases. Empty multiplicity spaces are allowed.

Induct on $n$. First establish the Lefschetz isomorphisms
at this $n$, assuming both sign rules at smaller $n$.
For a pair use (W). The two components commute with the
gap operator, using the same gap on their targets.
Their adjoint squares on the product before taking $V_z$
are respectively
$$
                L-L_{x\rho}^{\rm out},\qquad
                L-R_{y^{-1}\rho}^{\rm out}
$$
by (A') and (A), where the outside terms are at the
two ends. These outside terms vanish by V1. Thus the
adjoint square on multiplicities is $2L$. For a triple
multiply the first component by $\sqrt a$ and the second
by $\sqrt b$. They intertwine the operators at both
gaps, and their joint adjoint square is $aL_1+bL_2$
on multiplicities by the same calculation.

In each case the targets have the sign rule of index
$n-1-\ell(z)$. Indeed for a shorter factor $B_t$ in
$F'_x$ the new total is $n'=n-\ell(x)+\ell(t)<n$.
The form multiplier has sign
$(-1)^{(n-1-n')/2}$ by H9, precisely changing the
inductive index to the stated one. The verification
for $F_y$ uses $y$ in the same calculation. Consequently
(W) and the weak test in H5 give all required
isomorphisms. This applies also when one or both outer
factors are the unit, including $n=0$.

## V5. A descent with two gaps

We record the form and operator in the descent case
$xs<x$. By H6 write $B_x=M\otimes_{R^s}R$ as the
summand of $B_{xs}B_s$ cut out on restriction, absorbing
the shift in $M$. Choose the form via that summand,
which allows a positive scalar adjustment by H8.
On $m\otimes f,m'\otimes g$ it has the form
$$
                      fg\,q(m,m'),\qquad q(m,m')\in R^s .
$$
Indeed on the larger extension the middle coefficient
is $\partial_s$ of the $B_{xs}$ pairing, by H4. This
proves the assertion on restriction. In $B_x B_s$
the middle polynomial has basis $1,h=\alpha_s/2$ over
$R^s$. In this order the summands in (D) have both
diagonal pairings zero and cross pairing the original
form of $B_x$. This follows by applying $\partial_s$
to $q$ times the two middle entries, since
$\partial_s(1)=\partial_s(h^2)=0$ and $\partial_s(h)=1$.
The same is true after tensoring by $B_y$ and applying
V1. Thus for $P=V_z(B_x B_y)$ the resulting space is
$P(1)\oplus P(-1)$ with this cross pairing.

On these copies $L_2$ is diagonal, acting by the pair
operator. The first gap multiplies the middle polynomial
by $\rho=\rho_0+c h$, with $\rho_0$ invariant and
$c=\rho(\alpha_s^\vee)>0$. Its lower left block is
$c$ times the identity, and the other blocks arise
from $\rho_0$ and $c h^2$ acting as invariant
polynomials. In particular for $a=t>0,b=1$ change
bases by $t^{-1/2}$ on the first and $t^{1/2}$ on
the second. The cross pairing is unchanged, and in
the limit $t\downarrow0$ the operator is the pair
operator on both diagonals with lower left $c$ and
upper right zero. This is the tensor operator with
a two-place string of index one and positive bottom
test. If the pair has the sign rule, H5 gives the
triple rule at this limit and hence for small positive
$t$ by openness and continuity. When the isomorphisms
of V4 hold, continuity along the positive ratios and
positive scaling give the rule for every $a,b>0$.

## V6. Propagating the signs

Continue the induction of V4. At fixed total $n$ prove
the signs for pairs, then triples, in increasing order
of the length of the last factor. For a pair ending
in the unit, only $z=x$ occurs, in degree zero with
positive form and index zero. For a triple whose final
length has been reached, suppose first $xs>x$. At
$a=0,b=1$ use the orthogonal decomposition of $B_x B_s$
in H8. The operator preserves that decomposition after
tensor with $B_y$, since only the second gap acts.
For the factor $B_{xs}$ the pair is known at this same
final length and total. All lower factors give pairs
of smaller total with the signs adjusted by H8 as
in V4. Thus the rule holds at this endpoint, hence
throughout $a,b>0$ by V4 and H5. For $xs<x$ use V5
and the pair of total $n-1$.

To obtain a pair ending in $B_{sy}$ with $sy>y$, take
the triple ending in $B_y$ with this middle letter $s$.
At $a=1,b=0$ decompose $B_s B_y$ by the reversed H8.
The isomorphisms hold at the endpoint because all
the resulting pairs have them by V4 or by smaller
total. Therefore H5 supplies the endpoint signs by
continuity from positive $b$. Restrict to the orthogonal
top summand. Its form agrees up to positive multiplication
with the pair form, so it has the required signs. Every
nonempty last word is reached this way. This completes
the inner induction and then the induction on $n$.

In particular multiplication by $\rho^i$ between the
factors of $B_x B_y$ induces an isomorphism from the
copies of $B_z(i)$ to the copies of $B_z(-i)$ on
scalar blocks for every $i\ge0$. No condition on the
two-sided cells of these three labels has been used.
