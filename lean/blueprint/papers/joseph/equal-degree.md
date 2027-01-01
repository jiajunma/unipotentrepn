# Simple reflection moves at constant annihilator dimension

[Counting v4, Remark 4.19](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=36) · [#743](https://github.com/jiajunma/unipotentrepn/issues/743) · [Integral edges](edges.md) · [Real cells](../casian/tensor.md) · [Two successive tests](../../src/chapters/written_cells.tex)

The remark suggests extending the list of operations. We give
an explicit extension valid for all integral systems. It uses a
numerical test in addition to a simple-reflection coefficient.
One can compute the number from a single polynomial line. The
smaller list of rank-two and fork operations in C-4.18 has its
own [proof](branching.md).

## Q1. The rule

Write $H=W(\Lambda)$, $S$ its simple reflections and
$N$ the number of positive roots of the ambient group. Use
the regular simple basis $c_a$ in the highest weight case
and the regular simple basis $b$ for the given admissible
pairs as in [V1](../casian/tensor.md). The left label of $b$
is the highest weight left cell of $a$ if the annihilators
match at one dominant regular point, as in C-4.6. For
either basis element $x$ put
$$
   t(x)=\dim\operatorname{AV}(\operatorname{Ann}x(\eta)),
   \qquad A_s=1+s .
$$
Use a regular dominant $\eta$. To compute the move do
not test for membership in a cell. Keep
$$
    Q_s(x)=\{ x' : [x'] A_s x\ne0,\quad t(x')=t(x) \}.       \tag{Q1}
$$
Loops may be retained. For a highest weight left cell $L$
take all left labels of $Q_s(c_a)$ for one representative
$a$ of $L$. Denote this set by $Q_s^L(L)$ provisionally.

The number $t$ is $2(N-m_D)$ by C-3.26 and V1, with
$m_D$ the first nonzero moment degree on the attached
double cell $D$. In particular $t$ is independent of the
regular dominant point. We will show that this prescription is independent of $a$,
preserves the cells as required above (4.16), and satisfies
$$
       \{L_{b'}: b'\in Q_s(b)\}=Q_s^L(L_b).                  \tag{Q2}
$$
Its directed closures on left labels are precisely the double
cells. Thus these additional maps suffice also in $F_4$,
$E_6$, $E_7$ and $E_8$. They do not assert that a particular
independently specified list of exceptional maps suffices.

By C-3.5–6 and [E1](edges.md) we can work on the copy
$\mathbf C H$ in the highest weight space. Use the convention
that $g$ acts in the family variable by right multiplication
by $g^{-1}$ there. Simple letters are unchanged. The different
cosets are positive left translates with the same left labels.
By C-4.4 and V1 use a root coset through a regular point on
the real side. This preserves the real simple basis since
restriction is identified by evaluation at that point.
All the arguments below keep the components of the compact
group.

For $y\in H$ write $T_y=\sum_{g\in H} d(g,y)g$ as in
[T6–T7](tests.md). All these operators have nonnegative
matrices on both regular bases by their projected tensor
realizations at separated outputs. In particular $T_s=A_s$
by [H10](lefschetz.md). A right simple move in either
basis cannot leave the span of the initial double cell.
On the real side this is C-4.8. A strict lower double cell
has smaller $t$ by V1. Thus the condition on $t$ in (Q1)
selects precisely the outputs with the same double cell.
This already settles the highest weight containment. For
real pairs the question is whether an arrow at this degree
can go to a *different* real cell of the same double cell.

## Q2. The common spectral radius

Put
$$
                  B=1+\sum_{s\in S} A_s .
$$
On every complex $H$-module this is positive definite and
self-adjoint in an averaged positive form, since $1+s$
has eigenvalues in $\{0,2\}$. Its usual matrix in our bases
has nonnegative entries. On a cell the arrows of $B$
connect the cell in both directions since the simple
letters generate. Passing to the cell quotient preserves
paths within it. This holds for either right action on
a highest weight right cell, meaning the $c$ action or
the action on its dual basis. Indeed inversion of a simple
letter leaves the letter fixed and duality transposes
the matrix, reversing all the arrows.

Here is the needed matrix fact. In such a cell let $\rho$
be the largest eigenvalue. Then $(B/\rho)^m$ converges to
a nonzero projection $P$ by diagonalization. It is
entrywise nonnegative. A nonzero column is strictly positive,
since a zero entry would force zero at all vertices reaching
that entry by the eigenvector equation. The transpose has
the same property. Therefore every entry of $P$ is strictly
positive. In particular for each index $a$ of the cell
there is a positive $c$ with
$(B^m)_{aa}\ge c\rho^m$ for all sufficiently large $m$.
Pairing with the strictly positive transpose eigenvector
shows that every nonzero nonnegative eigenvector has the
top eigenvalue.

On the highest weight quotient for $D$, the right action is
a sum over the right cells. Indeed a right arrow inside a
double cell stays in a single right cell by the two-sided
order property of U3 and transposition, as in
[E3](edges.md). Left $1+s$ gives nonnegative intertwining
blocks between these matrices. A nonzero such block sends
a strictly positive top eigenvector to a nonzero nonnegative
eigenvector with the same eigenvalue. Consequently the
largest eigenvalue is common to all right cells of $D$
by two-sided connectivity. Denote it by $\rho_D$.
The same diagonal estimates hold for the **full** right
matrix at each such index, because every walk returning
to its initial index stays in the same right cell.
Transposing gives them in the basis $T_y$, dual to $c_y$
for the coefficient pairing in the group algebra. Thus
$$
      T_a B^m=\sum_y n_y(m)T_y,\qquad
      n_y(m)\ge0,\qquad n_a(m)\ge c\rho_D^m
                    \quad(m\text{ sufficiently large}).     \tag{Q3}
$$
The side of multiplication here is literal. Right
multiplication by $B$ is symmetric in the basis of group
elements, so its two matrices in the dual bases are
transposes.

## Q3. The comparison on real cells

Fix a real cell $C$ over $D$ and a member $b$ matching
$c_a$ with $a\in H$. On the quotient $V(C)$ the operator
$T_a$ is nonzero. In fact $T_a c_a\ne0$ by the identity
coefficient in T7. The common matrix test T6 implies
$T_a b\ne0$. Its positive realization at a separated
output is a nonzero submodule $Y\subset F\otimes X$,
where $X=b(\eta)$ is simple. Adjunction gives a surjection
$F^*\otimes Y\to X$. Project to the initial generalized
central character. The regular coordinate formula (C1)
expresses this reverse operator by a group algebra element.
By exactness and additivity there is a simple factor of $Y$
giving a nonzero $b$ coefficient under that operator.
Its label is reached from $b$ and returns to $b$, so it lies
in $C$ and its positive coefficient survives passage to
the quotient. This uses no splitting of $Y$.

By C-4.14, proved independently in
[V4](../casian/tensor.md), every constituent of $V(C)$
occurs in the highest weight double quotient, viewed as a
right module via inversion. The possible eigenvalues of
$B$ there are therefore an upper bound for its maximum
on $V(C)$, in particular the latter is at most $\rho_D$.
For the converse use (Q3) in the ordinary group algebra
representation on $V(C)$. Every $T_y$ still has a
nonnegative matrix, since the cell subquotient selects
the corresponding rows and columns. At any fixed entry
where $T_a$ is positive, $T_a B^m$ has a lower bound by
a positive constant times $\rho_D^m$. Diagonalizing $B$
on this quotient proves that its largest eigenvalue is
at least $\rho_D$. This proves equality.

Take the real basal subquotient for $D$, using C-4.8
both for its two-sided span and for the strict lower span.
In cell order the matrix of $B$ is triangular by blocks.
All diagonal blocks have top eigenvalue $\rho_D$.
Assume there is a nonzero off-diagonal block $U$ from
the block $B_1$ to $B_2$. The corresponding block in
$B^m$ dominates
$$
            \sum_{j=0}^{m-1} B_2^{m-1-j} U B_1^j
$$
entry by entry, since all other walks are nonnegative.
Pair with strictly positive left and right top eigenvectors
of the target and source respectively. The result has a
lower bound by a positive constant times $m\rho_D^{m-1}$.
But $B$ on the entire subquotient is diagonalizable and
has largest eigenvalue $\rho_D$ by triangularity. Every
such pairing is $O(\rho_D^m)$, a contradiction. Every
$A_s$ is itself nonnegative. Thus (Q1) stays in the
given real cell.

## Q4. Independence and connectivity

Let $L'$ be any left cell in $D$, with $z\in L'\cap H$.
For $x$ as in Q1 over $D$ we have the equivalence
$$
 L'\text{ occurs among the labels of }Q_s(x)
                  \quad\Longleftrightarrow\quad
                 T_z T_s x\ne0 .                              \tag{Q4}
$$
Indeed $T_z$ is nonzero on an individual basis member
with label $L'$ by T6–T7 applied to $c_z$. Conversely if
$T_z$ is nonzero on a basis member with label $L''$, T6
and the transpose calculation of T7 imply that $L'$ lies
in the left span of $L''$. For a term of $T_s x$, the
double cell of $L''$ lies in the two-sided span of $D$.
Since it reaches $L'$ it has to be $D$ itself. Within
$D$ a left step cannot change left cell by strict degree
drop for a proper inclusion of left spans (C-3.29). This
gives $L'=L''$ and proves (Q4) since the coefficients
are nonnegative on both sides.

By the two-test calculation of
[V7](../casian/tensor.md), the right side of (Q4)
depends only on the annihilator at the initial regular
point. Recall why this also applies across the two
categories. The first projected tensor is an equivariant
matrix with entries acting through the initial enveloping
algebra. On the possibly generalized output character
lift the next matrix equivariantly and replace it by
the polynomial idempotent on a common exponent of the
central ideal. Sandwich by the first projection and
include the output central projection. The product
acts on the total finite tensor by the same matrix over
the initial enveloping algebra on either input.
Vanishing is membership of all entries in its annihilator.
Taking classes is equivalent to testing the actual
image since its length is finite and coefficients are
nonnegative. Thus replacing a highest weight representative
of $L$ by another one or by any matching real member
gives the same target list. This proves both independence
and (Q2), with the same simple letter $s$ on the two sides.

Finally any two left labels in $D$ are connected by
a directed sequence of left and right simple moves on
the highest weight basis, because simple letters generate
both actions and $D$ is a class of mutual reachability.
The sequence stays in $D$, or it could not return.
Each left step retains the left label. Every change of
label is a right step with nonzero off-diagonal coefficient,
hence is among (Q1). Conversely Q1 never leaves $D$.
For the trivial reflection group take the empty path.
This proves the extension to every product and every
factor without a type restriction.
