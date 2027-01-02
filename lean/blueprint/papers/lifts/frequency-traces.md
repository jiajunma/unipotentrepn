# Symmetrized trace words in the frequency limit

[The polynomial bound, #809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[Ordered expectations](frequency-words.md)

## Labeled products

Fix finite sets $I,K$ and a family of complex $K$-by-$K$ matrices
$B_i$ indexed by $I$. For $a:\{0,\ldots,r-1\}\to I$ let $w(a)$
be the list of its entries in that order and let $B[a]$ be their
matrix product in the same order. For real numbers $\xi_i$ put
$A_\xi=\sum_i\xi_i B_i$, using complex scalar multiplication.
Then
$$
 \operatorname{tr}(A_\xi^r)=
 \sum_a\operatorname{tr}(B[a])\prod_{j<r}\xi_{a(j)}.
$$
In fact for an arbitrary family $C_i$ the $r$th power of its sum
is the sum of the ordered products $C[a]$. For $r=0$ the unique
empty list gives the identity. At the successor step split off
the first entry. The bijection from a first entry and a shorter
function to the full function uses cons, and multiplication of
the two sums gives exactly these terms. For $C_i=\xi_i B_i$,
induction on the list moves scalars out of the product without
exchanging any two matrices. Apply linearity of the trace.

## Averaging the differential operators

Write $s_r$ for the order of the permutation group on $r$ letters.
It is positive since it counts the identity. For each $a$ and
permutation $\sigma$ take the differential word with ordered
letters $w(a\circ\sigma)$ and coefficient
$\operatorname{tr}(B[a])/s_r$. The trace in this coefficient uses
the **original** order. The scalar product along the reordered
list is unchanged by commutativity of complex scalars. Each list
has length $r$. Thus in the top symbol the sum over $\sigma$
cancels the denominator exactly, including repeated letters.
Summing over $a$ gives the trace above.

## The finite list of vanishing traces

Let $r>0$. Assume the skew and unit vector conditions of the
ordered expectation result, a real scale tending to zero, the
corresponding approximate eigenvector limits and bounded scaled
words of lengths strictly less than $r$. Suppose the indicated
symmetrized differential word sum acts on each selected vector
by one fixed scalar. Apply the top symbol theorem to the finite
product of the two index sets. The preceding calculation gives
$\operatorname{tr}(A_\xi^r)=0$. For all positive degrees through
$|K|$ it suffices to assume bounds for lengths strictly below
$|K|$, since length less than $r$ implies this condition. For
$K$ empty there are no positive degrees to test.

For the matrix application, $B_i$ must be the matrices dual to
the chosen real basis for the real trace form. Their existence
and the scalar identities on the specified common space are
separate inputs. The trace equations alone here make no assertion
about the group orbit or the integrated pairing.

[The matrix comparison](frequency-contraction.md) uses the trace dual of the actual real basis.
