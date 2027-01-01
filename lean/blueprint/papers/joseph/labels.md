# The signed bijection on resolution labels

[Counting v4 §3.6](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[E8](exceptional.md#e8-the-unique-dual-cell) ·
[Transport](transport.md) · [Right constituents](constituents.md) ·
[Resolution labels](https://github.com/jiajunma/unipotentrepn/issues/861)

Use the same identification $e:W\to W'$ with simple bijection
$f:B\to B'$ as in the regular comparison. Both groups are finite.
Let $S,T$ be resolutions, indexed by $L,L'$, of the two regular
characters. Write $X_l,Y_k$ for their simple representations.
No map between these two label sets is given.

## Construction

First take any complex multiplicative character $\chi$ of $W$.
For a finite-dimensional representation $X$ on $V$ define
$A(X)$ on $V$ by pulling the twist $\chi\otimes X$ along $e^{-1}$.
Its character at $e(g)$ is $\chi(g)\chi_X(g)$. The product of
this value with the value at $e(g)^{-1}$ is the corresponding product
for $X$, since $\chi(g)\chi(g^{-1})=1$. In particular there is no
assumption here that $\chi$ takes real values.
The [averaging formula](../../../CombUnipotent/Specht/CoindCosets.lean)
on both groups and reindexing by $e$ identify the dimensions of the
two endomorphism spaces. For simple $X$ the latter dimension is one.
The [converse over the complex numbers](../../../CombUnipotent/Specht/BiSimple.lean)
makes $A(X)$ simple. The dimensions are finite since the underlying
carrier is unchanged.

Apply [exhaustion and uniqueness](../../../CombUnipotent/Continuation/Exhaustion.lean)
for $T$ to $A(X_l)$. This gives exactly one label $\sigma l$ with
$\chi_{Y_{\sigma l}}(e(g))=\chi(g)\chi_{X_l}(g)$ for all $g$.
Indeed equality on this image is equality of characters by surjectivity,
and distinct resolution indices have distinct characters.

Now take $\chi=\epsilon$ equal to length sign and make the reverse
construction with $e^{-1}$ and $\epsilon'$ on $W'$. At $g$ the twice
transported character is the original character multiplied by
$\epsilon'(e(g))\epsilon(g)=1$, by the length comparison and the sign
square identity. Thus the reverse map is a left inverse by distinctness
in $S$. Applying the same argument to the inverse identification gives
a right inverse by distinctness in $T$. This gives an equivalence of
the two whole sets of labels. On the same system with identity
identification it gives an involution. This construction neither
chooses special representatives nor assumes that sign preserves them.

## Multiplicities and order

For an index $o$ let $m_o(l)$ be the multiplicity of $X_l$ in the
right component at $o$ for the signed regular basis, and use primes
for the target data. For $b$ the longest element, put $d(o)=e(bo)$.
By the regular comparison $m'_{d(o)}(\sigma l)$ is the multiplicity
at $bo$ of the pullback of $Y_{\sigma l}$. Its character is that of
$\epsilon\otimes X_l$ by construction. The averaging formula for
the intertwiner space depends only on this character. The H11 sign
calculation therefore gives
$$
m'_{d(o)}(\sigma l)=m_o(l).
$$
This equality has the resolution convention of the paper, since
the resolution multiplicity is the dimension of this same
intertwiner space. In particular nonzero multiplicity is equivalent
on the two sides. Restrict the label equivalence to the two subtypes
defined by these occurrences. Its inverse is defined on every
occurring target label because each has a preimage and that
preimage has the same positive multiplicity. This gives a bijection
on the entire family of right constituents at the two indices.

For the preorder witnessed by two occurrences and two-sided
reachability, use a witness $i,j$ for $l,m$. The multiplicity
identities and the reversal of reachability give the witness
$d(j),d(i)$ for $\sigma m,\sigma l$. Conversely, write the two
target witnesses as $d(j),d(i)$ using $d^{-1}(x')=b e^{-1}(x')$.
The two equalities give the original occurrences and the converse
of order reversal gives $i$ reaching $j$. Hence any orders read in
this convention on the resolution labels satisfy the corresponding
equivalence. Reversing the reading convention on both sides gives
the opposite equivalence by interchanging $l,m$.

Only the regular component order has been identified here.
Transferring it to the geometric cells and to the ambient groups
requires the comparisons in H10 and L9. The treatment of
the special member and its descent collection still requires
the separation argument of E8. The finite argument imposes no
restriction on the factors, the rank or the occurrence of
exceptional types.
