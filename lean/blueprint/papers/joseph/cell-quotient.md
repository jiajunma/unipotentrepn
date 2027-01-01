# The double cell quotient and its right character

[Counting v4 §3.6](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[H11](lefschetz.md#h11-the-sign-and-the-order) ·
[The two bases](double-cells.md) ·
[Quotient task](https://github.com/jiajunma/unipotentrepn/issues/857)

## The component of a based action

Let $\pi$ act on a complex vector space with finite basis $(d_i)_{i\in I}$.
Write $a(g,i,j)$ for the coefficient at $j$ of $\pi(g)d_i$. Draw an
edge $i\to j$ if this is nonzero for some $g$. Fix $o\in I$, let $P$
consist of vertices reachable from $o$ and let $D$ consist of vertices
in $P$ from which $o$ is reachable. Zero steps are allowed, so $o\in D$.

For $j,k\in D$ and $i\in I$,
$$
      a(h,j,i)\,a(g,i,k)\ne0 \quad\Longrightarrow\quad i\in D .
$$
Indeed the first factor extends a path from $o$ to $j$, and the second
prepends an edge to a path from $k$ to $o$. The same argument shows
that an edge starting in $P$ stays in $P$ and an edge starting in
$P\setminus D$ cannot end in $D$.

On $\mathbf C^D$ define $A(g)$ by sending the unit vector at $j$ to
the function $k\mapsto a(g,j,k)$. It preserves the identity since a
basis vector has Kronecker coefficients and inclusion is injective.
Expansion in the two bases gives
$$
 (A(g) A(h)e_j)(k)
   = \sum_{i\in D} a(h,j,i)a(g,i,k)
   = \sum_{i\in I} a(h,j,i)a(g,i,k)
   = a(gh,j,k).
$$
The path argument kills every omitted term. Equality on all coordinates
of all unit vectors proves the group law. The inclusion of $D$ with
origin $o$ supplies a [slice](../../../CombUnipotent/Cartans/RealParameterSlice.lean)
for the generating map given by the identity of the group. Its range is
the component and its entries agree by construction. The existing
[surjectivity theorem](../../../CombUnipotent/Cartans/RealParameterSliceQuotient.lean)
applies since the range of the identity generates the whole group.
The projection of the principal span onto this representation is exactly
restriction of coordinates by the extraction formula. It kills the span
on $P\setminus D$, and expansion of a vector supported in $P$ with zero
coordinates on $D$ shows that this is its full kernel. Thus only the
component contributes to the trace. This includes singleton components.

## Right character in the two regular bases

Take $\pi$ to be the product action on $\mathbf C^W$. Reachability
for $\pi$ is precisely the combined reachability for the two factors,
by the mixed action lemma. Hence $D$ is the double cell. For a basis
$d$ write $\chi_{d,o}$ for the character of the restriction of $A$ to
the second factor. The trace in the unit vector basis is
$$
 \chi_{d,o}(g)=\sum_{i\in D} a((1,g),i,i)
   =\sum_{i\in W} [i\in D]a((1,g),i,i).
$$
Here the brackets mean that the summand is zero outside the indicated set.

For the signed dual basis $c$ and the specialized canonical basis $T$,
inverse transpose gives
$a_c(p,i,j)=a_T(p^{-1},j,i)$. The inverse is a bijection on the product
group. Thus every edge for $c$ is a reversed edge for $T$, and conversely.
Reversing a path starts at the old endpoint, with the old last edge first.
The two components through $o$ have the same set of indices. On the diagonal
use $p=(1,g)$ and sum to obtain $\chi_{c,o}(g)=\chi_{T,o}(g^{-1})$.

The signed change of basis gives a second diagonal identity
$$
      a_c((1,g),i,i)=e(g)a_T((1,g),bi,bi).
$$
Indeed $e(i)^2=e(1)=1$ and conjugating the first factor fixes one.
Translation by $b$ is a bijection of $W$ and carries the $c$ component
through $bo$ to the $c$ component through $o$ by order reversal and
$b^2=1$. Change the summation variable and use equality of the $c$ and
$T$ components through $o$. This proves
$$
        \chi_{c,bo}(g)=e(g)\chi_{T,o}(g)=e(g)\chi_{c,o}(g^{-1}).
$$
This argument uses the full product action to define the component and
only then restricts to the right factor. Replacing the inverse and
comparing the resulting constituent multiplicities require further steps.
