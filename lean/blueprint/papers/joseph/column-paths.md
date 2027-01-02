# Separating the actual columns and following a cell path

[Counting v4, C-3.22](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[The rank-one criterion](rank-column.md) ·
[Column comparison #879](https://github.com/jiajunma/unipotentrepn/issues/879)

## The sandwich acts in the chosen degree

Let a finite group $H$ act by $P$ on the finite-dimensional complex
space $V$. Write $A=\mathbf C[H]$. Suppose $c,d\in A$ satisfy
$$
          P(c)x=\ell(x)v,\qquad P(d)x=m(x)w
$$
for all $x\in V$, where both vectors and both linear functionals
are nonzero. Put $U_v=Av$, $U_w=Aw$. Neither $P$ nor its extension
to $A$ needs to be faithful.

For $h\in H$ the action of $c[h]d$ is the map
$$
       x\longmapsto m(x)\ell(P(h)w)v .                       \tag{N25}
$$
Indeed apply the three factors in reverse order and use complex
linearity. Thus this operator is nonzero precisely when the middle
coefficient $\ell(P(h)w)$ is nonzero. In the forward direction,
a zero middle coefficient kills the map on every input. In the
other direction take an input with $m(x)=1$, which exists by scaling,
and use $v\ne0$. The [coefficient test](rank-column.md) now gives
$$
     U_v=U_w \quad\Longleftrightarrow\quad
                 P(c[h]d)\ne0\quad\text{for some }h\in H.     \tag{N26}
$$
Nonvanishing of the algebra element alone would not suffice.

## Separating a finite set

Let $R:V\to V$ be equivariant with image contained in $U_v$.
The [scalar map calculation](rank-column.md) applied to its
restriction to $U_w$ gives $Rx=t x$ there. If $t\ne0$ then
$w=t^{-1}Rw$ belongs to $U_v$. Hence $U_w\subseteq U_v$ and
these subrepresentations are equal, since $w\ne0$ and $U_v$
is simple. Consequently if $U_v\ne U_w$ then $R$ is zero
on all of $U_w$. In particular this applies to any equivariant
projection onto $U_v$.

Suppose now that $F$ is a finite set of labels with the same
rank-one hypotheses for each $i$, writing $U_i=Av_i$.
Assume the $U_i$ with $i\in F$ are pairwise distinct.
For $x_i\in U_i$ and $k\in F$ choose an equivariant projection
onto $U_k$ by finite group averaging. Apply the projection to
the sum over $F$. All terms vanish except $x_k$, which is fixed.
Thus if the sum is zero, so is each $x_k$. The empty set yields
no assertion on any index. In particular this test proves directness
when every cross sandwich between different labels acts as zero,
by (N26). Neither orthogonality nor an inner product was used.

## Preservation on a path

Suppose $w=t v$. Then $w\in U_v$ and the same simplicity argument
gives $U_w=U_v$. Suppose instead $m=t\ell$. Apply the coefficient
test for $d$ with itself to get $h$ with $m(P(h)w)\ne0$. Hence
$\ell(P(h)w)\ne0$ and again $U_w=U_v$. The arguments also cover
the reverse orientation by symmetry of equality.

Let $E$ be a relation on labels for which each step preserves the
column line or the row line as above. There is no finiteness
restriction on the whole label set. By induction on a finite
path in the reflexive transitive closure of $E$, the actual
subrepresentation is constant. The empty path gives equality
with itself. Extending a path by one step gives the conclusion
by transitivity. The same nonvanishing test therefore applies
to its two endpoints.

For the signed basal basis of [#721](https://github.com/jiajunma/unipotentrepn/issues/721)
one still needs the rank-one identities in the common first degree
and the preservation of the indicated line for a step in that degree.
The argument does not assert that all nonzero sandwiches are paths.
The geometric comparison and the other bimodule constituents are
also open.

[The first block on the whole representation](path-block.md) applies path constancy and the matrix lift to a two-sided span.
