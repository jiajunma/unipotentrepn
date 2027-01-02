# The same integral column at every label of a double cell

[Counting v4, Proposition 3.22(a)](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[Task #891](https://github.com/jiajunma/unipotentrepn/issues/891) ·
[One label](integral-first.md) ·
[The ambient columns](first-column.md) ·
[The first matrix block](lines.md#l9-the-first-matrix-block-on-a-double-cell)

## B29. The right action stays in a label coset

Write $H=W(\Lambda)$, with inclusion $\iota:H\to W$. Work in the given
space of coherent families with Verma basis $b_x$ and simple basis $s_j$.
Assume the hypotheses of the direct and inverse coefficient formulas.
A right edge $j\to k$ means that for some $h\in H$ the $s_k$ coordinate
of $R(h)s_j$ is nonzero. We show $j^{-1}k\in H$ for every such edge.

First, if the $s_k$ coordinate of $b_y$ is nonzero, then $y^{-1}k\in H$.
Indeed the direct formula at the regular shift identifies this coordinate
with the complex image of the multiplicity. The multiplicity cannot be
zero, so linkage and transfer give the assertion. Conversely for the
other change of basis, the integer coefficient $a(j,x)$ of $b_x$ in
$s_j$ vanishes for $j^{-1}x\notin H$ by Lemma 3.5.

Apply $R(h)$ to the inverse expansion and then take the $s_k$ coordinate.
The result is
$$
 \sum_{x\in W} a(j,x)[s_k]b_{x\iota(h)^{-1}}.
$$
Here $[s_k]$ denotes extraction of the coordinate. The inverse in the
right action is essential. Since the sum is nonzero, at least one
term is nonzero. For that $x$, both $j^{-1}x$ and
$(x\iota(h)^{-1})^{-1}k$ lie in $H$. Multiply the former, $\iota(h)^{-1}$
and the latter in that order. Their product is $j^{-1}k$.
In particular $k^{-1}j$ also belongs to $H$.

## B30. Comparison of the restricted subspaces

Let $D$ be the double cell of $u$. Take any common degree $d$ at which
the specified nonzero rank one formulas hold on $D$. Write $P=P_d$
for the symmetric action on the full Cartan and $Q=P|_H$. For $j\in D$
suppose $P(c_j)x=f_j(x)v_j$ with both factors nonzero. Let
$w_j=P(j^{-1})v_j$ and $S_j=\mathbf C H w_j$ inside $Q$.
By B27 there is an element $z_j\in\mathbf C H$ satisfying
$Q(z_j)x=f_j(x)w_j$, and $w_j\ne0$. This step needs no comparison
between orders of different labels.

On a left edge $j\to k$ inside $D$, assume $f_k=t f_j$ for a scalar $t$.
The equal-row-line criterion for the rank one elements $z_j,z_k$
gives $S_j=S_k$. Explicitly, the column $S_k$ contains a preimage of
$w_k$ under $z_k$ by equivariant projection. Thus $f_k$ and hence
$f_j$ do not vanish identically on $S_k$. Acting by $z_j$ shows that
$w_j$ belongs to $S_k$. Simplicity of $S_k$ gives equality.

On a right edge $j\to k$ inside $D$, assume $v_k=t v_j$ for a scalar $t$.
By B29 take $h\in H$ with $\iota(h)=k^{-1}j$. Then
$$
 w_k=P(k^{-1})(t v_j)=t Q(h)P(j^{-1})v_j=t Q(h)w_j.
$$
This places the nonzero $w_k$ in $S_j$. Simplicity of $S_j$ gives
$S_k=S_j$. In particular the argument for the right edge does not
require the translated vectors to be proportional.

Every $j\in D$ is reachable from $u$ along a path in $D$. Indeed at
an intermediate label the prefix gives reachability from $u$ and
the suffix followed by a return path from $j$ gives the reverse.
Start with equality on the path of length zero and compose the
equalities for the successive edges. Thus $S_u=S_j$ as subspaces
of the very same restricted symmetric power.

## B31. The common first copy

Specialize to $d=m_{\Lambda,u}$. B28 applied just at $u$ gives a
simple restricted column, with first occurrence of multiplicity one
at $d$. By B30 it is the actual column at every label of $D$.
Its inclusion generates $\mathbf C W v_u$. The ambient rank column
comparison also identifies this with $\mathbf C W v_j$ for each
$j\in D$. Both statements concern subspaces, so a change of label
does not require choosing an equivalence. The comparison includes
degree zero, arbitrary central directions and the trivial and full
integral subgroups. For degree zero the lower degree condition is
empty. Nonzero rank one excludes a zero carrier.

The rank and line formulas here are hypotheses. This comparison
alone does not identify the proper-subgroup right quotient, establish
specialness or compute the full bimodule.
