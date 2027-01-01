# Coset coordinates and the ambient cell spans

[Counting v4 §3.6](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[L9](lines.md#l9-the-first-matrix-block-on-a-double-cell) ·
[Integral cells](../../../../sheaf/dag/nodes/JosephIntegralCells.json) ·
[Ambient basis](https://github.com/jiajunma/unipotentrepn/issues/865)

Let $\varphi:H\to G$ be an injective map of finite groups. The
integral group is $H$ and the ambient group is $G$. Use the space
of complex functions in each regular representation. On the larger
space restrict the second factor along $\varphi$. Thus the product
action is
$$
 R(g,h)v(x)=v(g^{-1}x\varphi(h)).
$$
In particular the second factor acts on the right of the argument.
Its action on delta vectors uses the inverse.

## Cosets and coordinates

Let $C$ index a system of representatives. The required data consist
of a bijection $e:C\times H\to G$ satisfying
$e(c,u)=r_c\varphi(u)$ with $r_c=e(c,1)$. Such data always exist.
Take the left coset space $G/\varphi(H)$, choose a representative
$r_c$ of each coset and send $(c,u)$ to $r_c\varphi(u)$.
Taking the coset of the image recovers $c$. Cancellation of $r_c$
and injectivity of $\varphi$ recover $u$. For surjectivity take
$c$ the class of $x$ and use $r_c^{-1}x\in\varphi(H)$.
There is no normality condition. In what follows we use any such
bijection, including ones specified by the application.

Fix a basis $(d_i)_{i\in H}$ of the functions on $H$. Identify
functions on $G$ with families of functions on $H$ by the slices
$v_c(u)=v(e(c,u))$. Apply the coordinate isomorphism of $d$ to
every slice and uncurry the resulting family of functions. The
composite is linear and invertible, since each of the reindexing,
currying, pointwise coordinate and uncurrying maps is a linear
equivalence. Use its inverse on the coordinate basis to define
$D_{c,i}$. By construction
$$
 (v)_{D,(a,j)}=(v_a)_{d,j},\qquad
 (D_{c,i})_a=\begin{cases}d_i&a=c,\\0&a\ne c.\end{cases}
$$
For the second formula take every $d$-coordinate of both sides
and use the Kronecker entries in the first formula. This is
exactly translation of one copy of $d$ by each $r_c$.

## The matrix entries

For a given ambient element $g$ and target coset $a$ write
$g^{-1}r_a=e(c_0,k)$, which gives unique $c_0,k$. Then
$$
 g^{-1}e(a,x)\varphi(h)=e(c_0,kxh).
$$
Thus the $a$-slice of $R(g,h)v$ is $R_H(k^{-1},h)v_{c_0}$
with the two regular actions of $H$. On the basis vector $D_{c,i}$
the coefficient at $(a,j)$ vanishes if $c_0\ne c$ and otherwise
equals the coefficient of $d_j$ in $R_H(k^{-1},h)d_i$.

Conversely, for two fixed copies $c,a$ and any $(p,h)$ take
$g=r_a\varphi(p)r_c^{-1}$. Then $g^{-1}r_a=e(c,p^{-1})$.
This realizes the coefficient of $R_H(p,h)$ from $i$ to $j$
between the specified copies. Taking $h=1$ gives the analogous
assertions for the left action alone.

## Paths, cells and principal spans

For either the product or the left action, an edge between
$(c,i)$ and $(a,j)$ exists exactly when there is an edge
from $i$ to $j$ inside $H$. In the forward direction use the
nonzero matrix entry to rule out $c_0\ne c$. In the reverse
direction use the specified $g$ above. A path projects to a
path by induction. To lift, first work in a fixed copy and
lift each edge there. To end in any requested copy, append
the lift of the integral identity edge at $j$. This edge
exists since the coefficient is one. In particular the lift
works when the original path is empty.

Taking paths in both directions identifies each left cell
with the product of $C$ and its integral left cell. For two
factors, first use the mixed-path equivalence on both groups.
It follows that the double cell of $(c,i)$ consists of all
$(a,j)$ with $j$ in the integral double cell of $i$.

For a principal span use all reachable indices as the basis
of the span. A function belongs precisely when each nonzero
coordinate has such an index. The formula for the coordinates
and the path equivalence give the criterion that every slice
belong to the integral principal span. Conversely if every
slice satisfies the criterion then every nonzero coordinate
has an allowed index. The slices can be prescribed independently
by the inverse bijection, so the span is the full direct sum
of the indicated copies. This proves the assertions for both
principal left spans and principal product spans.

This calculation is internal to the translated regular bases.
Matching them with the coherent bases and their weight lines
requires the separate geometric steps of L9.
