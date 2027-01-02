# The two actual basal spans in the group algebra

[Counting v4, Definition 3.20 and (3.19), #881](https://github.com/jiajunma/unipotentrepn/issues/881) ·
[Verma coordinates](verma-translations.md) · [The first block](path-block.md)

## B4. The principal span and its strict subspace

Use the agreed standards, tensor product data and central character
at a weight $\lambda$, with the root and centre comparison and highest
characters. Write $G$ for the Weyl group,
$H$ for the integral subgroup at $\lambda$, $V$ for the coherent
space and $b_v$ for its actual irreducible basis. Take the left
action from the standard basis and the right integral action.
Write $u\to v$ when the coefficient of $b_v$ in the translate of
$b_u$ by some member of either group is nonzero. Write $u\ge v$
for the reflexive transitive closure of these arrows.

For a fixed $u$ the sets
$$
 D_u=\{v:u\ge v\},\qquad
 C_u=\{v:u\ge v,\ v\ge u\},\qquad
 T_u=\{v:u\ge v,\ v\not\ge u\}
$$
are respectively the reachable labels, the actual double cell and
the strictly reachable labels. In particular $u\in C_u$ by the
empty path. The last two sets are disjoint with union the first by
splitting on the existence of a return path. If $v\in T_u$ and
$v\ge w$, concatenate to obtain $u\ge w$. A path back from $w$
to $u$ would concatenate with $v\ge w$ to give $v\ge u$. Thus
$w\in T_u$. This applies in particular to a single arrow on either
side.

Write $V(S)$ for the span of the $b_v$ with $v\in S$. Each of
$V(D_u)$ and $V(T_u)$ is preserved by both actions. For a basis
vector all indices with nonzero coefficient are in the same set
by closure under the corresponding arrow. Extend by linearity.
For the first span this is the existing stability of the principal
span. We also have
$$
                   V(D_u)=V(C_u)\oplus V(T_u).
$$
Indeed the span of a union is the sum of the spans. For a vector
in both summands, any nonzero basis coefficient would have its
index in both sets. All coefficients therefore vanish. The sum here
is a direct sum of vector spaces. No stability of the chosen cell
complement is needed and the proof includes $T_u=\varnothing$.

For the two actual sets the support argument is exactly Mathlib's
`LinearIndependent.disjoint_span_image` applied to the irreducible
basis. The principal stability statements use the first and second
projections of `both_preserve`. Neither projection needs Verma
multiplicities.

## B5. Transport and the subgroup on the right

Let $\Phi:V\to\mathbf C[G]$ be the Verma coordinate map, already
proved bijective by comparing bases. Put $c_v=\Phi b_v$. For
each $S$ its image of $V(S)$ is precisely the span of the $c_v$
with $v\in S$, by mapping a linear span. Applying $\Phi$ to the
direct sum in B4 gives the sum of the two images, and injectivity
preserves disjointness. This identifies the span and strict part
on the same labels.

For either stable space $U=V(D_u)$ or $V(T_u)$ take $a=\Phi x$
with $x\in U$. The left action takes $x$ to a vector in $U$
with image $[g]a$ for each $g\in G$. The action of $h\in H$ on
the right gives $a[h^{-1}]$ in $\Phi U$. Using $h^{-1}$ instead
gives $a[h]$. Now $b a\in\Phi U$ for every $b\in\mathbf C[G]$.
Indeed this holds for each $[g]$ by what we just proved, and
distributivity and scalar multiplication pass it to every finite
linear combination. The same extension on the right gives
$a b\in\Phi U$ for all $b\in\mathbf C[G]$ when $H=G$, since each
$g$ may then be regarded as an element of $H$.

Thus full two-sided stability in the integral case follows for
both the principal and strict parts. For general $\lambda$ the
right action used here is only that of $H$. The rank identities,
comparison of lines on actual arrows and vanishing of strict terms
in the first degree are separate inputs to the matrix argument.

[The first homogeneous block](homogeneous-cell.md) applies this decomposition to the two-sided action in the first degree.
