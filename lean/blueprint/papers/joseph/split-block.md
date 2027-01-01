# The linear splitting of the induced matrix block

[Counting v4 (3.19)](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[The sum over cosets](coset-projector.md) ·
[The tensor subspace](tensor-image.md) ·
[The splitting task](https://github.com/jiajunma/unipotentrepn/issues/870)

Use the coordinates and the equivariant split embedding of the
[projection formula](coset-projector.md). Let $N=|C|$, $r=\dim U$ and
$m=\dim Z$, with $r>0$. The coset set is nonempty since the inverse
coordinates of the group identity supply an element. The split relation
$qa=1_U$ makes $a$ injective. Hence $0<r\le m$. Thus $Nr$ and $m$ are
nonzero in $\mathbb C$. This last argument uses only the splitting
and the given positive dimension of the input.

On $W=\prod_{c\in C}\operatorname{End}_{\mathbb C}(U)$ and
$D=\operatorname{Hom}_{\mathbb C}(U,Z)$ put
$$
  E(B)=\sum_{c\in C} S(d_c)aB_c,\qquad
  J_s(T)_c=s q S(d_c^{-1}) T.
$$
Evaluation, composition on the left, scalar multiplication and
finite summation are linear. In particular both maps are linear.
Evaluating at $u\in U$ gives
$$
 E(J_s(T))u=\sum_c S(d_c)a(s q S(d_c^{-1})T u)
     = s\left(\sum_c S(d_c) a q S(d_c^{-1})\right)T u.
$$
The second equality uses linearity of $a,S(d_c)$, distribution of
multiplication by $s$ over the sum and the conjugation action on
endomorphisms. The operator in parentheses is $(Nr/m)1_Z$ by the
coset identity. For $s=m/(Nr)$ cancellation gives $E J_s(T)=T$.
This argument uses all compatible coset coordinates, including one coset.

Write $J=J_s$ at this scalar. The identity gives surjectivity of $E$
and injectivity of $J$. The composite $J E$ is idempotent since
$J E J E=J E$. Every $B$ is the sum of $J(E(B))$ and $B-J(E(B))$.
The first term belongs to the range of $J$ and the second lies in
the kernel of $E$. If $J(T)$ is in the kernel, applying $E$ gives
$T=0$, so the intersection is zero. Thus the two subspaces are
complementary. The dimensions of $W$ and $D$ are $N r^2$ and $r m$
by the dimension formulas for finite products and linear maps.
Rank and nullity give $rm+\dim\ker E=Nr^2$, hence also
$\dim\ker E=Nr^2-rm$. In particular the subtraction is exact in
the natural numbers. For $r=0$, independently of this normalization
both $W$ and $D$ are zero. The equivariance, choice of coordinates
and geometric interpretation require separate comparisons.

Both [group actions](block-transport.md) respect the splitting. The [generated summand](generated-splitting.md) needs a nonzero simple type of multiplicity one and compatible coset coordinates.
