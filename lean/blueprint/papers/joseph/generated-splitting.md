# The section on the actual generated summand

[Counting v4, (3.19)](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[Splitting task](https://github.com/jiajunma/unipotentrepn/issues/870) ·
[The section](split-block.md) · [Both actions](block-transport.md) ·
[Tensor image](tensor-image.md)

Take finite groups $H,G$, a homomorphism $\varphi:H\to G$ and
an equivalence $e:C\times H\to G$ with
$e(c,h)=e(c,1)\varphi(h)$. Write $d_c=e(c,1)$ and $N=|C|$.
Let $A$ on $U$ be a simple complex $H$-module and $P$ on $V$
a complex $G$-module, both finite dimensional. Fix a nonzero
$H$-map $f:U\to V$ into the restriction. Put
$Z=\langle G f(U)\rangle\subseteq V$ and denote its action by $S$.

## A split pair on the span

Let $i:Z\to V$ be the actual inclusion. By the containment test for
postcomposition, $Z\subseteq Z$ gives an $H$-map $a:U\to Z$ with
$i a=f$. Evaluating gives $(a u)_{\rm amb}=f(u)$. Since $U$ is
simple and $f$ is nonzero, $f$ is injective. By finite group
semisimplicity over the complex numbers, the previously constructed
equivariant retraction $q_0:V\to U$ satisfies $q_0 f=1_U$.
Restrict $i$ to $H$ and put $q=q_0 i$. Then $q a=q_0 f=1_U$ by
evaluation at every $u$. This produces both maps on the actual space
$Z$, without selecting an ambient decomposition.

The source has positive dimension $r$. Indeed if $U$ were a
subsingleton, every vector would be zero and so would every value
of the linear map $f$, contrary to the hypothesis. In finite dimension
nontriviality is equivalent to positivity of the dimension.

## The normalized section

Now impose $\dim_{\mathbb C}\operatorname{Hom}_H(U,V)=1$. The
[generated constituent](https://github.com/jiajunma/unipotentrepn/issues/867)
theorem gives simplicity of $S$. Put $m=\dim Z$. The above maps
give the hypotheses for the linear splitting on this very $S$.
Thus the two maps on $B=(B_c)_c\in\prod_c\operatorname{End}U$
and $T\in\operatorname{Hom}(U,Z)$ are
$$
 E(B)=\sum_c S(d_c)aB_c,\qquad
 J(T)_c=\frac{m}{Nr}\,q S(d_c^{-1})T .
$$
The section theorem gives $EJ(T)=T$ for every $T$. The complementary
summands are $\operatorname{im}J$ and $\ker E$, and the nullity is
$Nr^2-rm$. This includes the identity inclusion and the trivial
subgroup. Neither proof divides by a difference of dimensions.

For the transported action on the family and
$(g,h)T=S(g)TA(h^{-1})$, the two intertwining identities follow
by applying the transport results to the same $a$ and $q$.
Consequently $JE$ commutes with both actions and the kernel is stable.
Under $d_c\mapsto d_c\varphi(w_c)$ replace $B_c$ by
$A(w_c^{-1})B_c$. Evaluation stays fixed and the output of the
section transforms by precisely this change of coordinates.
The target is the bilinear dual tensor model from the tensor image
comparison. No Hermitian identification or geometric realization of
the kernel has been used.

The [subgroup element](subgroup-lift.md) realizes any matrix on a simple type. Its action on the entire ambient representation at multiplicity one uses the inclusion and a retraction.
