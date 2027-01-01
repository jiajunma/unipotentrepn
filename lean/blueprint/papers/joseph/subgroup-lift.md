# The subgroup element in the complex group algebra

[Counting v4 (3.19)](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[Matrix lift](https://github.com/jiajunma/unipotentrepn/issues/871) ·
[Generated section](generated-splitting.md) ·
[Projection by a coset sum](coset-projector.md)

Let $H$ be a finite group of order $d$, let $S$ act on a finite
dimensional complex vector space $U$ of dimension $r$ and let $P$
act on a complex vector space $V$. Write $[h]$ for the basis element
of the group algebra at $h$. Define, for $A\in\operatorname{End}(U)$,
$$
 \mathcal L_S(A)=\sum_{h\in H}
       \frac{r}{d}\operatorname{tr}(S(h^{-1})A)[h].
$$
There is exactly one term contributing at a given $h$, so the displayed
scalar is its coefficient. Composition with $S(h^{-1})$ and the trace
are linear in $A$. Thus this lift respects finite sums.

## The average of a rectangular map

For $B:U\to V$ put
$$
 J_{S,P}(B)=\sum_{h\in H}P(h)B S(h^{-1}).
$$
The action on linear maps sends its summand at $h$ to the summand
at $kh$. Left multiplication permutes $H$, so the sum is fixed
by this action. Equivalently $J_{S,P}(B)$ intertwines $S$ and $P$.
For simple inequivalent representations it vanishes. In fact a
nonzero intertwiner would be bijective by simplicity of the source and
target, giving an equivalence.

When $P=S$ is simple the sum is scalar. Conjugation preserves trace, so
its trace is $d\,\operatorname{tr}(B)$. Consequently
$$
 \frac{r}{d}J_{S,S}(B)=\operatorname{tr}(B)\,1_U.
$$
Indeed the scalar is $d\,\operatorname{tr}(B)/r$ by the
[trace calculation](../../../CombUnipotent/JInduction/JProjectDetermine.lean).
Here $d>0$ because $H$ contains its identity. On a nonzero vector space
$r>0$, so cancellation is valid, including $r=1$. On the zero space the
two maps agree because it has only one endomorphism. The calculation
needs no choice of a basis of matrix units.

## Rank one and general endomorphisms

Write $u\varphi$ for the rank-one formula $x\mapsto\varphi(x)u$.
The trace of $(S(h^{-1})u)\varphi$ is $\varphi(S(h^{-1})u)$.
The action of $[h]$ is $P(h)$, hence for any $v\in V$
$$
 P(\mathcal L_S(u\varphi))v
   =\frac{r}{d}\sum_h\varphi(S(h^{-1})u)P(h)v
   =\frac{r}{d}J_{S,P}(v\varphi)u.
$$
In particular on $S$ itself the result is $\varphi(v)u$, and on
a simple representation inequivalent to $S$ it is zero.

Take a basis $b_i$ of $U$ with coordinate functions $\varphi_i$.
The equality $\sum_i\varphi_i(x)b_i=x$ and linearity of $A$ give
$A=\sum_i (A b_i)\varphi_i$. Apply the rank-one formulas and
distribute the lift, the action and evaluation over the sum. Thus
$S(\mathcal L_S(A))=A$, while $P(\mathcal L_S(A))=0$ for every
inequivalent simple $P$.

## The actual multiplicity-one summand

Suppose $S$ is simple and there are intertwiners $f:U\to V$ and
$q:V\to U$ with $qf=1_U$. Suppose every intertwiner from $S$ to $P$
is a scalar multiple of $f$. This follows when $f\ne0$ and the
space of intertwiners has dimension one. No decomposition of $V$
is needed. For each $B:U\to V$, the sum $J_{S,P}(B)$ is such a
multiple, so $fqJ_{S,P}(B)=J_{S,P}(B)$. Moving $q$ through $P(h)$
in each summand gives $qJ_{S,P}(B)=J_{S,S}(qB)$.
For $B=v\varphi$, the right side averages $(qv)\varphi$. By the
rank-one calculation the result of acting with $\mathcal L_S(u\varphi)$
on $v$ is therefore $f(\varphi(qv)u)$. Sum in the same basis to obtain
$$
 P(\mathcal L_S(A))=fAq .
$$

## Both translations

The coefficient of $[x]\mathcal L_S(A)$ at $h$ is the original
coefficient at $x^{-1}h$. Its trace is
$\operatorname{tr}(S(h^{-1})S(x)A)$. The coefficient of
$\mathcal L_S(A)[x]$ at $h$ is the original coefficient at $hx^{-1}$.
Cycle the first factor of
$\operatorname{tr}(S(x)S(h^{-1})A)$ to the end. Equality at every
coefficient proves
$$
 [x]\mathcal L_S(A)=\mathcal L_S(S(x)A),\qquad
 \mathcal L_S(A)[x]=\mathcal L_S(AS(x)).
$$
In particular the right input action on matrices uses $x^{-1}$ if
written as a left action of the second group. Each calculation applies
to the whole finite group. Identifying the paper's geometric copy
and converting between Verma and basal coordinates remain separate.

The [generated column](generated-lift.md) assembles these subgroup elements and gives intrinsic coefficients and the action on the ambient representation.
