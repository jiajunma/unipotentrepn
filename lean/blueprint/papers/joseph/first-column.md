# The first symmetric degree of the cell column

For [Counting v4, Proposition 3.22](https://github.com/jiajunma/unipotentrepn/issues/721),
[the homogeneous block](homogeneous-cell.md) acts on a specified
subrepresentation. We determine its first occurrence under the same
rank and line comparisons. See [L9](lines.md#l9-the-first-matrix-block-on-a-double-cell)
and [the task](https://github.com/jiajunma/unipotentrepn/issues/883).

## B8. A test on another representation

Let $G$ be finite, let $P$ be a complex representation on $V$ and
let $c\in\mathbb C G$ act by $x\mapsto f(x)v$, with $v,f$ nonzero.
Write $S=\mathbb C G v\subset V$. On any complex representation $Q$
annihilated by $c$, every intertwiner $T:S\to Q$ vanishes.

Indeed choose $x$ with $f(x)=1$. Project onto $S$ along an invariant
complement obtained by averaging. Projection commutes with $c$ and
fixes $v$, so the projection $z$ of $x$ satisfies $cz=v$. Equivalently,
use the normalized vector of the rank-one calculation. Thus
$T(v)=T(cz)=cT(z)=0$. Every $y\in S$ is $av$ for some $a\in\mathbb C G$,
so $T(y)=aT(v)=0$. In particular the intertwiner space has dimension
zero. This argument also holds for the zero target.

## B9. The actual degree and the common type

Use the Verma comparison for a label $u$ and let $d$ be its order.
Suppose its group algebra coefficient acts on the degree $d$ Cartan
symmetric power by the nonzero rank-one formula in B8. The Weyl
group is finite and each symmetric power is finite dimensional.
The rank-one theorem gives simplicity of $S$ and dimension one for
the maps from $S$ into degree $d$. For every $e<d$ the same coefficient
acts by zero by B7. Apply B8 with the degree $e$ representation.
These two alternatives give first occurrence at $d$ with multiplicity
one, including $d=0$, when only the equality case arises.

Suppose now that every label of the double cell has such a rank-one
formula **in this fixed power**. Assume proportional rows on internal
left arrows and proportional columns on internal right arrows.
From $u$ to any label in the cell take the internal path from B6.
At each step the rank-one path theorem identifies the two generated
subrepresentations using the corresponding line. Induction, starting
with equality on the empty path, identifies each with $S$ as an actual
subspace. Hence each has the same simplicity and first occurrence.

If the integral subgroup is the whole Weyl group and the order is
strictly larger on every strictly reached label, B7 now identifies
the image of the principal span with all operators on this very $S$
extended by the fixed projection and inclusion. An element of the
span acts by zero there exactly when it acts by zero on $S$.
The rank and line comparisons, strict growth, the proper subgroup
calculation, specialness and the rest of the bimodule are separate
parts of the application.

[Separation in the first degree](degree-separation.md) applies the first block to every supported simple type.
