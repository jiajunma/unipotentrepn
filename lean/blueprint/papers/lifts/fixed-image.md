# A finite-dimensional test image at fixed radius

[Before (UF3)](compact-test.md) ·
[Dyadic reduction](dyadic-test.md) ·
[Projection estimate](https://github.com/jiajunma/unipotentrepn/issues/809)

Let $W,V$ be real normed spaces with a linear isometry $j:W\to V$.
In the intended application $W$ consists of smooth vectors with
the ambient norm and $j$ is inclusion. Let $p$ on $V$ be nonnegative,
positively homogeneous, continuous and zero only at zero. The norm
laws of the weighted compact test imply continuity because
$|p(u)-p(v)|\le\|u-v\|$, by applying the triangle inequality in
both directions and the upper bound by the Hilbert norm. For the
complex test, homogeneity for positive real scalars follows by the
canonical scalar restriction.

For every finite-dimensional subspace $E$ there exists $A>0$ with
$\|v\|\le A p(v)$ on $E$. Indeed on the unit sphere of $E$ the
continuous function $p$ has a minimum if the sphere is nonempty,
since finite-dimensional real normed spaces are proper. At a point
of norm one this minimum is positive. When the sphere is empty use
one as a positive lower bound, which is vacuous. In both cases any
nonzero $v$ of $E$ scales to a point of the unit sphere by multiplying
by $\|v\|^{-1}$. Use homogeneity and rearrange the resulting inequality.
Taking the reciprocal of the positive lower bound gives $A$, and
the estimate at zero holds by nonnegativity.

Fix $L:W\to\mathbb R$ and $R\ge 1$. Suppose $B:W\to V$ takes values
in this same $E$ for all $w$ with $L(w)\le R\|w\|$. Suppose there
that $\|Bw-jw\|\le\|w\|/2$ and $p(Bw)\le p(jw)$. Then
$$
 \|w\|\le2\|Bw\|\le 2A p(Bw)\le 2A p(jw).
$$
For the first inequality use the triangle inequality on
$jw=Bw-(Bw-jw)$ and the isometry. The argument includes $E=0$,
since the initial inequality then forces $w=0$. If these hypotheses
hold separately for every radius, the fixed-radius premise in the
dyadic reduction holds. If $L$ vanishes, the bound at radius one
already gives a uniform bound at every radius, with exponent zero.
Constructing the operators with one finite-dimensional image per
radius and excluding the bad sequence are further steps.

The [weighted projection application](applied-test.md) specializes this
criterion and the dyadic alternative to the given unitary action.
