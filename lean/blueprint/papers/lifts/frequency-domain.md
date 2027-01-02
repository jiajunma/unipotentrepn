# Scaled derivatives on a common invariant domain

[Projection bound](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[Contraction](frequency-contraction.md) ·
[The compact test](../../../CombUnipotent/Unitary/UFTestModel.lean) ·
[Dyadic alternative](../../../CombUnipotent/Unitary/UFAppliedAlternative.lean)

## S8 on translates

Let $U$ be the given unitary action of the full native group $G$
on the Hilbert space $V$. Keep the contractive projection $P$,
height $H\ge1$ with $H(gg')\le H(g)H(g')$ and exponent $\alpha\ge0$.
Write $p$ for the weighted compact test. Let $J:W\to V$ be a
complex linear isometry from an inner product space with isometric
action $T$ such that $JT(g)=U(g)J$. The space $W$ may be incomplete.
For a real basis $a_j$ of the real Lie space let $D_j$ be linear
operators on $W$, and put $L(x)=\|(D_jx)_j\|_\infty$. No operator
on the Hilbert completion is required. The use on a smooth invariant
domain only needs the given norm and this intertwining relation.

Assume $h_n\ge0$, $C_n\ge0$ and
$$
 \|x\|\le C_n p(Jx)+h_n L(x)\qquad(x\in W).
$$
For units $u_n$ set $v_n=Ju_n$ and
$y(n,g,j)=J(h_nD_jT(g)u_n)$.
The norm of the tuple $(h_nD_jx)_j$ is $h_nL(x)$ by homogeneity
of the supremum norm and the real nonnegative scale. If $r\ge0$
bounds the norm of every image $J(h_nD_jx)$, isometry gives the
same coordinate bounds in $W$, hence $h_nL(x)\le r$. This includes
$h_n=0$ and the empty family. Now take $x=T(g)u_n$ in the assumed
inequality. The left side is one and $Jx=U(g)v_n$. Consequently
$$
  1\le C_n p(U(g)v_n)+r
$$
for every such upper bound for the norms of $y(n,g,j)$.

## Transport and the scalar identities

Write $b(g,j,i)$ for the coefficient of $a_i$ in
$\operatorname{Ad}(\pi(g)^{-1})a_j$ using the cover projection $\pi$.
Assume the covariance identity on $W$
$$
 D_j T(g)x=T(g)\sum_i b(g,j,i)D_i x .
$$
Multiplying by $h_n$, use complex linearity of $T(g)$, distribution
over the finite sum and commutation of scalar multiplications.
Apply $J$, its intertwining relation and linearity. Since $T(1)=1$
this gives $y(n,g,j)=U(g)\sum_i b(g,j,i)y(n,1,i)$.
If $h_nD_i u_n-\mathrm i\xi_i u_n\to0$ in $W$, continuity and
linearity of $J$ give the corresponding residual limit for $y(n,1,i)$
and $v_n$. The equation $\|v_n\|=1$ and the limit
$C_np(v_n)\to0$ follow from isometry and the given limit on $Ju_n$.

Assume the $D_i$ are skew symmetric on $W$, $h_n\to0$, and the
shorter word bounds and symmetrized scalar identities on $u_n$
of [the trace argument](frequency-traces.md) hold up to the
dimension of the defining representation. Apply that argument in
$W$ with the same $D_i$ for every $n$. It uses only the inner
product on $W$ and produces the finite trace vanishings for $\xi$.
The preceding transport, estimates and limits in $V$ now fulfill
all hypotheses of [the contraction argument](frequency-contraction.md).
The resulting contradiction rules out these simultaneous witnesses.

In the application one still needs the invariant domain, covariance,
scalar identities, the construction and estimates of the selected
vectors and the original nonzero projection. The positive integrated
pair in [#808](https://github.com/jiajunma/unipotentrepn/issues/808)
is a separate input.

[The first output](frequency-output.md) supplies the units and bounds on one common tail.
