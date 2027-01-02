# From small compact paths to the polynomial projection bound

[Projection estimate #809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[The compact approximation P1](projection.md) ·
[The dyadic bound](frequency-polynomial.md) ·
[The finite dimensional image](../../../CombUnipotent/Unitary/UFCommonApprox.lean)

## S8c. A common neighbourhood from the derivative tuple

Retain the Hilbert space $V$, action $U$, isometric inclusion
$J:W\to V$ and derivatives $D_j$ of S8a. Let $i:K\to G$ be a
homomorphism of the given full compact group to the acting group.
Write $L(x)=\|(D_jx)_j\|_\infty$, with value zero for no directions.
For coefficients $z$ in a specified set of real tuples assume a
path $E(z,t)$ with $E(z,0)=1$. Require
$$
 \frac{d}{dt}U(E(z,t))Jx
   =U(E(z,t))J\left(\sum_j z_j D_j x\right)
$$
for $0\le t\le1$ on the given domain. For each $\varepsilon>0$
assume there is an open neighbourhood $O$ of $1$ in $K$ such that
each $i(k)$ with $k\in O$ equals $E(z,1)$ for an allowed $z$
with $\sum_j |z_j|\le\varepsilon$. This can use exponential paths.
No condition on paths reaching the other components of $K$ is used.

For each $z,x$, take norms in the derivative identity. Unitarity
and isometry reduce the derivative norm to that of the displayed
sum. By the triangle inequality and the coordinate bound in the
finite supremum norm, this is at most $(\sum_j |z_j|)L(x)$.
The mean value inequality for a real segment in $V$ bounds the
norm of the difference at its two endpoints by the same number.
For $R\ge1$ use $\varepsilon=1/(4R)$. If $L(x)\le R\|x\|$, the
bound is $\|x\|/4$. The neighbourhood is independent of $x$.
This also gives the bound for $x=0$. In the discrete case take
the identity path over the identity neighbourhood.

## S8d. The actual compact test

Assume the height has the product bound and $H(i(k))=1$ for all
$k$. Right translation by $i(k)$ cannot increase $H$. Apply this
also at $gi(k)$ with $k^{-1}$ to deduce $H(gi(k))=H(g)$. Keep
finite multiplicities for the restriction of $U$ to $K$ and
a faithful continuous unitary representation of $K$ with a nonempty
finite orthonormal basis. Use the whole compact group and the same
contractive map and exponent as in the original test.

The [common approximation](../../../CombUnipotent/Unitary/UFCommonApprox.lean)
now applies to $J$ over the reals and $L$ at every radius. Its
height identity is the one just proved. The orbit difference
hypothesis is exactly S8c. The resulting finite dimensional
approximations have the same $p$ on the ambient Hilbert space.
They supply the fixed-radius assumption of S8a. Hence S8b gives
one polynomial estimate for all radii, under the other stated
domain, scalar and operator assumptions. This deduction does not
construct the averaging operators, establish nonvanishing of the
projection or integrate the positive pair.

[The differentiated averages](frequency-commutator.md) give the commutator and first expectation estimates on the same tail.
