# The compact test and the quarter bound for actual averages

[Projection estimate #809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[The test and the small support in S3 and S4](one-frequency.md) ·
[The path estimate](frequency-compact-path.md) ·
[The commutator criterion](frequency-commutator.md)

## S4c. Integrate on the Hilbert space

Let $U$ be the given unitary action of $G$ on the complex Hilbert
space $V$, let $J:W\to V$ be the linear isometry from the common
invariant domain and write
$$
 p(v)=\sup_{g\in G} H(g)^{-\alpha}\|P U(g)v\|.
$$
Assume $H\ge 1$ is submultiplicative, $\alpha\ge0$ and $P$ is a
linear contraction. Keep the full group. On a measure space
$(Z,\mu)$ use a complex integrable function $f$ and a map $b:Z\to G$.
For the vector in question suppose
$$
 J y=\int f(t) U(b(t))J x\,d\mu(t)
$$
with Bochner integrable integrand in $V$. No completeness of $W$
is needed. Assume $\int |f|\le M$, and $H(b(t))^\alpha\le C$
wherever $f(t)\ne0$, with $C\ge0$.

For a vector function $F$ bounded in norm by $|f(t)|D$, the norm
of its integral is at most $(\int |f|)D$ by the Bochner norm
inequality and integration of a constant multiple. Here $D$ is
nonnegative. Applied with $D=\|Jx\|$ this gives
$\|y\|\le M\|x\|$ by unitarity and the isometry.

For fixed $g$ use the continuous complex linear map
$L_g=H(g)^{-\alpha} P U(g)$. Its value at $v$ has norm equal to the
$g$ term in the definition of $p$, since the weight is positive.
That term is at most $p(v)$, and
$p(U(b(t))v)\le H(b(t))^\alpha p(v)$ by the height inequality.
Move $L_g$ inside the integral. At every nonzero coefficient the
new integrand has norm at most $|f(t)| C p(Jx)$. At zero the same
bound holds by vanishing. Thus $\|L_g Jy\|\le M C p(Jx)$ uniformly
in $g$. Take the supremum to obtain $p(Jy)\le M C p(Jx)$.
This proof uses no continuity of the seminorm on a completion of $W$.

## S4d. The radius of the first test

For the first test suppose $\int f=1$ and $\int |f|\le1$. If
$\|U(b(t))Jx-Jx\|\le1/4$ on the nonzero set of $f$, subtract
$\int f(t)Jx\,d\mu(t)=Jx$ from the formula in S4c. The constant
vector integrand is integrable since $f$ is integrable. The difference
has norm at most $|f(t)|/4$ pointwise, including the zero set.
Integrating and using the isometry gives $\|y-x\|\le1/4$.

At the scale $h=2^{-n}$, use a path $q(t,s)$ from the identity to
$b(t)=q(t,1)$ for each $t$ with nonzero first coefficient. Suppose
the derivative of $U(q(t,s))Jx$ on $0\le s\le1$ is
$$
 U(q(t,s))J\Bigl(\sum_i z_i(t)D_i x\Bigr),\qquad
 \sum_i |z_i(t)|\le h/8 .
$$
These are the velocities $h t_i$ on the support specified in S4.
By the path bound the displacement is at most
$(h/8)\|(D_i x)_i\|$, hence at most $1/4$ for
$h\|(D_i x)_i\|\le2$. The zero-dimensional case also satisfies the
estimate because the empty sum vanishes.

For a common dyadic tail, impose the Bochner formulas for the
given operators at all indices, the same $M,C$ and the first test
and path conditions at each scale. This gives exactly the uniform
norm bound, the compact test bound with constant $M C$ and the
quarter bound in S4b. Insert these three conclusions into S4b,
retaining symmetry, the differentiated and mixed estimates and
the other hypotheses of the projection criterion. The realization
of these integrals in the common domain, construction of the tests
and their differential identities, nonzero projection and integrated
positive pair are still separate claims.

[Normalization and transfer](frequency-defining-height.md) allow the original matrix height and a single compact set of relevant endpoints.
