# The weighted compact test before (UF3)

[Written argument](../../src/chapters/written_givenform.tex) ·
[PositiveFrequencyBound](../../../../sheaf/dag/nodes/PositiveFrequencyBound.json) ·
[Compact projection estimate](https://github.com/jiajunma/unipotentrepn/issues/809)

Work in an already given complex Hilbert space $V$ with a unitary
group action $U$. Let $P$ be a nonzero compact isotype projection.
We only need that $P$ is continuous linear, nonzero and contractive.
Use a height $H$ with $H(g)\ge1$, $H(g^{-1})=H(g)$ and
$H(gh)\le H(g)H(h)$. Fix a real $a\ge0$ and set
$$
 t_g(v)=H(g)^{-a}\|P(U(g)v)\|,\qquad p(v)=\sup_g t_g(v).
$$

The height weight is strictly positive and at most one. Indeed
$H(g)^a\ge1$ and the weight is its reciprocal. Each $t_g(v)$ is
nonnegative and at most $\|v\|$ by contractivity and unitarity.
Thus the supremum exists in the reals, its defining set being
bounded and nonempty even for the trivial group. One has
$0\le t_g(v)\le p(v)\le\|v\|$. The triangle inequality holds
termwise and hence for $p$ by bounding each term with the sum of
the two suprema. For $z\in\mathbf C$, linearity gives
$t_g(zv)=\|z\|t_g(v)$. Taking suprema commutes with this nonnegative
scalar, including $z=0$, so $p(zv)=\|z\|p(v)$.

For $g,h\in G$ we have $H(gh)\le H(g)H(h)$, whence
$H(gh)^a\le H(g)^aH(h)^a$. Divide by both positive powers
$H(g)^a$ and $H(gh)^a$. This gives
$H(g)^{-a}\le H(h)^aH(gh)^{-a}$. Use $U(g)U(h)=U(gh)$ to get
$t_g(U(h)v)\le H(h)^a t_{gh}(v)$. Since the multiplier is
nonnegative, the right hand side is at most $H(h)^a p(v)$.
Take the supremum in $g$. For height one this gives a contraction,
and applying the same estimate to $h^{-1}$ gives equality.

Let $N$ be the intersection of all the kernels of $P U(g)$. Each
is the kernel of a continuous linear operator, so $N$ is a closed
complex subspace. If $v\in N$ then $P U(g) U(h)v=P U(gh)v=0$
at every index, proving invariance. If $p(v)=0$ each nonnegative
term is zero. The weights are strictly positive, so $P U(g)v=0$
for every $g$. Conversely if $v\in N$ each term is zero, so its
supremum is zero. The space $N$ is proper because at $g=1$ the
operator is $P\ne0$. If $U$ is irreducible for closed invariant
subspaces, $N$ must be zero. This proves separation and hence
the norm assertion for $p$. No smoothness of $v$ was needed.

The construction uses neither a new integration theorem nor the
polynomial bound. For the intended application the unitary action
must still be obtained from
[#808](https://github.com/jiajunma/unipotentrepn/issues/808).
The derivative estimate and the frequency argument in (UF3)–(UF7)
remain necessary for the full conclusion of #809.

Given fixed-radius bounds, the [dyadic reduction](dyadic-test.md)
gives either the polynomial estimate or the normalized witnesses
and the all-vector estimate needed in the limiting argument.

For a fixed radius, [one finite-dimensional image](fixed-image.md)
suffices if it approximates the eligible vectors within half
their norm and does not increase the test.
