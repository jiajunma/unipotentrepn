# Use the chosen slice in normalized induction

[JAMS Proposition 9.5](https://doi.org/10.1090/jams/1082) ·
[The compact factors](full-factors.md) ·
[Fibrewise averaging](fibre-averaging.md) ·
[Normalized induction](https://github.com/jiajunma/unipotentrepn/issues/689)

Use the project's [orbit model](../../../CombUnipotent/Analysis/OpenCellCompactOrbitModel.lean)
with subgroups $Q,K\subset G$, flag $p$, positive multiplier $\delta$
and compact measure $\mu$. The existing
[Haar construction](../../../CombUnipotent/Analysis/OpenCellCompactIwasawaChange.lean)
produces this model when supplied with its flag and modulus data.
It gives some lift for each $g$. We need a particular compact
factor for differentiation. We prove that factor has the required
Jacobian on the whole group, keeping the freedom to use a smooth slice.

Use a measurable group homomorphism $j:H\to K$ whose range is exactly
$K\cap Q$, and the measurability and invariant measures of the
[fibre integral](fibre-averaging.md). In particular $\nu$ on $H$
is a left invariant probability and $\mu$ on $K$ is s-finite and
left invariant. Let $T:K\to K$ be measurable, with
$$
 p(T(k))=p(kg),\qquad T(j(h)k)=j(h)T(k).
$$
For the weight $w(k)=\delta(kg)$ we have
$w(j(h)k)=\delta(j(h))\delta(kg)=w(k)$ by the subgroup criterion
and the value one on $K$. For two lifts $T,B$ giving this flag,
the fibre equation says $T(k)B(k)^{-1}\in K\cap Q=j(H)$.
The orbit model gives a measurable $B$ and a positive measurable
density equal to $w$ everywhere. The map $B$ carries that density
times $\mu$ to $\mu$. Apply fibrewise averaging, using the same
density on $T$, to prove $T_*(w\mu)=\mu$. This gives a
[change of variables](../../../CombUnipotent/Analysis/Cutoff.lean)
for $T$ with its actual weight. In particular $T$ pulls null sets
back to null sets. The
[real integral identity](../../../CombUnipotent/Theory/InducedUnitaryFactorization.lean)
then gives $\int w(k)f(T(k))\,d\mu=\int f\,d\mu$ for measurable
real $f$. For measurable complex $u,v$ and weights $\rho,\sigma$
with $\rho\sigma=w$, the same change applied to $uv$ proves
invariance of the bilinear pairing of their weighted translates.

Now take $x=q(x)c(x)$ with $q(x)\in Q$, $c(x)\in K$ and
$c(hx)=hc(x)$ for $h\in K\cap Q$. Assume the maps $k\mapsto c(kg)$
are measurable. The flag and multiplier identities give
$p(c(x))=p(x)$ and $\delta(q(x))=\delta(x)$, since $\delta(c(x))=1$.
Thus $T_g(k)=c(kg)$ has the two required properties and the preceding
real identity gives the normalized integral using $\delta(q(kg))$.
The restriction of $\delta$ to $Q$ is positive, sends one to one,
and is multiplicative by covariance. These give all the fields of
[the normalized decomposition](../../../CombUnipotent/Theory/InducedUnitaryParabolic.lean)
with the prescribed functions $q,c$ and the original multiplier.
If $q$ takes values in a conjugation-stable unique slice, the
[transformation equations](full-factors.md) supply the equivariance,
and each $T_g$ is bijective by the same result. This conclusion
retains the full group and has no extra integral hypothesis. It
still requires the particular subgroups, the orbit model, the
measurability of the compact lift and the algebraic slice hypotheses.
No differentiability of this lift follows from measurability.

The [closed slice construction](haar-slice.md) uses the actual compact fibre, with joint measurability from second countability and continuous factors from the closed graph.
