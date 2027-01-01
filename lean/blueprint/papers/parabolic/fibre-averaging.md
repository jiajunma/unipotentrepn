# The same Jacobian for all equivariant lifts

[JAMS 9.5](https://doi.org/10.1090/jams/1082) ·
[The compact factor](full-factors.md) ·
[The Haar change of variables](../../../CombUnipotent/Analysis/OpenCellCompactIwasawaChange.lean) ·
[Induced sections](https://github.com/jiajunma/unipotentrepn/issues/689)

In the flag model write $p:G\to\Omega$ for the projection with
$p(x)=p(y)$ exactly when $xy^{-1}\in Q$, and $i:K\to G$ for the
compact map. Take the full compact fibre subgroup $H=i^{-1}Q$,
with inclusion $j:H\to K$. The same argument works for a group
map $j$ onto this subgroup. Require measurability of the group
operations and of $j$, a left-invariant probability $\nu$ on $H$
and a sigma-finite or s-finite left-invariant measure $\mu$ on $K$.

For nonnegative measurable functions on $K$, including infinite
values, set
$$
   Af(k)=\int_H f(j(h)^{-1}k)\,d\nu(h).
$$
The integrand is jointly measurable, so this is measurable.
Left translation of the integration variable by $a\in H$ gives
$Af(j(a)k)=Af(k)$, since $(j(a)j(h))^{-1}j(a)=j(h)^{-1}$.
Consequently $Af$ is constant on flag fibres. Indeed if $u,v\in K$
give the same flag, $uv^{-1}$ belongs to the image of $j$ and
$u=(uv^{-1})v$.

Suppose $T:K\to K$ is measurable, $T(j(h)k)=j(h)T(k)$, and
$w:K\to[0,\infty]$ is measurable and invariant under this left action.
For each $h$ use left invariance of $\mu$ with $j(h)^{-1}$. The
integral of $w(k) f(j(h)^{-1}T(k))$ equals the integral of
$w(k) f(T(k))$, since the integrands are related by that translation.
Integrate in $h$. Tonelli and the constant factor rule give
$$
   \int_K w(k) Af(T(k))\,d\mu(k)
            =\int_K w(k) f(T(k))\,d\mu(k).
$$
Taking the identity map and weight one shows $Af$ and $f$ have
the same integral. No division by a possibly infinite integral
is involved.

Suppose there is any measurable lift $B:K\to K$ giving the same
flag as $T$ everywhere and carrying $w\mu$ to $\mu$. Then
$Af(T(k))=Af(B(k))$. Applying the given change of variables to
$Af$ and using the two integral identities proves the same change
of variables for $T$ and every nonnegative measurable $f$. Equality
on these tests identifies the pushforward measures.

For right translation by $g$ on the flag, put
$w(k)=\delta(i(k)g)$ in the nonnegative extended reals. It is
invariant since $\delta$ is one on the compact image and covariant
under left multiplication by $Q$. The existing orbit model supplies
a measurable lift with the required density. Its construction from
the flag and Haar hypotheses is given by the project theorem
`Iwasawa.Flag.model`. Thus the chosen compact factor of the
[full factorization](full-factors.md), if measurable, has the same
Jacobian for every compact test. Neither the particular real
decomposition nor the construction of its modulus and Haar data
is assumed to follow from the formal calculation.

The [chosen slice](slice-change.md) supplies a normalized decomposition without an additional change-of-variables assumption under the stated orbit and measure hypotheses.
