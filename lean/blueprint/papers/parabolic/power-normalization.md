# The determinant in the normalized inducing model

[JAMS Proposition 9.5](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[The modulus on the product chart](product-modulus.md) ·
[The Haar decomposition](../../../CombUnipotent/Theory/InducedUnitaryHaar.lean)

## The compact integral

Let $H$ be a locally compact second countable Hausdorff group with its
Borel structure, $P$ a closed subgroup and $K$ a compact subgroup with
$H=PK$. Keep the whole of each group. Use a left and right Haar measure
on $H$ and on $K$. Take the decomposition $D$ made from these measures
by `ofHaar`. Write $d(b)$ and $c(b)$ for its two coordinates, so
$b=d(b)c(b)$. No compatibility of this choice of representatives with
the Levi coordinates is required.

Take the lifted power chart $q$ and the real linear action $A$ of the
preceding calculation on $X\times Z$. Put
$$
 t(p)=(q^{-1}p)_1,\qquad
 J(p)=|\det_{\mathbf R} A(t(p))|,\qquad r(p)=\sqrt{J(p)}.
$$
The Haar decomposition identifies $D.\delta(p)$ with the intrinsic
modular character evaluated on $p$, as a real number. The product chart
identifies the same character with the nonnegative determinant factor.
Taking real values gives $D.\delta(p)=J(p)$. This is valid for every
$p\in P$, so taking the positive square root gives $r(p)$ at every
point. The determinant of an invertible map is nonzero, also for the
zero space where it is one. Hence $r(p)>0$ and $r(p)^2=J(p)$.

For every $g\in H$ and continuous real $f$ on $K$, apply the compact
Jacobian identity of $D$. In its integrand take $p=d(kg)$ at each
$k\in K$ and substitute the equality just proved. This gives
$$
 \int_K J(d(kg)) f(c(kg))\,dk = \int_K f(k)\,dk .
$$
Only equality of the two integrands is used. No regularity of a new
choice of representatives has to be shown.

## The action on sections

Suppose the section realization $S$ of the inducing action $V$ and
the action $W$ is given for this decomposition. Allow its chosen Levi
representatives $\ell(p)$ to take values in a separate inducing group.
Covariance at $pa$ and the pointwise square root formula give
$$
 S(y)(pa) = r(p) V(\ell(p))S(y)(a).
$$
For the translated vector $W(g)y$, evaluation at $k$ is $S(y)(kg)$
by the defining right translation identity. Factor $kg=d(kg)c(kg)$
and use the previous equality. This gives exactly the forward positive
half factor in the compact action. The same $q,A$ supply this identity
and the compact integral for every sheet, since both substitutions are
made after the pointwise calculation on all of $P$.

The final assertion for the power chart takes the chart and both
projection identities from the product theorem. It keeps the original
closedness, compact factorization, structural matrix, lifting and Haar
hypotheses. It does not construct the section space or its vector
derivatives. Evaluation of the determinant on the individual frames and
the associated-cycle identity remain separate.

[The radical shear](radical-frame-determinant.md) identifies the determinant and gives its term in the differentiated section in a specified frame.
