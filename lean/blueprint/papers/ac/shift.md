# From the formal trace to constant coefficient equations

[AC companion](README.md) · [#383](https://github.com/jiajunma/unipotentrepn/issues/383) · [Trace identity](trace.md) · [Euler estimate](euler.md)

Let $J$ be either kind of proper ideal in (Z), and take $\lambda$ with half-integral entries. Write $z$ for a variable in $\mathfrak g$, $h$ for a diagonal variable and $S=\mathbf C[\mathfrak g^*]$. The trace form will identify $\mathfrak g^*$ with $\mathfrak g$ when applying U4. Our aim is to produce a single nonzero vector killed by $p(\partial_z)$ for **every** $p\in\operatorname{gr}J$. The entire construction is by polynomial, power series and rational function operations. In particular it is unnecessary to continue a character around a singular point of a group.

For the direct route to A-2.1 use
[I186–190](../lifts/inserted-trace.md). Equations (3) there
take the place of the regular chart. Formula (7) produces
the Weyl vector for the same U4 estimate. The following
coordinate proof is independent.

## Q1. Right multiplication in exponential coordinates

For $a\in U$ define
$$
 \Phi_a(z)=\tau_\lambda(\exp(z)a).
$$
Here $z=\sum z_i Y_i$ uses a fixed basis in the enveloping algebra, and each coefficient involves just a finite word sum. Put
$$
 T_z=\frac{1-\exp(-\operatorname{ad}z)}{\operatorname{ad}z}
   =\sum_{j\ge0}\frac{(-\operatorname{ad}z)^j}{(j+1)!}.
$$
The constant term is the identity. Differentiating the exponential in direction $H$ gives $\exp(z)T_z H$. To check this, use the formal parameter $u$ and differentiate $\exp(-uz)\partial_H\exp(uz)$ with respect to $u$. The result is $\exp(-uz)H\exp(uz)=\exp(-u\operatorname{ad}z)H$, by the commutator recurrence. Integrating the polynomial coefficient of each $z$-degree from zero to one proves the formula, with $\partial_H$ differentiating in $z$.

Let $R_Y$ be the vector field with coefficient vector $T_z^{-1}Y$. Thus
$$
 R_Y\Phi_a=\Phi_{Ya}.
$$
For an ordered word use the product of the fields in the displayed order, with the rightmost acting first. Then $R_{Y_1}\cdots R_{Y_l}\Phi_1=\Phi_{Y_1\cdots Y_l}$. A linear combination representing an element of $J$ gives zero by (Z), because the ideal is two-sided. It suffices to work with any chosen word expressions for elements of $J$.

## Q2. A chart with no logarithms in the operators

Let $\mathfrak q$ be the sum of all the root spaces from [Z2](trace.md#z2-roots-and-finite-test-modules). For $b\in\mathfrak q$ set
$$
 k=(1+b/2)(1-b/2)^{-1},\qquad z=k h k^{-1}.
$$
Use open conditions on $b$ for which $k$ is defined and invertible and
$$
 B_b:\dot b\longmapsto
       \operatorname{pr}_{\mathfrak q}(k^{-1}\dot k)
$$
is invertible. This holds at $b=0$ since $B_0=1$. For the general linear algebra impose both matrix invertibilities. All coefficients are rational in $b$. At regular $h$ this map $(b,h)\mapsto z$ has invertible differential, since in the diagonal frame
$$
 k^{-1}\dot z k=\dot h+[k^{-1}\dot k,h].
$$

The pullback of $\Phi_1$ to this chart is independent of $b$ by invariance of each homogeneous coefficient, hence is the series of Z3. In that formula use [the singular determinant convention](trace.md#z4-singular-rows-and-an-optional-center-check). The pullback of the field $R_Y$ has the following simple coefficients. Put $Y'=k^{-1}Yk$, write its diagonal part as $Y'_0$ and use subscripts $\alpha$ for root components. Then
$$
 \dot h=Y'_0,\qquad
 (B_b\dot b)_\alpha=\frac{Y'_\alpha}{e^{-\alpha(h)}-1}.
 \tag{Q}
$$
Indeed applying $T_z$ to the preceding tangent formula gives $\dot h$ on the diagonal and $(e^{-\alpha(h)}-1)(k^{-1}\dot k)_\alpha$ in each root space. In (Q) no free occurrence of the coordinate $h$ remains in the vector coefficients. This matters for the next step.

These computations are valid over $\mathbf C(b)[[h]]$ with the nonzero root denominators inverted after taking the indicated series. Substituting $k h k^{-1}$ for $z$ is defined in every homogeneous degree. Differentiate first for a polynomial in $z$, then apply the chain rule to each degree and multiply by common denominators. Only finitely many coefficients affect any fixed degree of a word of fixed length. Thus each differential equation of Q1 holds in this localization.

## Q3. Algebraic shifts and phases

Introduce independent invertible variables $q_i$ in place of $e^{h_i/2}$. For a vector $\beta$ with half-integral entries write $q^{2\beta}=\prod_i q_i^{2\beta_i}$. Use $\partial_{h_i}q_j=\delta_{ij}q_j/2$. The fraction field of the Laurent polynomial algebra in $q$ and polynomial algebra in $h$ over $\mathbf C(b)$ embeds in the fraction field of the formal series by the exponential substitution. Indeed distinct exponentials $e^{\langle\beta,h\rangle}$ are independent over polynomials in $h$. For a finite relation choose a constant direction $u$ with distinct $\beta(u)$ by avoiding finitely many hyperplanes. To isolate one frequency, apply
$$
 \prod_{\gamma\ne\beta}(\partial_u-\gamma(u))^{L+1}
$$
where $L$ bounds the polynomial degrees. All other terms vanish. On the remaining polynomial each factor acts, after removing its exponential, by a nonzero constant plus a nilpotent derivative, hence invertibly. This proves the injection as well as compatibility with the derivations. The same proof works with no roots or no variables.

By Z4 the pulled back $\Phi_1$ is an element $F(h,q)$ of this fraction field. Equations (Q) and their word consequences belong to the field too. By the injection they hold there as identities. For any constants $a_i\in\mathbf C$ and $\xi_i\ne0$ satisfying
$$
 \xi^{2\alpha}=1\qquad(\text{every root }\alpha),
$$
the substitution
$$
 h_i\mapsto h_i+a_i,\qquad q_i\mapsto \xi_i q_i
 \tag{Q'}
$$
is an automorphism commuting with the derivations and fixing all coefficients of (Q). Consequently $F(h+a,\xi q)$ satisfies exactly the same equations. The translations $a_i$ and phases $\xi_i$ are **independent**. This is why no contour choice is needed. The allowed phases include arbitrary signs in all types. In type $C$ they also include arbitrary choices $\xi_i=\pm i$ simultaneously, since the roots are $e_i\pm e_j,2e_i$ and their negatives.

## Q4. Dilation and the leading vector

In this identity put $h=t u$, $q_i=\exp(t u_i/2)$ with $u_i$ independent variables. Take coefficients in $K=\mathbf C(b,u)$ and use Laurent series in $t$. The exponential substitution is still injective, by collecting the homogeneous terms of the series of Q3. We obtain
$$
 F(tu+a,\xi\exp(tu/2))=t^{-d} f(u)+O(t^{1-d}),\qquad f\ne0.
$$
Here $O(t^j)$ means a formal series divisible by $t^j$. The leading coefficient is rational in $u$ since the original expression is a quotient and both numerator and denominator have polynomial coefficients at each $t$-degree. Replacing $u$ by $cu$ amounts to replacing $t$ by $ct$. Thus $f$ is homogeneous of degree $-d$. The notation $d$ is used also when the series is regular.

Write $X=k u k^{-1}$. The rational function field $K$ carries the coordinate and derivative actions for the affine space of $X$. Coordinate functions act by their substituted values. Each constant direction $Y$ has a unique derivation $\partial_Y^X$ obtained by inverting the chart differential. These derivations commute. Their commutators kill all the $X$-coordinates and hence vanish by invertibility of the differential. They satisfy the Weyl relations by definition. In the Laurent series replace $\partial_h$ by $t^{-1}\partial_u$ in the pulled back equations, keeping $b$ fixed when taking this derivative. If $\mathcal R_Y$ denotes the resulting operator, then
$$
 t\mathcal R_Y=\partial_Y^X+O(t).
$$
In fact its diagonal component on $u$ is $Y'_0$ and the $\alpha$-component of its $B_b\dot b$ tends formally to $-Y'_\alpha/\alpha(u)$. These are exactly the inverse differential for $X$. All these derivations fix $t$. Thus composing the scaled fields multiplies their constant operator terms at order zero, including derivatives of any coordinate-dependent coefficients.

For $a_0\in J$ of PBW degree $j$ take the equation from Q1, expressed by words of length at most $j$, and multiply by $t^{d+j}$. Its constant term is
$$
 \sigma_j(a_0)(\partial^X)f=0 .
$$
Indeed all shorter words have an extra factor of $t$. The surviving fields commute, so only the PBW symbol remains. This proves the equations for every element of $\operatorname{gr}J$, with the **same** nonzero $f$.

In the $X$-coordinates infinitesimal conjugations have zero diagonal component on $u$, so kill $f$. The Euler field acts by $\sum u_i\partial_{u_i}$ with $b$ fixed, hence by $-d$. If the PBW variety of $J$ is nilpotent, [U4](euler.md#u4-exchanging-generators) proves
$$
 2d\le \dim V(\operatorname{gr}J).
 \tag{Q4}
$$
Nilpotence in our uses follows already from the invariant power traces in [P2](annihilator.md#p2-the-actual-special-fibre), subtracting their central scalars. This applies to any proper quotient over the prescribed invariant character. It includes the type A case using every power up to the matrix size.

**Tests.** At the unshifted identity one gets $F(0,1)=1$ by the original series and $d=0$. In type $C_1$ the normalized function at parameter $\lambda=1/2$ is $2\sinh(h/2)/\sinh h$. In the Laurent coordinates it is $2/(q+q^{-1})$. The phase $\xi=i$ gives a pole of order one, while $\xi=1$ gives none. Its leading term is proportional to $u^{-1}$, of degree $-1$. The nonzero nilpotent orbit has dimension two. This example tests both the choice of half-exponentials and the sign of the degree in (Q4).

Suggested targets for [#383](https://github.com/jiajunma/unipotentrepn/issues/383) are `BMSZ.Theory.CentralTrace.shift_equations` and `leading_symbol`. For implementation, compute in a rational function field on a single chart and use the multivariable formal series only to justify injectivity and the original trace identity. Extraction of the order and of principal symbols then uses a single series variable.
