# Differentiating a factored section

[JAMS Proposition 9.5](https://doi.org/10.1090/jams/1082) ·
[Evaluation law](evaluation-law.md) ·
[Change of conventions](../ac/compact-inverse.md) ·
[Induction](https://github.com/jiajunma/unipotentrepn/issues/689)

For a curve $f$ in a topological complex vector space define
$D(f,v;t)=t^{-1}(f(t)-v)$ for real $t$, using the complex scalar.
Take limits at zero through nonzero real $t$. Equality near zero
on this punctured domain suffices. Such a limit is unique in a
Hausdorff space. A continuous linear map carries the difference
quotient to the corresponding quotient of the image curve, hence
also carries its limit to the new limit.

Let $A(t)$ be linear, let $D(f,v;t)\to u$, and assume that
$(t,w)\mapsto A(t)w$ is continuous at $(0,u)$. Suppose also that
$D(A(\cdot)v,v;t)\to b$. Then
$$
 D(A(\cdot)f(\cdot),v;t)=A(t)D(f,v;t)+D(A(\cdot)v,v;t).
$$
Indeed insert and subtract $A(t)v$ and use linearity. As the pair
$(t,D(f,v;t))$ tends to $(0,u)$ the first term tends to $A(0)u$.
If $A(0)u=u$ the limit of the whole expression is $u+b$.

Apply this to the given sections $F_y(k)=f_y(k^{-1})$. Fix $k\in K$.
Consider curves $g(t), p(t), c(t)$ in $G,Q,K$ through the identity
with $k^{-1}g(t)=p(t)c(t)k^{-1}$ near zero. Translation and covariance
give
$$
 F_{Y(g(t))y}(k)=N(p(t))F_y(kc(t)^{-1}).
$$
Here $N$ is the normalized operator and its value at one is the
identity by the Levi law. Let the orbit derivative be $z$ at $y$,
the compact curve derivative be $u$ at $F_y(k)$ and the derivative
of $N(p(t))F_y(k)$ be $b$. Require continuity of the applied operator
at $(0,u)$ as above. On the left the difference quotient tends to
$F_z(k)$ by continuous linear evaluation at $k^{-1}$. The right
side has derivative $u+b$ by the product calculation. Uniqueness
gives $F_z(k)=u+b$. In particular if the compact curve derivative
is $-d$ the expression is $-d+b$. Any other factorization with the
specified derivative conditions gives the same sum by uniqueness.

The identity is conditional on the local factorization, continuity
and indicated derivatives. Establishing them on the actual pair,
identifying the modulus derivative with the half trace and comparing
with the signed cycle coefficients remain separate tasks.

For a supplied derivative of the modulus the [product calculation](half-modulus.md)
identifies the sign and the factor of one half in the normalized action.
For the flags of A-2.1, [J54–57](compact-factors.md) exhibit the
actual tangents and derivatives in the compact section model.
For the doubled weak ranks use [I160–163](../lifts/doubled-ranks.md).
