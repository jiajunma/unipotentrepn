# The derivative of the normalizing factor

[Section derivative](section-derivative.md) ·
[Induction](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[Normalization](../../../CombUnipotent/LeviExtension/CompactModelOverlap.lean)

Use the difference quotients of J2. A curve with derivative limit
$u$ at the base value $v$ tends to $v$ along the same punctured
neighborhood. Indeed multiply its difference quotient by $t$ to
recover the increment. The scalar tends to zero and the quotient
to $u$, so the increment tends to zero by continuity of scalar
multiplication. This requires only a topological complex module.

Let $b(t)$ be a complex scalar with derivative $\beta$ at one and
let $x(t)$ have derivative $u$ at $v$. Then
$$
 D(b(\cdot)x(\cdot),v;t)=b(t)D(x,v;t)+D(b,1;t)v.
$$
For this equality insert $b(t)v$, distribute, and commute the scalar
factors. Taking the limit gives $u+\beta v$ since $b(t)\to1$.

For $p(t)$ in the parabolic group let $\Delta(t)$ be the positive
modulus $\delta(p(t))$ embedded in $\mathbb C$ and $b(t)$ its
positive real square root embedded in $\mathbb C$. Assume the
difference quotient of $\Delta$ at one tends to $\lambda$.
Then $\Delta(t)\to1$. Take real parts, apply continuity of the
real square root, and embed back to obtain $b(t)\to1$. Since
$b(t)^2=\Delta(t)$, one has
$$
  D(\Delta,1;t)=D(b,1;t)(b(t)+1).
$$
The second factor never vanishes by positivity and tends to two.
Divide to get $\beta=\lambda/2$. If the unnormalized Levi action on
$v$ has derivative $z$, the derivative of $N(p(t))v$ is therefore
$z+(\lambda/2)v$. Substitution in the factored section identity
gives the compact contribution plus this sum. In particular the
modulus correction is positive in the differentiation formula.

These arguments retain the lift, modulus and orbit derivatives as
actual limit hypotheses. Identifying $\lambda$ with the adjoint
trace, providing the local curves and computing the weak cycle
remain separate.

When the modulus is an absolute determinant the
[trace calculation](modulus-trace.md) supplies its derivative at one.
