# A lifted compact velocity in the normalized section formula

[Proposition 9.5](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[Section values](evaluation-law.md) ·
[Compact orbit](radical-conjugate.md) ·
[Evaluation on the full space](radical-evaluation.md)

## J109. Evaluate the moving difference quotient itself

Keep the given normalized sections $f_y$ on the full locally compact
Hausdorff group $G$. Write $Y$ for the space of sections in this
realization, $X$ for the inducing space, $E(y)=f_y(1)$ and $N(q)$
for the normalized operator on $X$. Fix $k\in K$ and $y\in Y$.
Let $p(t)\in Q$ tend to $1$ as $t\to0$ through nonzero reals and
let $c(t)\in K$. Define
$$
 r(t)=Y(c(t)k^{-1})y,\qquad r_0=Y(k^{-1})y,\qquad
 v=E(r_0)=f_y(k^{-1}).
$$
Suppose $t^{-1}(r(t)-r_0)\to d$ in $Y$, through the same punctured
filter. The derivative in the inducing space is $E(d)$. In fact
$E(r(t))=f_y(c(t)k^{-1})=f_y((kc(t)^{-1})^{-1})$ by right translation.
Covariance gives $N(q)E(w)=f_w(q)$ for every $w\in Y$, including
the exact difference quotient, so
$$
 t^{-1}\bigl(N(p(t))E(r(t))-v\bigr)
   = f_{\,t^{-1}(r(t)-r_0)}(p(t))
     + t^{-1}\bigl(N(p(t))v-v\bigr).
$$
This identity is pointwise by linearity, without an estimate
on a moving operator. The realization into the compact-open space
of continuous functions is continuous and joint evaluation is
continuous because $G$ is locally compact Hausdorff. Therefore
the first summand tends to $f_d(1)=E(d)$. If the fixed-vector
normalized jet has value $b$, the whole difference quotient has
limit $E(d)+b$. Neither quotient evaluation on all of $X$ nor a
global multiplicative law for the chosen Levi lifts is used.

Assume $k^{-1}g(t)=p(t)c(t)k^{-1}$ eventually on the punctured
filter and $t^{-1}(Y(g(t))y-y)\to z$ in $Y$. The section value
$f_{Y(g(t))y}(k^{-1})$ equals $N(p(t))E(r(t))$ there by
translation and covariance. Its jet has value $f_z(k^{-1})$
by continuity and linearity of evaluation at $k^{-1}$. Uniqueness
of limits gives $f_z(k^{-1})=E(d)+b$.

## J110. From the actual compact orbit to the half trace

Keep the grading, full covering homomorphism $\rho$, measures and
chart conditions of J106, with $G$ locally compact Hausdorff.
Choose the orthonormal radical frame $(N_i)$ and decomposition
with the simultaneous determinant formula before fixing the sections.
Let $D_N$ be the trace matrix of that frame. Assume $p(0)=1$,
$g(0)=c(0)=1$, continuity of $p$ at zero, the factorization and
the two $Y$ jets of J109. Assume the matrix derivatives of $\rho(p)$
and $\rho(g)$ at zero exist, with values $U$ and $A$ respectively.
The fixed-vector jet of the unnormalized Levi action at $v$ has
value $w$. No other joint continuity of this action is needed here.

The derivative of $\rho(k^{-1}g(t)k)$ is
$B=\rho(k^{-1})A\rho(k)$. The inverse derivative and compact skew
calculation of J105 give $-U$ for the inverse parabolic derivative
and $(B-U)^*=-(B-U)$. The chosen determinant formula now gives the
modulus jet $\lambda=\operatorname{Re}\operatorname{tr}(B D_N)$.
Cyclicity of the trace rewrites this as
$\operatorname{Re}\operatorname{tr}(A\rho(k)D_N\rho(k^{-1}))$.
The modulus has base value one. Its positive square root contributes
$\lambda/2$, so the normalized jet at the fixed vector has value
$b=w+(\lambda/2)v$. Substitute in J109 to obtain
$$
 f_z(k^{-1})=E(d)+w+(\lambda/2)v .
$$
An empty radical contributes zero. Elements of the covering kernel
still act on the sections. This criterion needs an actual lifted
compact jet in the chosen realization. It leaves the realization,
factorization and differential hypotheses and the cycle comparison
to their respective applications.
