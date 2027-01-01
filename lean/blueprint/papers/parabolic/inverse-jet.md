# The inverse curve in the adjoint determinant

[Construction and unitarity, A-9.5](../routes/A-9.md) ·
[Induction #689](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[The real adjoint entries](adjoint-entries.md)

Work in the projected matrix realization of the parabolic factor.
Let $F$ be a complex square matrix curve of a real variable with
$F(0)=1$, and let $U$ give the derivative of every entry at zero.
Let $J$ be a second curve with $F(t)J(t)=1$ at zero and on a
punctured neighbourhood of zero. No regularity of $J$ is assumed.

The product identity at zero gives $J(0)=1$. Differentiability of
the entries of $F$ gives continuity of $F$ in the product topology
at zero. Matrix inversion is continuous at the identity by the
adjugate formula and continuity of inversion at the nonzero
determinant one. Wherever $F(t)J(t)=1$, a right inverse of this
finite square matrix equals its inverse. Thus $J(t)$ tends to $1$
on the punctured neighbourhood. This conclusion needs no assumption
on either curve outside that neighbourhood.

For $t\ne0$ put $D_F(t)=t^{-1}(F(t)-F(0))$, where the scalar
action is real. Its entries tend to those of $U$ by the derivative
hypothesis. On the given punctured neighbourhood,
$$
     J(t)-J(0)=-(F(t)-F(0))J(t),
     \qquad D_J(t)=-D_F(t)J(t).
$$
Indeed, expand the product and use $F(t)J(t)=1$ and $F(0)=1$.
The order of the factors matters. Each entry of the right side is
a finite sum of products with limits, hence tends to the corresponding
entry of $-U$. The difference quotient criterion gives the derivative
of every entry of $J$. This also works for an empty matrix, with
empty families of entry conditions and determinant one.

In particular one may take $J(t)=F(t)^{-1}$. The determinant tends
to one and is eventually nonzero, so the inverse gives the required
product even if the curve takes singular values elsewhere.
Use this conclusion in the [real frame calculation](adjoint-entries.md).
For an orthonormal frame $N$ and the original matrix tangent $B$ with
$B-U$ skew-Hermitian, the modulus jet still has coefficient
$\operatorname{Re}\operatorname{tr}(B D_N)$. The same substitution
in the derivative of the inverted section gives the half trace
times the original value, together with the compact and inducing
terms. The actual local factorization, its forward derivative, the
frame comparison with the parabolic modulus and the other vector
derivatives and continuity assumptions remain necessary. The
associated-cycle equality is still open.

On the measure side, [the polar criterion](polar-haar.md) gives two-sided Haar measure for an ambient or Levi group satisfying the stated factorization and automorphism hypotheses.
