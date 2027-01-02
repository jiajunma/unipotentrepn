# A section derivative from the two forward curves

[JAMS Proposition 9.5](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[The actual frame](radical-orthonormal.md) ·
[Inverse derivatives](inverse-jet.md) ·
[The determinant](radical-frame-determinant.md)

## J103. The compact tangent is forced

Work with the same finite defining matrices and real differentiation
as in J102. Let $\rho$ be the given matrix homomorphism on the group
$H$, with $P,K$ the given parabolic and compact subgroups. Fix $k\in K$.
Suppose $g(0)=1$, $p(0)=1$, $c(0)=1$, with
$k^{-1}g(t)=p(t)c(t)k^{-1}$ for all sufficiently small nonzero $t$.
Assume that each $\rho(k')$ for $k'\in K$ is unitary. Put
$$
 F(t)=\rho(p(t)),\qquad J(t)=\rho(p(t)^{-1}),\qquad
 A(t)=\rho(k^{-1}g(t)k),\qquad C(t)=\rho(c(t)).
$$
Assume entrywise derivatives $F'(0)=U$ and $A'(0)=B$.

All four curves start at the identity. The product $F(t)J(t)=1$
holds for every $t$ by the group law. The inverse derivative
therefore gives $J'(0)=-U$. For all sufficiently small nonzero $t$,
multiplication on the right by $k$ and on the left by $p(t)^{-1}$
gives $C(t)=J(t)A(t)$. This holds at zero as well, so there is
equality on a full neighbourhood of zero. Each entry of the product
has derivative $((-U)A(0)+J(0)B)_{ij}=(B-U)_{ij}$ by the finite
sum and product rules. Thus $C'(0)=B-U$.

The derivative of the conjugate transpose curve is $(B-U)^\dagger$.
Indeed for a real parameter each entry is conjugation of the
transposed entry, and conjugation is real linear and continuous.
The identity $C(t)C(t)^\dagger=1$ then implies
$(B-U)+(B-U)^\dagger=0$ by the same product rule. This proves the
skew condition with no choice of a derivative for the compact curve.
All arguments include the empty matrix.

## J104. The simultaneous normalized formula

Choose the frame, Haar decomposition and modulus identity of J102
once. For each section in its statement retain the factorization and
the three section jets, the Levi law and the continuity at the given
compact velocity. Replace the inverse derivative and the skew condition
by the initial values, unitarity and the two forward derivatives of
J103. The preceding argument supplies both missing conditions for those
same curves. Substitution into J102 gives, in its notation,
$$
 f_z(k)=u+\left(w+\tfrac12\operatorname{Re}
   \operatorname{tr}\left(B\sum_i(N_iN_i^\dagger-N_i^\dagger N_i)\right)
 f(k)\right).
$$
In particular $B$ is the derivative of the actual conjugated ambient
curve. The formula still needs the local factorization, the forward
derivatives, the section jets and the continuity input in the
intended model. The associated-cycle comparison is a further step.
