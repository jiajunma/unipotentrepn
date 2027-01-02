# Multiplicities of dual types on the actual polynomial space

[Counting 3.22(a), L10](lines.md#l10-returning-to-the-ambient-group) ·
[Right quotient](right-quotient.md) ·
[Task #887](https://github.com/jiajunma/unipotentrepn/issues/887)

## B18. Duality on the full Cartan

Let $G$ be the finite Weyl group of the flag and $E$ the actual
complex Cartan space, including its central directions. Reductivity
of the flag gives a symmetric nondegenerate invariant form $K$ by
[the invariant form construction](../../../CombUnipotent/Annihilator/InvariantForm.lean).
For $x\in E$ let $\nu_x(y)=K(x,y)$ on $E$. Let $D$ send a weight
to its [dual Cartan element](../../../CombUnipotent/Annihilator/WeightPairing.lean).
Then $\nu_{D\mu}=\mu$ by restriction. Also $D\nu_x=x$. Indeed for
each weight $\mu$ we have
\[
 \mu(D\nu_x)=\nu_x(D\mu)=\nu_{D\mu}(x)=\mu(x).
\]
Weights separate points. This uses the full form and makes no
spanning assumption on the roots.

Write $T_g$ for the transpose used in the
[polynomial action](../../../CombUnipotent/Annihilator/CartanPolynomial.lean).
By [invariance of the weight pairing](../../../CombUnipotent/Annihilator/CorootComparison.lean),
\[
 \mu(T_gD\lambda)=(g\mu)(D\lambda)=\mu(D(g^{-1}\lambda)).
\]
Thus $T_gD\lambda=D(g^{-1}\lambda)$ and
$\nu_{T_gx}=g^{-1}\nu_x$ by taking $\lambda=\nu_x$.

## B19. Transpose a functional against the pure powers

Fix any $d\geq0$. Let $V$ be the actual span of the powers
$\mu^d$ in functions on $E$, with the given Weyl action $A$.
It is finite dimensional by
[the finite span lemma](../../../CombUnipotent/Annihilator/Powers.lean).
Set $p_x=\nu_x^d\in V$. Then $p_x(y)=p_y(x)$ by symmetry.
For $f\in V^*$ define a function $Jf$ by $Jf(x)=f(p_x)$.
This is linear in $f$. It sends evaluation at $y$ to $p_y$.
These evaluations span $V^*$ since their common annihilator in
$V$ consists of the zero function alone. More explicitly, take
the inverse image of $V$ under $J$. It contains all evaluations,
so its annihilator in $V$ is zero. Taking the annihilator again
recovers this inverse image in finite dimension. Thus $Jf\in V$.

The resulting map to $V$ is onto. The image under the inclusion
into functions contains $p_{D\mu}=\mu^d$ for every weight $\mu$,
so contains the entire span. The inclusion is injective. Since
$V^*$ and $V$ have the same finite dimension, the map is bijective.
By B18 and the action on pure powers, $A(g^{-1})p_x=p_{T_gx}$.
Consequently
\[
 J(A^*(g)f)(x)=f(A(g^{-1})p_x)=f(p_{T_gx})=(A(g)Jf)(x).
\]
In general, for any finite dimensional complex representation $A$
on $V$, a surjective equivariant map $L:V^*\to V$ is injective
by equality of the dimensions. Use this bijection as the underlying
linear equivalence. The given equivariance proves that it intertwines
the actions, and its value on every functional is exactly $Lf$.
Apply this with $L=J$ to obtain, for each invariant form, an
equivariant isomorphism whose value at $f$ is $x\mapsto f(p_x)$.
Choosing an invariant form now gives equality of the two characters.
For $d=0$ the pure powers are the constant one, including the
zeroth power of the zero weight. When $E=0$ and $d>0$ the span
is zero. No step requires a nonzero polynomial or positive rank.

## B20. Return to the original right type

Let $U$ be any finite dimensional complex representation of $G$.
The finite group trace formula gives
\[
 \dim\operatorname{Hom}_G(U^*,V)
 = |G|^{-1}\sum_g \operatorname{tr} A(g)\operatorname{tr} U(g).
\]
Here we used $\operatorname{tr}U^*(g^{-1})=\operatorname{tr}U(g)$.
Replace $g$ by $g^{-1}$ in the sum. By B19,
$\operatorname{tr}A(g^{-1})=\operatorname{tr}A(g)$, so this is
$\dim\operatorname{Hom}_G(U,V)$. The finite group has nonzero
order over $\mathbb C$. No simplicity of $U$ is needed for the
multiplicity identity.

Under the full integral subgroup and the hypotheses of B17,
suppose $U$ is simple, its restriction maps nontrivially into the
right quotient and $U^*$ is inequivalent to the first column.
For each degree through the stated order, B17 gives zero on the
dual side. The equality in this degree gives zero for $U$ itself,
also at the endpoint and when the order is zero. This does not yet
compare the first column with its dual or establish the rank,
order and line hypotheses. The proper subgroup and the full
bimodule decomposition remain separate.
