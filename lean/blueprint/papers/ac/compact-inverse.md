# Inversion on actual normalized sections

[JAMS Proposition 9.5](induction-proof.md) ·
[Compact realization C3](compact.md#c3-compact-finite-normalized-sections) ·
[Section model](../../../CombUnipotent/Theory/InducedUnitaryParabolic.lean) ·
[Actual induction](https://github.com/jiajunma/unipotentrepn/issues/689)

Use the given normalized sections $S$ for $G=QK_0$. The source
action is $X$, the target action $Y$, and $s_y$ the continuous
function realizing $y$. Put $D(q)=\sqrt{\delta(q)}$ where
$\delta:Q\to\mathbf R$ is the positive parabolic modulus.
The section identities in this convention are
$$
 s_y(qa)=D(q) X(\lambda(q))s_y(a),\qquad
 s_{Y(g)y}(a)=s_y(ag).
$$
The choice $\lambda(q)$ of a Levi representative need not be a
homomorphism. The section map is linear and injective.

Set $F_y(a)=s_y(a^{-1})$. Inversion is involutive, hence $F_y$
determines $s_y$. For all $a,g$ one has
$F_{Y(g)y}(a)=F_y(g^{-1}a)$ by the translation identity and
$(g^{-1}a)^{-1}=a^{-1}g$. For $q\in Q$ the inverse of $aq$ is
$q^{-1}a^{-1}$. Applying covariance at $q^{-1}$ gives
$$
 F_y(aq)=D(q)^{-1}X(\lambda(q^{-1}))F_y(a).
$$
Indeed $D(q)D(q^{-1})=D(1)=1$ by multiplicativity and positivity
of the modulus. The same argument with the inverse on the left
gives $D(q^{-1})D(q)=1$. On the section values the two Levi
operators in opposite order cancel. Apply the covariance formula
successively to $q$ and $q^{-1}$, use linearity of the action
to take out the scalars and use the two product identities.
This avoids any choice of a splitting of a central quotient.

Let $r(y)$ be the restriction of $F_y$ to $K_0$. This is a linear
map by evaluation of the given section map. If $r(y)=0$, evaluate
at $k^{-1}$ for every $k\in K_0$ to get $s_y(k)=0$. In the given
decomposition $a=q(a)\kappa(a)$, covariance now implies $s_y(a)=0$
for all $a$, and injectivity gives $y=0$. Thus $r$ is injective.
For $h\in Q$ and $k_h\in K_0$ with the same image in $G$ and
$\delta(h)=1$, the displayed formula yields
$r(y)(kk_h)=X(\lambda(h^{-1}))r(y)(k)$. The statement uses every
element of the overlap and in particular retains the covering
kernel.

The image under $r$ of the complex span of the $Y(k)y$ is the
span of the functions $t\mapsto r(y)(k^{-1}t)$. Indeed the image
of a span is the span of the image, and the translation formula
identifies the generating sets in both directions. Restricting the
injective map to this span gives a linear equivalence to its image.
In particular compact finiteness is equivalent on these two
orbits, including the zero vector. This proves the faithful
restriction and change of conventions in C3. Surjectivity from
the algebraic invariant space, comparison of the differentiated
actions and specialization with the signed multiplicities are
additional requirements of Proposition 9.5.

For the same realization, the [operator law](../parabolic/evaluation-law.md)
holds on the subspace of values, and on the entire inducing space
under descent through the full kernel.
