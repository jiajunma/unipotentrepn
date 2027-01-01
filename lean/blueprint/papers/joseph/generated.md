# Truncated induction by generating the ambient span

[Counting v4, Proposition 3.22](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[L10](lines.md#l10-returning-to-the-ambient-group) ·
[The multiplicity-one step](https://github.com/jiajunma/unipotentrepn/issues/867) ·
[Restriction](../../../CombUnipotent/JInduction/Passage.lean)

Let $\varphi:H\to G$ be a homomorphism, $A$ a finite-dimensional
complex $H$-module and $P$ a finite-dimensional complex $G$-module.
Take a nonzero map $f:A\to P|_H$ commuting with $H$. Put
$$
 S=\mathbb C[G]\,f(A)\subseteq P .
$$
The group algebra span contains every $f(x)$. Each $G$-submodule
containing those vectors contains this span, since it is closed under
linear combinations of group elements. Thus this really is the
generated subrepresentation. Write $\iota:S\to P$ for the inclusion
and $a:A\to S|_H$ for $f$ with codomain restricted to the span.
The [postcomposition criterion](post-range.md) constructs the map
into the span from a linear left inverse of any ambient inclusion.
The inclusion is equivariant by definition of the restricted action,
and $\iota a=f$ implies that $a$ is equivariant by injectivity.
Neither map is zero.

If a $G$-submodule $T$ of $S$ contains $a(A)$, its image in $P$
contains $f(A)$ and hence all of $S$. Injectivity of $\iota$ gives
$T=S$. Consequently any $G$-map out of $S$ vanishing on the vectors
$a(x)$ is zero by applying this fact to its kernel. Two $G$-maps
agree if they agree on $a(A)$, by taking their difference.

Assume $\dim\operatorname{Hom}_H(A,P|_H)=1$. For a $G$-map
$L:S\to P$, the composite $La$ is a scalar multiple of $f$.
The preceding uniqueness gives $L=c\iota$. The inclusion itself is
nonzero, so the ambient multiplicity $\dim\operatorname{Hom}_G(S,P)$
is one. The same dimension for $\operatorname{Hom}_H(A,S|_H)$ follows
by composing with $\iota$, which is injective on maps, and using $a$.

For finite $G$ use [the equivariant retraction](../../../CombUnipotent/JInduction/Passage.lean)
of the inclusion $j:T\to S$ of any $G$-submodule, obtained by Maschke
over $\mathbb C$. Write $r:S\to T$ for this retraction. Then
$\iota jr=c\iota$, so $jr=c\,\mathrm{id}_S$. If $c=0$, apply the
identity to $j(t)$ and use $rj(t)=t$. Every $t$ is zero. If $c\ne0$,
each $x\in S$ belongs to $T$ since $cx=jr(x)$ lies in $T$.
Thus every subrepresentation is zero or all. The space is nonzero
by the inclusion of $a(A)$, proving irreducibility.

Now take a family $P_d$ of finite-dimensional $G$-modules. Suppose
$A$ first occurs upon restriction in degree $d$, with multiplicity
one. Choose $f$ nonzero there and form $S$ as above. If $S$ occurred
in $P_e$ with $e<d$, the nonzero map out of $S$ could not vanish
on $a(A)$, so it would give a nonzero $H$-map $A\to P_e|_H$.
Thus $S$ first occurs in degree $d$, and its multiplicity there
is one by the preceding calculation. This includes $d=0$.

For the polynomial representation of a signed permutation group use
$P_e$ equal to the forms of degree $e$ restricted along the given
ambient embedding. Restricting again along $\varphi$ equals restriction
along the composite. If both embeddings are injective and $A$ is
simple, these results give the existing
[IsJ](../../../CombUnipotent/JInduction/Definition.lean) conditions
for $S$. This proves the generation step in L10. Finding the special
constituent with the required first occurrence, identifying its
weight line, and proving the complete bimodule formula are additional
steps in the application.
