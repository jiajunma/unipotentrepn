# The leading simple constituent occurs in the right quotient

[Counting 3.22(a), L9](lines.md#l9-the-first-matrix-block-on-a-double-cell) ·
[The right quotient](right-quotient.md) ·
[The leading column](column-duality.md) ·
[Task #889](https://github.com/jiajunma/unipotentrepn/issues/889)

## B24. Descend a nonzero row

Let $G$ be a finite group, $H\subset G$ a subgroup, $E$ a complex
$H$ module with action $R$ and $A\subset E$ an invariant subspace.
Let $N$ be an invariant subspace of $A$. Let $\phi:E\to\mathbb C G$
be linear and satisfy $\phi(R(h)z)=\phi(z)h^{-1}$. For a complex
representation $S$ of $G$ on $X$ write $M(z)=S(\phi(z))$ using
the group algebra action. Suppose $M$ vanishes on $N$ and is
nonzero on some $z_0\in A$. Choose $x$ with $M(z_0)x\ne0$.
Linear functionals separate points, so there is $f\in X^*$ with
$f(M(z_0)x)\ne0$. Form the linear map
$$
 L:A\longrightarrow X^*,\qquad L(z)(y)=f(M(z)y).
$$
It vanishes on $N$. Moreover
$$
 L(R(h)z)(y)=f(M(z)S(h^{-1})y)=(S^*(h)L(z))(y).
$$
Thus $L$ descends to an $H$ intertwiner $q:A/N\to S^*|_H$.
For any class choose a representative. Applying that identity to
the representative proves equivariance independently of the choice,
since the descended map agrees with $L$ on every representative.
The value at $[z_0]$ evaluated at $x$ proves $q\ne0$.

This argument works for any linear $M:E\to\operatorname{End}(X)$
satisfying $M(R(h)z)x=M(z)S(h^{-1})x$ for $z\in A$. No transformation
law outside $A$ is needed. In fact restrict $M$ along the linear
inclusion of $A$ in $E$. Invariance gives the restricted identity
for the action on $A$. The two assumptions on $N$ and $z_0$ give
vanishing and nonvanishing for that restriction, so the preceding
row construction applies on $A$. The dual of the restricted action
agrees with the restriction of the dual since both evaluate a
functional at $S(h^{-1})x$.

## B25. Split at the full group

Assume $H=G$ and $S$ is finite dimensional and simple. Its dual is
simple by B14. Any invariant subspace for the restricted action is
invariant under all $g\in G$, since $g\in H$. Thus the restriction
is simple as well. The image of $q$ is a subrepresentation and is
nonzero, so $q$ is surjective. Apply B16 to $q$ and the identity on
$S^*|_H$. This gives an equivariant section $j$. It cannot be zero,
since $q(j(qv))=qv$ for a vector $v$ with $qv\ne0$.

If $p:S^*\to S$ is an equivalence of $G$ representations,
$j\circ p^{-1}$ intertwines the restriction of $S$ with $A/N$.
Its value on $p(qv)$ is $j(qv)\ne0$. The argument works with
$N=0$. When $A/N=0$ the nonzero operator hypothesis was impossible.

Apply this to any simple finite dimensional self-dual $S$ of the
ambient Weyl group with $H=G$, provided its operator on the image
of the strict span vanishes and some element of the principal
image acts nontrivially. Take $M$ on the entire coherent family
space by composing the Verma map with the group algebra action.
Its restriction to the principal span satisfies B24 by right
multiplication by the inverse group element. A vector of the strict
subrepresentation has underlying vector in the strict span. Thus
the strict image condition gives vanishing there. Lift a detecting
element of the principal image to its preimage in the principal
span to obtain the required nonzero operator. B24 and the splitting
just proved give an injective map from the restricted $S$ into the
right quotient.

## B26. Existence and uniqueness through the leading degree

Use $E,A,N$ from B15, the actual Verma element map $\phi$, and
the leading column $S$ at $u$ of order $d$. Retain the full group
and all the rank, line and order hypotheses of B23. The right action
formula is exactly the covariance of B24. Every element of $N$ maps
into the strict span in $E$. The order bound on the strict cell
forces its Verma element to vanish on the symmetric power of degree
$d$. On the principal image the kernels of the symmetric power and
the leading column agree by the first block formula. Hence $M$
vanishes on $N$. B23 gives nonzero action of the simple Verma element
at $u$ on $S$. That element belongs to the principal image, so some
representative in $A$ supplies the $z_0$ of B24.

By B23 the leading column is simple, finite dimensional and
self-dual. Thus B24 and B25 supply a nonzero map from $S|_H$ to
the actual right quotient. It is injective by simplicity. Its source
has first symmetric degree $d$ with multiplicity one there. For
any simple finite dimensional $U$ mapping nontrivially into the
quotient and occurring in a symmetric power by degree $d$, B23
gives $U\simeq S$. This proves existence and uniqueness of this
early isomorphism class, including $d=0$. Multiplicity one here
refers to the symmetric power. No count of copies in the quotient
has been used. The geometric comparison, the proper subgroup case,
specialness and the whole bimodule decomposition are still needed.

[Translation at one label](integral-first.md) gives the first column and its generated space for the actual integral subgroup.
