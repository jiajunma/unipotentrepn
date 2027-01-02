# The dual of a right constituent in the principal image

[Counting 3.22(a), L9 and L10](lines.md#l9-the-first-matrix-block-on-a-double-cell) ·
[Degree separation](degree-separation.md) ·
[Right support task](https://github.com/jiajunma/unipotentrepn/issues/885)

## B12. Simplicity of the contragredient

Let $U$ be a simple complex representation of a group $G$ on a
finite dimensional space $X$. Its dual action on $X^*$ is
$U^*(g)\lambda=\lambda\circ U(g^{-1})$. For an invariant subspace
$W\subset X^*$ let $W^\circ$ be its common kernel in $X$. If
$x\in W^\circ$ and $\lambda\in W$, then
$\lambda(U(g)x)=(U^*(g^{-1})\lambda)(x)=0$. This proves invariance
of $W^\circ$. By simplicity it is zero or the whole space.
The annihilator of $W^\circ$ equals $W$ by finite dimensionality.
It is respectively the whole dual or zero. The dual space is nonzero
since a nonzero vector of $X$ admits a functional taking value one
there. Thus the contragredient is simple.

## B13. Reading a right intertwiner on the unit

Let $A=\mathbb C G$, with basis $[g]$, and let $F:A\to X$ be linear.
Assume $F([g])=U(g^{-1})F(1)$ for every $g$. For any functional
$\lambda$ and $a\in A$ we have
$$
             \lambda(F(a))=(U^*(a)\lambda)(F(1)).
$$
On a basis vector this is the definition of the dual action.
Both expressions are linear in $a$, proving the identity. In
particular if $F(a)\ne0$, some functional on $X$ is nonzero there,
so $U^*(a)\ne0$.

Now take the actual coherent family space $E$ at the parameters
of B11. Use the full integral subgroup $H=G$, where $G$ is the
Weyl group. Write $M:E\to A$ for the Verma coordinate isomorphism.
For the integral right action $R$ we have
$M(R(h)z)=M(z)[h^{-1}]$ for each $h\in H$.
Take an intertwiner $q:E\to U|_H$. Put $F=qM^{-1}$.
For any $g\in G$ choose $h=g^{-1}$ in the full subgroup.
Since $M(R(h)M^{-1}(1))=[g]$, injectivity of $M$ gives
$M^{-1}([g])=R(h)M^{-1}(1)$. Equivariance of $q$ gives the exact
hypothesis on $F$ above. The inverse occurs once in the right action
and once in reading the dual action. In particular if $q(z)\ne0$,
then $U^*(M(z))\ne0$.

## B14. The actual principal span

Suppose that $i:U|_H\to E$ is a nonzero intertwiner. We claim there
is one equivariant retraction $q$ of $i$ and that $M(i(x))$ acts
nontrivially on $U^*$ for **every** nonzero $x\in X$. No label or
support restriction is needed here. The kernel of $i$ is invariant
under $G$, since for each $g\in G$ its lift in $H$ acts by that very
same $g$. Since $i$ is nonzero, its kernel is proper and simplicity
makes it zero. The Weyl group is finite, hence so is $H$. Over
$\mathbb C$ the
[Maschke retraction](../../../CombUnipotent/JInduction/Passage.lean)
gives an equivariant $q:E\to U|_H$ with $qi=1$. For arbitrary
$x\ne0$ put $z=i(x)$. Then $q(z)=x\ne0$, so B13 proves the claim.

Now assume the image lies in the double span at $u$. A simple
representation is nonzero, so choose a nonzero $x$. The element
$M(i(x))$ belongs to the principal Verma image $I$, which proves
the required support on this particular subspace.

Under the rank, line and order hypotheses of B11, take $d$ to be
the order at $u$ and $S$ the leading column. If $U^*$ is not
isomorphic to $S$, apply B11 to the simple supported type $U^*$.
Its multiplicity is zero in every symmetric power of degree at most
$d$, including equality and the case $d=0$.

The hypothesis here describes a constituent in the actual span.
The lift from the quotient, comparison of the degrees of dual
types, geometric inputs, specialness and a proper integral subgroup
require additional arguments.

[The right quotient](right-quotient.md) supplies the ambient map by lifting the given constituent.
