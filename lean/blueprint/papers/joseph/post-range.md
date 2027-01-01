# Detecting the generated subrepresentation by postcomposition

[The generated module](generated.md) ·
[Counting v4, §3](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[Truncated induction](https://github.com/jiajunma/unipotentrepn/issues/867)

Use any group homomorphism $\varphi:H\to G$, an $H$-module $A$ on $U$,
and complex $G$-modules $P$ on $V$ and $B$ on $Z$. Let
$i:B\to P$ be an injective $G$-intertwiner. Postcomposition takes
$\operatorname{Hom}_H(A,B|_H)$ linearly to
$\operatorname{Hom}_H(A,P|_H)$. For any $f$ in the target one has
$$
 \mathbb C[G] f(U)\subseteq\operatorname{im} i
 \quad\Longleftrightarrow\quad f\in\operatorname{im}(i\circ -).
$$
The hypothesis on $i$ concerns the full $G$-action, whereas $f$
need commute only with $H$. No finiteness assumption on either group
or any of the three spaces is needed.

First suppose the containment holds. Choose any complex linear left
inverse $r$ of $i$, using a complement to its range. For each $x$
we have $f(x)=i(z)$ for some $z$, since the generated module contains
each value of $f$. Thus $irf(x)=iri(z)=i(z)=f(x)$. In particular
there is a linear factor $a:U\to Z$ with $ia=f$. Every such linear
factor is equivariant. Indeed
$$
 i(a(A(h)x))=f(A(h)x)=P(\varphi(h))f(x)
 =P(\varphi(h))i(a(x))=i(B(\varphi(h))a(x)).
$$
Cancel the injective $i$. This argument does not require the auxiliary
left inverse to be equivariant. Hence $a$ defines a member of the
domain of postcomposition and maps to $f$.

Conversely each value of a composite belongs to the image of $i$,
which is stable under the full group algebra. Minimality of the
generated module implies the containment. Uniqueness of the preimage
also follows by cancelling $i$ pointwise.

For the inclusion of a subrepresentation $S$ the image is $S$ itself,
since each member supplies its own representative. In particular take
$S=\mathbb C[G] f(U)$. Reflexivity of inclusion and the criterion give
a preimage $a$ under postcomposition. Evaluating $ia=f$ gives the
identity used for comparing multiplicities and the restriction to
earlier degrees in [the generation argument](generated.md).
