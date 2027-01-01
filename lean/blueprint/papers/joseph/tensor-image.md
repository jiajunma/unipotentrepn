# Both actions on the matrix image

[Counting v4, Proposition 3.22](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[The matrix image](matrix-image.md) · [L10](lines.md#l10-returning-to-the-ambient-group) ·
[The tensor comparison](https://github.com/jiajunma/unipotentrepn/issues/869)

Let $G,H$ be groups and $S,A,B$ complex representations of $G,H,H$
on $Z,U,V$, respectively. Assume $U$ is finite-dimensional. Write
$D(A,S)=\operatorname{Hom}_{\mathbb C}(U,Z)$, with
$$
 ((g,h)T)(u)=S(g)T(A(h^{-1})u).
$$
This is the Hom representation of the pullbacks along the two
projections from $G\times H$. The inverse on the source makes this
a left action of the product. The dual of the pullback of $A$ is
the pullback of its dual, since both send a functional $\ell$ to
$\ell\circ A(h^{-1})$.

The external tensor product $S\boxtimes A^*$ maps to $D(A,S)$ by
$$
 R(z\otimes\ell)(u)=\ell(u)z.
$$
Flip the tensor factors and apply the dual tensor equivalence to
the two pullbacks. These are equivariant equivalences. Explicitly,
applying $(g,h)$ to a pure tensor gives $S(g)z\otimes(\ell\circ
A(h^{-1}))$, which yields precisely the displayed Hom action.
For a basis $u_i$ with dual basis $\ell_i$ the inverse sends $T$
to $\sum_i T(u_i)\otimes\ell_i$. Evaluation at each $u_j$ recovers
$T(u_j)$ and expansion of each $\ell$ in the dual basis recovers
every pure tensor, hence every tensor. This includes an empty basis.

Let $q:B\to A$ be equivariant and let $f:U\to V$ be a linear
section, so $qf=1$. For $T\in D(A,S)$ write $E_q(T)=Tq$. This map
is linear and intertwines the two actions, since
$qB(h^{-1})=A(h^{-1})q$. It is injective by precomposition with $f$.
Its image consists precisely of the maps $L:V\to Z$ with
$\ker q\subseteq\ker L$. Necessity follows by evaluation on this
kernel. For sufficiency, $v-f(qv)$ belongs to $\ker q$, so
$L(v)=(Lf)(qv)$. Thus $E_q R$ is an injective equivariant map into
$D(B,S)$ with that image. It sends $z\otimes\ell$ to the map
$v\mapsto\ell(qv)z$.

For the application suppose $G,H$ are finite, $\varphi:H\to G$ is
a homomorphism, $P$ is a finite-dimensional complex $G$-module on
$V$, and $B=P|_H$. Take a simple $A$ with a nonzero intertwiner
$f:A\to B$ and $\dim\operatorname{Hom}_H(A,B)=1$. Simplicity makes
$f$ injective. Choose a linear retraction and average its conjugates
by $H$. Every conjugate is a retraction because $f$ intertwines.
Reindexing the finite average proves equivariance. Equivalently apply
the existing [Maschke retraction](../../../CombUnipotent/JInduction/Passage.lean).
Use the resulting $q:B\to A$.

Take $S$ on $Z$ to be the [actual generated subrepresentation](generated.md)
of $P$ and $a:U\to Z$ the map $f$ with its range restricted. It is
injective and $S$ is simple by multiplicity one. The matrices $S(g)a$
span all of $D(A,S)$ by the [matrix calculation](matrix-image.md).
Mapping the span by $E_q$ gives exactly the span of $S(g)aq$.
This follows since a linear map sends any finite linear combination
to the combination of the images, and every such combination has
the corresponding combination as a preimage. By surjectivity of $R$,
this span is the entire range of $E_q R$. Equivalently, the operators
$S(r)aq$ for $r\in\mathbb C[G]$ are exactly the maps annihilating
$\ker q$. Their product action is the one computed above. It follows
that the extended matrix space is a copy of $S\boxtimes A^*$ with
both group actions. No equivariant complement has been prescribed in
advance. Identifying the geometric cell kernel, the special input
and its self-duality requires further arguments from L9.

The [sum of projections](coset-projector.md) gives an explicit
splitting on the induced block in any compatible coset coordinates.
