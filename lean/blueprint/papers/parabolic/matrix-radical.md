# The upper isometry equations and the measure in matrix space

[JAMS A-9.5 #689](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[The three levels](three-grades.md) · [A triangular step](triangular-haar.md)

## Reading the skew coordinates

Use the levels in $[-1,1]$ and the degree spaces $G_i$ in the
[three-level computation](three-grades.md). Denote the form transpose
by $s$ and the real structure on matrices by $C$. Use their real
linearity, the reversed and ordinary product laws respectively, and
$s(1)=C(1)=1$. Assume both maps preserve each $G_d$. The upper equations use
only $d=1,2$. In the adapted
frame the form pairs levels $i$ and $-i$ and the real structure
preserves the three summands. Accordingly a block at $(i,j)$ goes
to $(-j,-i)$ under $s$ and stays at $(i,j)$ under $C$, so the
difference of the levels is unchanged. The comparison with the
defining frame is required at the application.

Consider the subset of matrices $y$ satisfying
$$
 y=1+(x+h),\qquad x\in G_1,\quad h\in G_2,\qquad
 C(y)=y,\qquad s(y)y=1.
$$
This condition on the off-diagonal blocks is exactly strict upper
support after subtracting the identity. It imposes no skew condition
on either input. Write $X,Z$ for the real skew subspaces in $G_1,G_2$.
By uniqueness of the two grades, $C(x)=x$ and $C(h)=h$. In the product
$s(y)y$ the term $(s(x)+s(h))(x+h)$ is $s(x)x$ since all other
products have degree above two. Subtract the identity. Comparing
grades with zero gives
$$
 s(x)+x=0,\qquad s(h)+h+s(x)x=0 .
$$
Thus $x\in X$ and $s(h)+h=x^2$. Put $u=h-x^2/2$.
It has degree two, is real, and $s(x^2)=(-x)^2=x^2$ gives $s(u)=-u$.
Consequently $u\in Z$ and $y=n(x,u)$. Conversely the product
formulas for the chart show $C(n)=n$ and $s(n)n=ns(n)=1$. Its
corner is of degree two. Injectivity of the chart gives exactly
one pair. Subtracting $s(y)$ from $y$ recovers $2(x+u)$ because
$s(n(x,u))=n(-x,-u)$ has the same quadratic correction.
Thus the skew part reads the sum of the coordinates by a real
linear formula on matrices. These arguments include an absent
middle block, either zero subspace and the empty index set.

## Pushforward under the matrix chart

Give the ambient matrices and each of the two real subspaces
their Borel structures. The finite matrix topology is the topology
on a finite product of finite products of $\mathbf C$. This space
is second countable and the subspaces are second countable with their
induced topologies. It follows that addition is measurable on each
subspace with the product measurable structure. The coordinate
projections to the ambient space are continuous. Matrix products
are continuous by the finite entry sums, so the chart $F(x,u)=n(x,u)$
is continuous. Second countability identifies the product Borel
structure, hence $F$ is measurable. Left and right multiplication
on the ambient space by a fixed matrix are also continuous.

Let $\lambda=\mu\otimes\nu$ for s-finite additive left invariant
measures on $X,Z$. In the application take additive Haar measures.
For a measurable transformation $T$ of the ambient space, suppose
$$
 T(F(x,u))=F(a+x,t(x)+u)
$$
with fixed $a\in X$ and measurable $t:X\to Z$. The triangular
transformation on the right preserves $\lambda$ by the
[one-step lemma](../../../CombUnipotent/LeviExtension/InducedRadicalStep.lean).
Indeed its base translation preserves $\mu$ and for each $x$ the
corner translation preserves $\nu$. Composing pushforwards gives
$$
           T_*F_*\lambda=(T\circ F)_*\lambda=F_*\lambda.
$$
No comparison to ambient Lebesgue measure is involved.

For a matrix satisfying the upper isometry equations take its
coordinates $(a,b)$ as above. For multiplication on the left take
$t(x)=b+p(a,x)$ and for multiplication on the right take
$t(x)=b+p(x,a)$, where $p$ is the half commutator. The bracket lies
in $Z$ by the real skew identities. Each of these two *shifts* is
continuous into $Z$ by the subspace topology, since its underlying
matrix is a constant plus a fixed real multiple of a difference
of products. The required equation is the chart law, using
commutativity of addition in both coordinates for the right action.
It follows that the same pushed measure is invariant on both sides
under every such matrix.

This proves the claim in the defining matrix space under the stated
grading and transpose hypotheses. Identification with each actual
parabolic, passage to a central cover, the diagonal determinant
and the induced module comparison remain separate.

[Diagonal extraction](levi-diagonal.md) recovers the three factors also for upper isometries with arbitrary diagonal.
