# The flag as a tuple of orthogonal projections

[JAMS A-9.5 #689](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[Modulus comparison](modulus-comparison.md) ·
[The compact flag interface](../../../CombUnipotent/Analysis/OpenCellCompactIwasawaFlag.lean)

## The projection determined by a frame

Work with finite complex matrices in the positive Hermitian metric of
the defining space. Write $W(A)$ for the image of a rectangular matrix
$A$ acting on columns. If this action is injective, put
$$
             H_A=A^\dagger A,\qquad
             D_A=A H_A^{-1} A^\dagger .
$$
The Gram matrix is positive definite, since its quadratic form on a
nonzero $x$ is the strictly positive squared norm of $Ax$. In particular
it is invertible. The inverse is self-adjoint by taking adjoints of the
inverse identities. Consequently $D_A$ is self-adjoint. Multiplication
on the right by $A$ gives $D_A A=A$ by cancellation of $H_A$. Every
value of $D_A$ lies in $W(A)$ by the leftmost factor. Conversely $D_A$
acts identically on every $Ax$. This proves that its image and fixed
space both equal $W(A)$ and that it is idempotent.

For any other injective frame $B$ in the same ambient space, even with
a different column type, $W(B)\subseteq W(A)$ implies $D_A D_B=D_B$
by applying this fixed-space test at each column input. If the images
agree we also have $D_B D_A=D_A$. Taking adjoints of the first identity
gives $D_B D_A=D_B$, hence equality of the projections. Equality of the
projections gives equality of images by the preceding calculation.
All assertions include empty frames. Their image is the zero subspace.

## The group quotient and compact representatives

Let $r:J\to M_n(\mathbf C)$ be a continuous multiplicative representation
of the specified topological group, with $r(1)=1$. Use finite frames
$E_j$ with injective column maps for the successive planes of the flag.
The column type may depend on $j$. Put
$$
          A_j(g)=r(g^{-1})E_j,\qquad
          p_0(g)=(D_{A_j(g)})_j,\qquad \Omega=\operatorname{im}p_0.
$$
The matrices $r(g)$ and $r(g^{-1})$ are mutual inverses by the group
laws. Thus the moving frame is injective. Each frame depends continuously
on $g$. Its Gram matrix has nonzero determinant everywhere. Matrix
inversion is continuous there by the adjugate formula and continuity of
scalar inversion away from zero. At a point $g$, compose
inversion at the square matrix $H(g)$ with the full map
$t\mapsto H(t)=A_j(t)^\dagger A_j(t)$ at $g$. The point of
composition is $H(g)$ by definition. Both factors in the Gram
matrix vary, and the square matrix is indexed by the columns.
Matrix multiplication, conjugate
transpose and the product topology now give continuity of $p_0$ and
of its corestriction $p:J\to\Omega$.

Use the full stabilizer $P$ of the planes, so membership of $t$ means
$W(r(t)E_j)=W(E_j)$ for every $j$. For a single frame $E$ compare
$W(r(a^{-1})E)$ and $W(r(b^{-1})E)$. Applying the bijection $r(a)$
on columns takes them to $W(E)$ and $W(r(ab^{-1})E)$ respectively.
Here the image of the column range of any matrix under left
multiplication is the column range of the product, by evaluation on
each input. Applying $r(a^{-1})$ recovers the original ranges. The
projection test and equality in the product therefore give
$$
             p(a)=p(b)\quad\Longleftrightarrow\quad ab^{-1}\in P .
$$
Neither faithfulness nor passage to a connected component is needed.
For a covering group the kernel of the defining projection is retained.

Suppose $i:K\to J$ is a continuous group map and every $g$ has a
factorization $t i(k)$ with $t\in P$. The displayed equivalence yields
$p(g)=p(i(k))$ by right cancellation, so $p\circ i$ is onto $\Omega$.
For compact $K$ the range is compact and hence $\Omega$ is compact.
For an empty list of planes $P=J$ and the tuple image is a point.
Together with continuity, positivity, compact normalization and
left covariance of the specified scalar $\delta$, these are exactly
the fields of the Iwasawa flag. The actual group factorizations, the
evaluation of $\delta$ and the section and associated-cycle comparisons
remain obligations for the classical groups.

The [three matrix levels](three-grades.md) give a coordinate law on the two real skew slices. The application to product measure is proved in words.
