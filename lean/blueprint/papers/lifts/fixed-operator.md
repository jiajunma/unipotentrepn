# A single finite-rank operator for the compact approximation

[Compact test in (UF3)](../../src/chapters/written_givenform.tex) ·
[Fixed-radius step P1](projection.md) ·
[Formal task #809](https://github.com/jiajunma/unipotentrepn/issues/809)

The argument below constructs one bounded **linear** operator
for each radius. It uses only projection to a closed subspace
of a finite sum of copies of the given Hilbert space, a finite
cover and scalar inequalities on finite convex combinations.
In particular it gives the approximation needed before the
dyadic alternative without a vector-valued integral.

## F1. Project a rank-one map to the intertwining space

Let $U$ act unitarily on a complex Hilbert space $V$ and
let $T$ be a unitary action of the same group $K$ on a
finite-dimensional space $W$. Write $\mathcal H(W,V)$
for linear maps with squared norm $\sum_i\|A e_i\|^2$
on an orthonormal basis. This is a Hilbert space, a
finite sum of copies of $V$. Precomposition with a unitary
matrix preserves that sum by expanding and using row
orthogonality. Therefore
$$
          k\cdot A=U(k)A T(k)^{-1}
$$
is a unitary action, with closed fixed subspace exactly
$\operatorname{Hom}_K(W,V)$. Let $\Pi_V$ be orthogonal
projection onto that subspace. Evaluation at $v\in W$ is
bounded by $\|v\|$ times the displayed norm, by expanding
in the basis and applying Cauchy–Schwarz.

We recall the convexity fact in the required simultaneous
form. For any vector of a unitary representation its
orthogonal projection to the fixed space lies in the
norm closure of the finite real convex combinations of
its translates. Indeed take the infimum of squared norms
on that convex hull and choose a minimizing sequence.
The parallelogram identity at midpoints shows this
sequence is Cauchy. Its limit is the unique minimizer
in the closure by the same identity. The group permutes
the closure isometrically, so this vector is fixed.
Pairing against any fixed vector is constant on the
closure, proving the orthogonal projection assertion.
The same minimum argument on a translate of a closed
subspace gives the ordinary orthogonal projection.
To verify this, vary by real and imaginary multiples
of each vector of the subspace to get orthogonality. This characterization
gives linearity and the norm bound one.

Use the trivial group action on $\mathbf C$ and let
$\ell:W\to\mathbf C$ be linear. For each $w\in V$ define
$A_w(u)=\ell(u)w$. Apply the convexity fact to the **pair**
$(\ell,A_w)\in\mathcal H(W,\mathbf C)\oplus\mathcal H(W,V)$.
The projected pair is $(\Pi_{\mathbf C}\ell,\Pi_V A_w)$
because the action is diagonal. Thus a single sequence
of finite convex combinations approximates both maps,
with identical weights and group elements at each step.
The sequence may depend on $w$. The scalar projection and
the operator $w\mapsto\Pi_V A_w$ do not depend on these
choices. The latter is bounded linear since
$\|A_w\|=\|\ell\|\|w\|$ in the displayed Hilbert norms.

## F2. A scalar coefficient and a finite cover

Assume now that $K$ is compact with a continuous faithful
unitary representation $D$ of dimension $n\ge1$. A trivial
line can be added if necessary. Set
$$
 b(k)=\tfrac12+\frac{\operatorname{Re}\operatorname{tr}D(k)}{2n}.
$$
Then $0\le b\le1$ by unitarity, and
$4n(1-b(k))=\|D(k)-1\|_{\rm HS}^2$, so equality to one
forces $k=1$. The inverse has the same value.
For an identity neighbourhood $O$ choose $0\le a<r<1$
with $b(k)\le a$ outside $O$. Take $O$ open, shrinking
it if necessary, and use the maximum on the compact
complement or $a=0$ if that set is empty. Choose
$h_1,\ldots,h_N$ so the left translates of $\{b>r\}$
by these elements cover $K$. Here $N\ge1$.
Fix a positive integer $m$ such that
$$
                    N(a/r)^m\le 1/8 .                         \tag{F1}
$$

There are finite-dimensional unitary $T$, $v\in W$
and complex linear $\ell$ such that
$$
                \ell(T(k)^{-1}v)=b(k)^m.                      \tag{F2}
$$
For power one use
$W_1=\mathbf C\oplus M_n(\mathbf C)\oplus M_n(\mathbf C)$,
with $D(k)$ and $\overline{D(k)}$ acting by left
multiplication on the two matrix summands. Use $v_1=(1,1_n,1_n)$
and the functional
$(z,A,B)\mapsto z/2+(\operatorname{tr}A+\operatorname{tr}B)/(4n)$.
This avoids taking a real part inside a complex linear
functional. For power $m$ use the tensor powers of all
three data. Equivalently index rows by words of length
$m$ in an orthonormal basis, and use products of matrix
entries, coordinates and dual coordinates. Row
orthogonality, the product law and (F2) each follow
by factoring a finite sum into its $m$ separate sums.
No completed tensor product is involved.

Put $c=(\Pi_{\mathbf C}\ell)(v)$. For any finite convex
combination of translates of $\ell$ its value at $v$ is
real in $[0,1]$ by (F2). Its sum of values at $T(h_j)v$
is at least $r^m$, since for each translate indexed by $k$
these values are $b(h_j^{-1}k)^m$ and the translates cover.
Pass to the projection by F1. The projected functional is
invariant, so each of the $N$ values is $c$. Thus
$$
                 1\ge c\ge r^m/N>0,\qquad a^m\le c/8.         \tag{F3}
$$
All scalars used to choose this one test are independent
of the vectors to be approximated.

## F3. Bounds from simultaneous convex combinations

Let $p$ be a seminorm on $V$ with $p(w)\le\|w\|$ and
$p(U(k)w)\le p(w)$ for $k\in K$. Define the bounded
complex linear operator
$$
                 B w=c^{-1}(\Pi_V A_w)(v).                    \tag{F4}
$$
For every vector one has
$$
                 \|Bw\|\le\|w\|,\qquad p(Bw)\le p(w).           \tag{F5}
$$
For every $w$ with $\|U(k)w-w\|\le\|w\|/4$ on $O$ one has
$$
                         \|Bw-w\|\le\|w\|/2.                 \tag{F6}
$$
To prove all three bounds evaluate the simultaneous
combinations in F1 at $v$. With nonnegative coefficients
$\alpha_i$ of sum one, their values are
$$
    d=\sum_i\alpha_i b(k_i)^m,\qquad
    z=\sum_i\alpha_i b(k_i)^m U(k_i)w.
$$
Thus $\|z\|\le d\|w\|$ and $p(z)\le d\,p(w)$. In the
last assertion subtract $dw$ before passing to the
limit. By the small translation bound inside $O$ and
the bound $2\|w\|$ elsewhere,
$$
                \|z-dw\|\le(d/4+2a^m)\|w\|.
$$
Pass to $(c,cBw)$ using continuity of evaluation and
$|p(x)-p(y)|\le\|x-y\|$. Divide by $c$ using (F3).
This proves (F5)–(F6) even for $w=0$.

## F4. The common finite-dimensional image

Assume the restriction to $K$ has finite multiplicities.
Then $\operatorname{Hom}_K(W,V)$ is finite dimensional.
Indeed split $W$ by orthogonal complements into finitely
many simple unitary summands. The intertwiners are the
finite sum of the corresponding multiplicity spaces.
If finite multiplicities are stated only for continuous
compact types, use the continuous representation in F2.
Equivalently the [FiniteTypes](../../../CombUnipotent/Analysis/ThetaCompactTypes.lean)
condition immediately bounds the images of all these
maps in a single finite-dimensional space.

By (F4) the range of $B$ lies in the image of
$\operatorname{Hom}_K(W,V)$ under evaluation at the
**fixed** $v$. It also lies in the compact-stable space
$E$ spanned by the values of all these maps on the
whole of $W$. This latter space is finite dimensional
by taking the images of bases of the two spaces. These
statements concern one common space for every $w$.
In particular they do not follow from compact
finiteness of each individual $Bw$ alone.

If $p$ is separating and $E\ne0$, its minimum $\mu$
on the Hilbert unit sphere of $E$ is positive by
continuity and compactness. For every $w$ in (F6),
$$
                 \|w\|\le 2\|Bw\|\le (2/\mu)p(w).             \tag{F7}
$$
For $E=0$ all these $w$ are zero and the constant
one works. The argument up to (F6) did not require
finite compact multiplicities or separation by $p$.

## F5. Application at each radius on the given unitary group

Use the specified compact group, the given irreducible
strongly continuous unitary action with finite compact
multiplicities, and the height and nonzero projection
of [the weighted test](../../../CombUnipotent/Unitary/UFTestModel.lean).
The matrix compact factors act faithfully on the defining
space in the linear cases. For the square-root covers
include the extra sheet coordinate as in C8. The
determinant root on the compact preimage works also
for the determinant cover. For the rank-zero two-element
group use the sign line.
A compact group on a positive space has unitary matrices
in an orthonormal frame. Thus F2 applies to the full group.
For the height $H$ of chapter 30, the supremum norm
$p$ of P1 is invariant on $K$ by the bijection
$g\mapsto gk$ and $H(gk)=H(g)$. This uses the
unitary compact frame on both the matrix and its
inverse. In fact $H(k)=1+2n_0$ for defining dimension
$n_0$, so a lemma requiring $H(k)=1$ alone would
not give this step. The norm is dominated by the
Hilbert norm and separating by irreducibility.
The common kernel
of the translated test is closed and invariant, and the
nonzero projection prevents it from being the whole space.

Fix $R\ge1$. In a real Lie basis $Y_j$ put
$L(w)=\max_j\|dU(Y_j)w\|$ on smooth Hilbert vectors.
Take $O$ in the compact exponential chart so every point
has the form $\exp Z$ with $Z=\sum_j z_jY_j$ and
$\sum_j|z_j|\le1/(4R)$. The exponential on the compact
Lie algebra has identity differential at zero, so such
a neighbourhood exists for this basis of the ambient
real Lie algebra. For a discrete compact use $\{1\}$.
For $L(w)\le R\|w\|$, the derivative on the path
$U(\exp(t Z))w$ has norm at most
$\sum_j|z_j| L(w)\le\|w\|/4$ by linearity and
unitarity. The small translation bound follows by the
scalar mean value estimate after pairing with a unit
vector in the direction of the difference and taking
the real part. A zero difference already satisfies it.
In the empty basis case use $L=0$.

We have thus produced one finite-dimensional $E_R$
and one bounded linear $B_R:V\to V$ with range there,
(F5) for every vector and (F6) for the stated derivative
class. The choices depend on $R$ but are simultaneous
in the vector. Equation (F7) supplies the fixed-radius
bound of P1 and therefore the input to P2. The dyadic
and frequency arguments remain necessary to make the
bound polynomial in $R$.

For [compactApproxAt](../../../CombUnipotent/Unitary/UFFixedModel.lean)
take $W$ to be the smooth subspace with its inherited real
norm, $V$ the real restriction of the whole Hilbert space
and $j$ the inclusion. The witnesses are $E_R$ restricted
to real scalars and $B_R\circ j$. A finite complex spanning
list together with its multiples by $\mathrm i$ spans the
range space over the reals. The three tests are membership,
the bound by half the norm in (F6), and (F5). Thus
[compact_image_all_radii](../../../CombUnipotent/Unitary/UFFixedRadii.lean)
applies, since $p$ is nonnegative, separating, continuous
by $|p(v)-p(w)|\le\|v-w\|$, and homogeneous for positive
real scalars. The output need not be known smooth at this
point. This accounts for the separate domains in the
[fixed image argument](fixed-image.md).

## F6. Keeping the domain of the derivative

Suppose first that a dense $K$-stable subspace $M$
of compact-finite smooth vectors is given, as for the
completion in [I5](polar.md). For $w\in M$ each
combination $z$ in F3 lies in the finite-dimensional
span of its compact translates. This span is closed
in the Hilbert space, so $B_Rw\in M$. Since $B_R$
is bounded, $B_R M$ is dense in $B_R V$. It is a
linear subspace of a finite-dimensional space by F4,
hence closed. In particular **every** $B_Rw$ lies in
$M$ in this case, even if $w$ has no derivatives.

The dyadic tests only need smooth input. Even without
the additional density assumption, $B_R$ takes smooth
vectors to smooth vectors. For a fixed smooth $w$ the
orbit functions $g\mapsto U(gk)w$ depend continuously
on $k\in K$ with values in smooth functions of $g$
on a small closed coordinate box about one. Use the
seminorms of uniform convergence of each finite order
of derivatives there. Indeed the orbit of $w$ is
smooth, multiplication is smooth and every such
derivative is uniformly continuous on the product
of the box and $K$. Their family is compact in
each of these norms. For a fixed order, approximate
the family by a finite net. Nonnegative combinations
of mass at most one are approximated to the same
accuracy by combinations of this net, a compact
simplex image. Thus these combinations are totally
bounded in each order. The sequence of combinations
from F3 has a diagonal subsequence converging uniformly
with derivatives of every order. The uniform limits
have the indicated derivatives in the interior, by
integrating first derivatives along coordinate
segments and then inducting on order. Its pointwise
limit is $g\mapsto c U(g)B_R w$ by the Hilbert space
limit and boundedness of each $U(g)$. This proves
smoothness near one, hence everywhere by translation.

Use the smooth subspace with its inherited Hilbert
norm as a real normed vector space for the dyadic
argument. There $p,L$ are defined on every vector
and are absolutely homogeneous. The restriction
of $B_R$ has finite-dimensional image in this
subspace and (F5)–(F7) still hold. If a smaller
test space is desired in the first case, one may
take the finite-dimensional range itself inside $M$.
This application needs neither completeness of the
smooth subspace in the Hilbert norm nor values of
$L$ on nonsmooth vectors.
