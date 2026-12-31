# A closed image test for the actual smooth actions

[JAMS 7.8](https://doi.org/10.1090/jams/1082) ·
[#3](https://github.com/jiajunma/unipotentrepn/issues/3) ·
[the compact projection argument](../../src/chapters/written_givenform.tex)

We use a fixed finite list of compact projections on the **given**
Fréchet space. The estimate below works with operator norms on a
small neighbourhood of the identity. It imposes no unitary norm
or Hilbert realization on the action to which it is applied.

## B1. Finite detection

Let $G$ be real reductive, $K$ a maximal compact group. We use
the Cartan splitting $\mathfrak k+\mathfrak p$, invariant under
all of $K$, and a real invariant form $B$ negative on $\mathfrak k$
and positive on $\mathfrak p$, with the summands orthogonal.
Use the Killing form on the semisimple part. On the centre
use the corresponding signed sum of invariant definite metrics
on the two parts. This is allowed since the connected group
fixes the centre and the compact representatives of components
preserve that splitting. On the semisimple part $\operatorname{ad}X$
has adjoint $-\operatorname{ad}\theta X$ for the positive metric
$-B(\cdot,\theta\cdot)$, by invariance. The involution $\theta$
has signs $+,-$ on the two parts. Take an orthonormal list $Y_j$
for the positive metric and use $K_j$ for the compact sublist.
For heights use a continuous bi-compact-invariant symmetric
submultiplicative $H\ge1$ for moderate growth. One can take the
maximum of the two adjoint operator norms, one and the exponential
of the norm of the split central coordinate, the latter using
polar decomposition on the abelian quotient. Indeed the latter
coordinate adds up to the compact component action, and on
$\exp\mathfrak p$ the largest absolute adjoint eigenvalue of
its logarithm is a norm on the semisimple summand. This height
bounds and is bounded by powers of the usual exponential Cartan
height up to constants. On the matrix groups we may equivalently
use a submultiplicative power bound from the defining matrices
and their inverses.

Let $F$ be a smooth Fréchet action of moderate growth whose
compact-finite pair $M$ has finite length. We recall why the
compact projections used here suffice. For a compact Lie group
take positive symmetric continuous probability bumps about one.
Left translates of finite-dimensional coefficient spaces
approximate these bumps in $L^1$. Here are details of this
approximation. Right convolution by each bump on $L^2$ is
self-adjoint, commutes with left translations and is compact.
Approximate its continuous kernel uniformly by rectangular
step kernels from fine finite measurable partitions. Its range
is contained in the closed span of its finite-dimensional
nonzero eigenspaces. Indeed a nonzero restriction to the
orthogonal complement has a unit eigenvector of absolute
eigenvalue its norm. For a self-adjoint operator the supremum
of the absolute diagonal values is its norm, by polarizing
on unit pairs with phases chosen to make the cross term real.
A maximizing sequence, after selecting a sign, differs from
its image divided by that signed norm by a sequence tending
to zero, by expanding the squared norm. Compactness supplies
a converging subsequence. Compactness also forces finite
multiplicities. The nonzero eigenvectors are continuous by
convolution. In a finite-dimensional translation space they
are matrix coefficients by evaluation at the identity, and
smooth by smoothing with smooth bumps, whose images span
that space by approximation. Since the convolutions converge
to the identity on continuous functions, this proves the
asserted approximation by Cauchy–Schwarz. Integrate the
action against the approximants. Orbit seminorms on the
compact group are bounded, and the images are compact finite.
Thus compact-finite vectors are dense, also in every closed
compact subspace. Orthogonal decomposition on finite spans,
or averaging a linear map between two irreducibles and taking
its trace, gives the projections
$e_E=\dim E\int_K\overline{\chi_E(k)}\,\pi(k)\,dk$.
These character tests separate vectors by the same approximation.
Integration of continuous compactly supported vector functions
throughout uses completeness and the seminorm bounds on Riemann
sums.

For each full invariant homogeneous polynomial $P$ on the
dual Lie algebra, its symmetrization is central and
$K$-invariant. It satisfies a monic relation on $M$. Indeed
on any simple subquotient it acts by a scalar by the
countable-dimensional argument of [W1](quotients.md).
The product over a composition series kills $M$, hence also
$F$ by continuity. We use the adjoint power traces on the
semisimple part through its dimension. On the real central
part take the positive squared norm extended as a quadratic
polynomial and, when testing complex zeros, the coefficients
of the products of $t-\ell$ over the finite component orbit
of each basis linear function $\ell$ on that part. A common
complex zero has zero central coordinate and nilpotent adjoint,
by the characteristic polynomial and the power traces.

For clarity, finite multiplicities also follow from these
relations. Filter $M$ by words from a finite compact
generating space, obtained by lifting generators of the
successive simples. Each simple is generated by a nonzero
compact span. The associated graded is finite over the
polynomial algebra on the complex noncompact slice and
powers of the preceding leading polynomials kill it.
Every homogeneous compact invariant of positive degree
vanishes on the common zero set there. In fact for a point
$A\in\mathfrak p_{\mathbf C}$ in that set, minimize the norm
of $\operatorname{ad} A$ in the closure of the orbit under
$\exp(i\mathfrak k)$ and its products, using the zero central
part. At a minimizer write $M_0=\operatorname{ad}A_0$. The
Hermitian commutator $[M_0,M_0^\dagger]$ lies in
$\operatorname{ad}(i\mathfrak k)$ since $A_0$ is in the
complex noncompact space and $M_0^\dagger=\operatorname{ad}
\overline{A_0}$. Differentiation along it gives twice its
squared norm, hence zero. Normal nilpotence gives $M_0=0$.
The polynomial is unchanged along these exponentials by
complexifying the infinitesimal invariance. Thus it takes
its value at zero. By the polynomial zero test, powers
of a finite generating set of positive invariants kill
the graded module. To see both finiteness assertions, take
finite homogeneous generators from the invariants for their
ideal and average the coefficients of an expression to induct
on degree. For a prescribed compact type tensor the graded
module with its dual. The span over the polynomial ring of
its invariants is finitely generated by invariants. Average
the coefficients once more. The result is finite dimensional
since only bounded powers of the invariant generators can
survive. Compact splittings on finite levels give the
multiplicity assertion for $M$ and hence for the projections
on $F$.

Choose $e$ a sum of finitely many type projections meeting
each simple in a composition series of $M$. Any nonzero
subpair contains a simple which injects into one of those
factors by intersecting with the series. For a Euclidean
compact-invariant norm on $eF$ and a sufficiently large $a$
put
$$
             p(v)=\sup_{g\in G} H(g)^{-a}\|e\pi(g)v\| .
$$
This is continuous by moderate growth. Its kernel is a
closed invariant subspace. If nonzero, its compact-finite
part is a nonzero subpair, contradicting the choice of $e$.
Thus $p$ is a norm with
$p(\pi(g)v)\le H(g)^a p(v)$. The zero space requires
no tests.

## B2. A bound on each compact type without positivity

For a continuous seminorm $q$ use the auxiliary norm
$$
        n(v)=p(v)+\sup_g H(g)^{-b}q(\pi(g)v)
$$
with $b$ sufficiently large. It is continuous, compact
invariant and admits locally bounded operator norms in both
directions. For a compact type $E$ put
$D_K=1-\sum K_j^2$ and $D_K|_E=d_E\ge1$. We claim that
$$
      L_n(v)=\max_j n(d\pi(Y_j)v)\le C(1+d_E)^c n(v)
                     \qquad(v\in e_E F).                       \tag{B2}
$$
Take $Z=\sum_{\mathfrak p}Y_j^2-\sum K_j^2$, the central
word of $B$, and choose $P$ monic with $P(d\pi(Z))=0$.
For any linear functional bounded by $n$, let
$f(g)=\lambda(\pi(g)v)$. With fields differentiating along
$g\exp tY$ put $\Delta=\sum Y_j^2$. Then
$$
                  P(\Delta+2(d_E-1))f=0.
$$
Indeed $Z=\Delta-2\sum K_j^2$ commutes with $D_K$ and
the compact word acts on the right vector. Pass to a
positive power of $P$ so $m=2\deg P$ exceeds half the
real dimension plus one.

Here are details of the local estimate. In an exponential
box about one the principal part at zero is the ordinary
Laplacian to the power $m/2$. For a smooth compactly
supported scalar $u$ denote by $|u|_j$ the sum of the $L^2$
norms of partials through order $j$. Then
$$
 |u|_m\le C(\|\Delta_0^{m/2}u\|_2+\|u\|_2),\qquad
 |u|_j\le C(\eta^{m-j}|u|_m+\eta^{-j}|u|_0),\quad
             0<\eta\le1,\quad j<m .
$$
For the first inequality expand the squared Laplacian norm
by integration by parts, getting the sum of squared
order-$m$ partials with their positive multinomial weights.
For the interpolation let $b_j$ be the largest norm of a
partial of exact order $j$. Moving one derivative gives
$b_j^2\le b_{j-1}b_{j+1}$, hence $b_j\le
b_0^{1-j/m} b_m^{j/m}$ by convexity, with the zero case
immediate. Rescaling and weighted arithmetic means give
the second inequality and bound the intermediate terms in
the first. We may increase $m$ at the outset to be strictly
larger than the real dimension plus one.

Shrink the fixed box so the discrepancy of the order-$m$
coefficients can be absorbed in the left side. All lower
coefficients of $P(\Delta+2(d_E-1))$ are bounded by a fixed
polynomial in $1+d_E$. Multiply $f$ by a cutoff equal to one
on the box of radius $r$, supported within $r+\delta$,
with derivatives through order $m$ bounded by $C\delta^{-m}$.
Use radii in a fixed interval $[r_0,2r_0]$ inside the chart.
Commuting this cutoff past the equation leaves derivatives of
$f$ of order at most $m-1$. The preceding estimate gives
$$
 |f|_{m,r}\le C(1+d_E)^c\delta^{-m}|f|_{m-1,r+\delta}.
$$
The second subscript restricts norms to the smaller box.
For the right hand side apply interpolation to a second
cutoff equal to one there and supported within $r+2\delta$.
Its order-$m$ norm after multiplication by $f$ is at most
$C\delta^{-m}|f|_{m,r+2\delta}$. Taking $\eta$ a sufficiently
small fixed multiple of $\tau\delta^{2m}(1+d_E)^{-c}$
gives, for any $0<\tau<1$,
$$
 |f|_{m,r}\le\tau |f|_{m,r+2\delta}
    +C\tau^{-A}\delta^{-A}(1+d_E)^A |f|_{0,2r_0}
$$
with one fixed $A$. Take $r=r_0$ initially and halve the
remaining distance to $2r_0$ at each step. Fix
$\tau<2^{-A-1}$ and iterate. The error sum is geometric
and the last term tends to zero by smoothness. Inside the
smaller box a first derivative at the origin is bounded
by $C|f|_{m,r_0}$ by applying a fixed cutoff and integrating
once in each coordinate from outside the box. The norm
$|f|_{0,2r_0}$ is bounded by a constant times $n(v)$ by local
boundedness. Take the supremum over functionals, using
Hahn–Banach on the normed space, to obtain (B2). If the
Lie algebra is zero the assertion is empty.

## B3. Local operator bounds suffice in the frequency argument

We prove
$$
      L_n(v)\le Rn(v),\quad R\ge1
       \quad\Longrightarrow\quad n(v)\le C R^s p(v).
                                                               \tag{B3}
$$
Here $v$ ranges over $F$. Let $C(R)$ be the best such ratio
without $R^s$, enlarged to at least one. It is finite for
each fixed $R$. Average on $K$ with a probability bump
supported close enough to one to give error at most $n(v)/4$
by integrating one derivative on each short compact path.
Replace the bump by a finite coefficient sum within $1/4$
in $L^1$ using B1. The result has error at most $n(v)/2$,
has $p$-norm at most $2p(v)$ and lies in a fixed finite
dimensional sum of isotypes. Equivalence there proves
finiteness.

If (B3) fails, dyadic iteration shows that $C(2R)/C(R)$
is unbounded at arbitrarily large $R$. Choose $R_i\to\infty$
and $v_i$ of $n$-norm one with $L_n(v_i)\le 2R_i$ and
$C(R_i)p(v_i)\to0$. Set $h_i=1/R_i$. On all vectors of $F$
we have
$$
                 n(u)\le C(R_i)p(u)+h_iL_n(u)
$$
by the two alternatives defining $C(R_i)$. With $Y(x)=
\sum x_jY_j$ and a smooth cutoff $\chi$ supported in a small
exponential box and equal to one near zero, define for a
Schwartz test
$$
 B_i(\phi)=\int\phi(x)\chi(h_i x)\pi(\exp(h_iY(x)))v_i\,dx,
 \qquad Q_g(\phi)=\limsup_i n(\pi(g) B_i(\phi)).
$$
Each $Q_g$ is a seminorm bounded by $C_g\|\phi\|_1$.
For fixed $g$ it is equivalent to $Q_1$ by the bounds on
$\pi(g)$ and its inverse in the norm $n$. Also
$C(R_i)p(\pi(g)B_i(\phi))\to0$ by the translate bound on
$p$ and compactness of the box.

For each real $Z_0$ integration by parts gives
$$
            h_i d\pi(Z_0) B_i(\phi) =
              -B_i(\partial_{Z_0}\phi)+o_n(1).
$$
The vector field $b(u)$ of left multiplication in the
exponential chart has $b(0)=Z_0$. Integrate its divergence
operator $-\sum\partial_j(b^j(h_i x)\,\cdot\,)$ onto the
test and cutoff. Derivatives on coefficients or cutoff
supply a factor $h_i$, and the difference of undifferentiated
coefficients tends pointwise to zero with uniform bounds.
The $n$-norm inside the remaining integral is locally bounded.
The same argument works for a word after first applying all
the divergence operators on tests. It never differentiates
a norm error. Apply the two-alternative bound above to
$\pi(g)B_i(\phi)$ and move the derivatives through $\pi(g)$.
This gives
$$
 Q_g(\phi)\le\max_j
             Q_g(\partial_{\operatorname{Ad}(g^{-1})Y_j}\phi).
                                                               \tag{B3a}
$$
All iterations of this estimate use the **same** $g$.
For each homogeneous invariant $P$ of degree $j$ in B1,
let the monic relation of its symmetrization have degree
$k$. Multiply the relation on $B_i(\phi)$ by $h_i^{jk}$.
Only the leading word symbol survives, so
$Q_1(P(-\partial)^k\phi)=0$.

Use inverse Fourier integrals of smooth compact frequency
tests, with kernel $(2\pi)^{-\dim G}e^{i x\cdot\xi}$.
These tests and their derivatives are rapidly decreasing
by repeated integration by parts. Where an invariant is
nonzero, divide the frequency test by the corresponding
power of its multiplier to get $Q_1(\phi)=0$. For a remaining
real covector use $B$ to identify it with $A$ in the real
Lie algebra. Its centre is zero and its adjoint is nilpotent.
Minimize the adjoint norm on the real orbit closure as in B1.
Here $[\operatorname{ad}A_0,(\operatorname{ad}A_0)^\dagger]$
is an adjoint of a real letter by the Cartan involution,
so the same minimum argument gives zero. The adjoint is
injective on the semisimple summand. There is consequently
a fixed $g$ with all
$|\xi(\operatorname{Ad}(g^{-1})Y_j)|<1/2$, also in a
neighbourhood of the covector. Iterate (B3a) on a test
supported there. A product of $k$ resulting frequency
factors times that test has derivatives up to order
$D=\dim G+1$ bounded by $C_{g,\phi}(1+k)^D 2^{-k}$,
by choosing the differentiated factors. Integration by parts
$D$ times in a largest coordinate for $|x|\ge1$ bounds
the inverse integral by this constant times a fixed
integrable weight. Thus $Q_g(\phi)=0$ and $Q_1(\phi)=0$.
A finite smooth partition of unity on the compact frequency
support, obtained by normalizing bumps by their positive
sum, gives vanishing for all such inverse integrals.

Choose a frequency test with value one at zero, so that
$\int\phi=1$. To verify the normalization insert
$e^{-t|x|^2/2}$ in this integral. Integrating first in
$x$ gives the probability Gaussian of variance $t$ by
the one-variable Gaussian integral and integration by
parts in its frequency derivative. Let $t$ decrease to
zero. Take $\phi_\epsilon(x)=\epsilon^{-\dim G}
\phi(x/\epsilon)$, still such an inverse integral.
On the support of the cutoff the $n$-distance of the
translated $v_i$ from $v_i$ is bounded by $C\sum|x_j|$,
integrating the derivative along the small exponential
using $h_i L_n(v_i)\le2$ and the uniform operator bound.
The cutoff error tends to zero by dominated convergence.
Hence $\limsup_i n(B_i(\phi_\epsilon)-v_i)\le
C'\epsilon$, contradicting $Q_1(\phi_\epsilon)=0$.
This proves (B3). For dimension zero take the finite
compact group itself.

## B4. Seminorms on the image

On an individual compact type B2 and B3 give
$$
                 q(v)\le C d_E^s p(v)\qquad(v\in e_E F).
$$
For a finite list of compact types with $d_E\le T$, the
sum of squared dimensions grows at most polynomially in
$1+T$. Here is a direct proof. Use the span of their
matrix coefficients with its compact $L^2$ norm. Its
dimension is that sum by averaging the rank one matrix
maps between types. Each compact letter has operator
norm at most $\sqrt T$ by compact skew adjointness.
Every first derivative supremum in a finite set of
charts is bounded by $C(1+T)^b$ times the $L^2$ norm.
Indeed use smooth cutoffs and integrate the mixed
derivative as in B2, expressing each chart derivative
by the compact letters with smooth coefficients.
A grid in these boxes of mesh $c(1+T)^{-b}$ with
$c$ sufficiently small detects every nonzero function
in the span. A function vanishing on the grid has
supremum at most half its $L^2$ norm by integration
along straight segments. The grid cardinality proves
the polynomial bound, uniformly over all finite lists.
In dimension zero use all points. Hence the series
of $d_E^{-m}(\dim E)^2$ is summable for large $m$.

Compact invariance gives
$p(e_E w)\le(\dim E)^2 p(w)$. Apply this to $D_K^m v$,
sum the single-type inequality and use the preceding
bound with $m$ large. On finite sums and hence by density
and continuity on $F$ we get
$$
                         q(v)\le C' p(D_K^m v).                \tag{B4}
$$
In particular let $T:F\to W$ be an injective continuous
intertwiner into a smooth Fréchet action. If
$p(v)\le q_W(Tv)$ for a continuous seminorm on $W$,
then $T$ is a topological embedding by (B4) and
continuity of the compact derivatives on $W$. Its
image is closed, since a converging sequence in the
image pulls back to a Cauchy sequence in the complete
space $F$. When $W$ has moderate growth the required
bound always holds for large $a$. Indeed the norm on
the finite-dimensional $T(eF)$ is controlled by a
continuous seminorm on $W$, by finite-dimensional
separation. Use that seminorm after the continuous
projection $e$ and apply moderate growth to $Tv$.

## B5. Detecting surjectivity with the reciprocal pairing

Now let $F^\vee$ be the given paired action of moderate
growth, with nondegenerate continuous invariant bilinear
pairing. Assume $W$ pairs continuously and invariantly
with $F^\vee$, nondegenerately, and the restriction
along $T$ is the given pairing. Separation itself gives
injectivity and equivariance of the continuous linear
map $T$. For each finite compact projection the two
paired spaces for the dual types in $F,F^\vee$ pair
perfectly. Projecting in the opposite slot isolates
exactly the dual projection without changing the
pairing. The same test injects each type of $W$ into
the dual of that finite space, and $T$ already fills
it. Thus $T(F)$ contains the compact-finite vectors
of $W$ and is dense.

To prove closedness without any growth hypothesis on
$W$, choose a finite basis in the reciprocal types
testing $eF$. Express $\|e\pi(g)v\|$ up to a fixed
constant by the maximum of the absolute pairings of
$Tv$ against their translates by $g^{-1}$. By continuity
of the pairing and moderate growth on $F^\vee$, this
is bounded by $H(g)^a q_W(Tv)$ with fixed seminorm
and sufficiently large $a$. Use B4. Thus $T$ is onto
with continuous inverse, proving Lemma 7.8 on the
given actions.
