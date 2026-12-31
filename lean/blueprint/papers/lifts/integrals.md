# The two convergence thresholds and the regular representation

[JAMS §§6–7](https://doi.org/10.1090/jams/1082) ·
[corrections A03–A04](../../../../papers/BMSZ_JAMS_correction.tex) ·
[radial calculation](../../src/chapters/written_spherical.tex) ·
[integral estimates](../../src/chapters/written_paintednorm.tex) ·
[the prescribed pairing](forms.md)

## I1. The first quotient

Use the paired version of (PI3). In the first slot of the matrix
coefficient put the given source action, in the second its given
partner, and evaluate the specified bilinear form. Write $N,n$
for target and source complex dimensions, $\nu,\nu'$ for their
constants in (PI1), $c=1,2$ in ordinary and starred type,
$a=c/2$, $b=c^2$ and $\delta=2c$. Use $\Psi,\Xi$ of the actual
group and full compact preimage. By (XI2), (XI9) and the product
of hyperbolic cosines, the bound by a radial polynomial times
$\Psi^\mu\Xi$ is equivalent to (PI3), with possible changes of
the polynomial and constant. For $G_{s'}$ compact the sum of
radial variables is zero, so every order is available. For a
trivial scalar source take order $-\nu'$ by 6.3. The ordinary
convergence condition then holds if $N>2\nu'$. This scalar
is in the required sector on a linear source.

Multiply by the oscillator bound (PI4) and use the Haar estimate
in (PI2). The integration of the minima in (PI6) works for
bilinear pairings and with unrelated continuous seminorms on
the two spaces. With $D=\mu+N-\nu'>0$ the answer has order
$n-\nu-L(D)$ with $L(D)=\max(\delta-D,0)$. The estimate on
completed tensors follows by the defining infima of the
projective seminorms. In detail the map of pure tensors into
integrable functions has that product bound in $L^1$, so extends
by completion. For convergent approximations by finite tensors
the pointwise integrands converge by continuity at each group
element, and an $L^1$ convergent subsequence converges almost
everywhere. Thus the extended integral is still the stated one.

Separate translations on the two source factors preserve the
integral by left and right invariance. Consequently it kills
the closed spans of source differences in both arguments.
The target preserves it by commutation and the oscillator
pairing. Passing to the left and right closed radical quotients
gives a continuous nondegenerate invariant pairing. Its order
bound follows by taking infima over representatives separately
in each variable. Quotients by closed subspaces of these
Fréchet spaces are Fréchet. For completeness one may lift a
rapidly Cauchy subsequence using the first $j$ defining
seminorms with successive errors $2^{-j}$ and sum the lifts.
The quotient maps are open and the actions smooth as in W5.
Both compact-finite modules have finite length by V6 on
the two pairings, using the contragredient oscillator on
the right. To see the latter statement directly conjugate
the right space and its oscillator. The conjugate oscillator
is then the original unitary model and the same compact and
Lie tests apply.

For moderate growth of the action on the quotient only the
oscillator needs testing. Its Schwartz topology is given
by the $L^2$ norms of Heisenberg words. One direction follows
by integrating with a sufficiently high polynomial weight.
For the other, on every translated unit cube bound a function
by the sum of the $L^2$ norms of its mixed first derivatives
including order zero on a slightly larger cube. Multiply by a
translated cutoff and integrate once per coordinate. Apply this
to all polynomial multiples of derivatives. The Heisenberg
letters generate exactly these words. Unitary covariance
transports each letter by the inverse linear change, whose
entries have polynomial growth in the defining matrices and
inverses. Tensor with the unchanged source space and pass
to quotient seminorms. This proves all the assertions needed
to apply the same argument at the next step.

## I2. Simultaneous compact approximation

For a unimodular second countable locally compact group write
$\lambda$ for left translation on $L^2$. For a unitary $\tau$
use weak containment in the following form. On every compact
set, for every finite tuple $v_i$ the matrix
$(\tau(g)v_j,v_i)$ is uniformly approximable by matrices
$$
       \sum_l(\lambda(g)w_{lj},w_{li}),
       \qquad w_{li}\in C_c(G)
       \tag{I2}
$$
with a single finite list of indices $l$. We show that (PI7)
for all Hermitian convolution matrices implies this version.

First if $h$ is such a matrix and $\lambda(h)\ge0$, put
$z=\|\lambda(h)\|$ and apply (PI7) to $-h$. The resulting
bound $\|zI-\tau(h)\|\le z$ implies $\tau(h)\ge0$.
If the desired matrix on a compact set $C$ lies outside the
closed convex cone of (I2) in the uniform norm, choose a
continuous real linear functional $L$ nonnegative on the
cone and negative on that matrix by separation. We give
the smoothing detail that makes the test a convolution
matrix rather than a measure.

Choose a nonnegative continuous compactly supported
mass-one function $p$ in a sufficiently small neighbourhood
of one. Replace each vector of any tested tuple by its
$p$-average. The strict negative test persists for the given
tuple by strong continuity and unitarity, uniformly in $g$.
The test stays nonnegative for the regular tuples since
$p*w$ is again continuous and compactly supported. For any
unitary action $\sigma$, the new coefficient at $g$ is an
integral of the old coefficients at $x$ with kernel
$$
 k(g,x)=\int_G p(y)p(g^{-1}yx)\,dy .
$$
Indeed $x=y^{-1}gz$ in the average over $y,z$.
This kernel is real continuous and, for $g\in C$, supported
in one compact set of $x$. Applying $L$ entry by entry to
$k(\,\cdot\,,x)$ and $i k(\,\cdot\,,x)$ gives continuous
compactly supported real weights on the real and imaginary
parts of each coefficient. Commuting $L$ past the integral
uses uniform approximation by finite sums on the compact
product. Combine the weights into a complex matrix $h$ so
that the test is the real part of the quadratic form of
$\sigma(h)$ on the tuple, using the negative imaginary
weight for a form linear in the first variable. Replace it
by $(h+h^*)/2$, with $h^*_{ij}(x)=\overline{h_{ji}(x^{-1})}$.
Positivity on regular tuples implies $\lambda(h)\ge0$ by
density and the integral norm bound. This contradicts the
negative test on the given tuple. Compactly supported
continuous functions are dense here by compact truncation
and regular approximation of indicators by continuous
cutoffs. This proves (I2).

## I3. The spherical weight on a general group

For 6.16 use the given real reductive group with maximal
compact $K$, Cartan involution and Iwasawa factorization
$G=BK$, $B=AN$ closed. The modular character is trivial
on $K$. Since it is unchanged by every continuous
automorphism, the Cartan involution shows that it is
trivial on the noncompact factor too, which the involution
inverts. This proves unimodularity. Write $x=\beta(x)\kappa(x)$
in the unique product $BK$. This is a homeomorphism since
the inverse image of a compact set $C$ lies in the compact
$(CK\cap B)\times K$ and is closed. With $dk$ of mass one,
Haar measure is a constant times $db\,dk$ in these coordinates.
Indeed it is invariant under the transitive action of
$B\times K$ by left and inverse right translation, so pulls
back to a Haar measure on that product.

Write $m(b)$ for the factor in
$\int f(yb)\,dy=m(b)\int f(y)\,dy$ on left Haar measure
of $B$. In $an$ coordinates this is $e^{2\rho(\log a)}$
by conjugation on the positive root spaces. By right
invariance on $G$ the operators
$$
 (U(x)F)(k)=m(\beta(kx))^{1/2} F(\kappa(kx))
$$
are unitary on $L^2(K)$. To check the norm apply the product
measure formula to $u(b)|F(k)|^2$ for $u$ of integral one.
The product law follows by uniqueness of the two factors.
The spherical integral is $(U(x)1,1)$, since
$\log a(\beta(kx))=-H(x^{-1}k^{-1})$ in $KAN$ notation
and this real coefficient is unchanged by inversion.
Consequently $\Xi$ is positive, bi-compact, inversion
invariant and satisfies
$$
                \int_K\Xi(xky)\,dk=\Xi(x)\Xi(y)
$$
by the projection onto constants. This uses the defining
factorizations only and includes compact components.

## I4. Positivity using only the second compact family

Let $\sigma,\tau$ be continuous unitary actions as in
6.16, with $\tau$ weakly contained in $\lambda$.
Use any finite $u_i$ in $\sigma$ for which all
$B_{ij}(g)=(\sigma(g)u_j,u_i)$ satisfy
$\int |B_{ij}(g)|\Xi(g)\,dg<\infty$.
Take $v_i$ compact finite in $\tau$.
Use the sum $P$ of the character projectors of their finitely
many types. Here the density for type $E$ is
$\dim E$ times its conjugate character with Haar mass one.
Averaging a map of two simple compact modules gives zero
for inequivalent modules and normalized trace times identity
for identical ones, by taking an eigenvalue. Applying this
to matrix entries shows that $P$ fixes all the chosen $v_i$,
and the density is self-adjoint for convolution. Its absolute
value has a common bound $C$. Apply $P$ to each regular vector in (I2), on both sides.
The new matrices still converge uniformly on compact sets by
first using the test on $K C_0 K$ for each compact $C_0$.
Take an increasing exhaustion and errors tending to zero.
The sums of squared norms for each column are bounded by
evaluation at one. The projected functions are still continuous
of compact support.

On $L^2(G)$ one has $\|P\lambda(g)P\|\le C^2\Xi(g)$.
Indeed its absolute value on a vector is bounded pointwise by
$C^2$ times the average of $|f|$ under left translations by
$k g l$. Denote this positive averaging operator by $T$.
For $w(x)=\Xi(x)$ one has $Tw=\Xi(g)w$ and
$T^*w=\Xi(g)w$ by I3. These are pointwise integral identities.
Cauchy–Schwarz gives $|Tf|^2\le Tw\ T(|f|^2/w)$, which on
integration gives the norm bound by the adjoint identity
and Tonelli. Apply the estimate to the original approximating
tuples, choosing their errors also small at one to bound
their norms before projection. This bounds each projected
coefficient by a constant times $\Xi(g)$ uniformly, by
Cauchy–Schwarz over $l$. Thus both the limit integral and
all approximating Gram integrals converge absolutely, and
dominated convergence applies.

For a single projected tuple $w_i$ the integral of
$\sum B_{ij}(g)(\lambda(g)w_j,w_i)$ is
$$
 \left\|\sum_i\int w_i(x)\sigma(x^{-1})u_i\,dx\right\|^2 .
$$
Indeed set $g=xy^{-1}$ after expanding the coefficients
and use invariance of Haar under inversion. Compact supports
justify the double integral. Summing over the finite list
and passing to the limit proves 6.16, with no compact
finiteness on the $u_i$.

## I5. The split at overconvergence

Assume $N\ge\nu'{}^+$ and $\mu+N>\nu'{}^+$, with the
increase over $\nu'$ equal to one in source types
$B,C^*,D^*$ and zero otherwise. Suppose the left source
has the specified continuous invariant positive definite
form, and the bound is on the prescribed pairing.
If the source is compact, averaging the simultaneous
action is the orthogonal projection onto invariants
times positive Haar mass. For noncompact source take
$$
                          d=\nu'{}^+.
$$
In source types $M,C,D,B,C^*,D^*$ this is respectively
$n,n,n-2,n-1,n,n-2$. All are nonnegative and even.
Choose a nondegenerate summand of the target of that
size. In a symmetric or quaternionic Hermitian space use
orthonormal coordinates of either sign, in a symplectic
space use pairs, and for a quaternionic skew form use
orthogonal quaternionic lines. These choices exhaust
all source types, including the zero summand.

Take product Schrödinger coordinates. On the source
group the oscillator splits into the two summand
oscillators. The commuting Heisenberg actions and the
quadratic operators split, and the compact vacuum
character is the product by adding signature
differences. This also checks the case of an odd
orthogonal target. Its even summand acts through the
linear symplectic group on the source side and the
remainder retains the deck sign after pullback.
At zero summand the same statement uses the scalar
action. These checks characterize the restriction
on every component by W2.

Use the size $d$ oscillator as $\tau$. It is weakly
contained by 6.13, including $O(1,1)$. Use for
$\sigma$ the tensor of the unitary source completion
and the size $N-d$ oscillator. Test on finite source
types and polynomial waves, so the second family
is compact finite. The pairing bound applies to
$(U(g)u_j,u_i)$ by inserting $Ju_i$ from F2, since
only these finitely many fixed vectors are involved.
By (PI3)–(PI4) the resulting $\sigma$ coefficients
are bounded by
$$
 C(1+R)^l e^{-a(\nu'+\mu+N-d)R+bI(r)} .
$$
Multiplication by the Haar density and $\Xi$ leaves
a polynomial times $e^{-a(\mu+N-d)R}$, integrable
by the strict second inequality. Thus 6.16 gives
a nonnegative diagonal for every finite tensor sum.
Product polynomials are dense on the Schwartz factor
by the creation argument. For finite sums with fixed
source vectors use continuity of the integral in
these Schwartz variables. Apply F3 to obtain the
invariant positive definite continuous form on the
quotient by the original left radical. Neither the
size equality nor a positive input exponent causes
a change of dual. The radical may be the whole space.

## I6. Two orders and the scalar quotient

Use a second target of size $m$ with the common
intermediate group of size $N$. Set $E=n+m-2\nu$.
For $D,E>0$ and $D+E>\delta$, the absolute estimate
after the first integration is (PI6) multiplied by
$e^{-amT}$ from the new oscillator and by the
intermediate Haar bound. Its exponential part is at
most
$$
              e^{-a(E-L(D))T-bI(t)} .
$$
This is integrable with every radial polynomial.
The reverse order uses $D>L(E)$. Equivalently, for the
doubled oscillator take the trivial intermediate input
of order $-\nu$ and target dimension $n+m$, then
restrict the resulting estimate to the first block.
The positive logarithms of that block are merely
padded by zeros in the doubled space. The remaining
integrand including Haar density costs at most
a polynomial times $e^{-a(D-L(E))R-bI(r)}$.
The same proof allows loss $\epsilon\ge0$ for the
scalar input when $E>\epsilon$ and $D>L(E-\epsilon)$.
If the original source is compact one can increase
its order at will. If only the intermediate group is
compact its order can be increased in the reverse
calculation and the forward outer integral is compact.

For the block identifications use (RB13) with the
reversal on the first block and the vacuum characters
on both. In these coordinates the two pairings of
pure tensors are the same double integral, including
the input and output restrictions of any unitary
twist of the doubled action. Use compatible Haar
pushforwards for a finite covering quotient. The
absolute estimates just proved extend the identity
to the completed products as in I1. Here is a direct
check on the quotient operations. The completed
projective product is associative, since on a finite
tensor the defining seminorm is the infimum of sums
of products of the three seminorms, grouping twice.
Finite tensor approximations give the same completion
after completing either inner factor. For an open
linear quotient of Fréchet spaces, tensoring by the
identity and completing still gives a quotient.
Indeed on finite tensors the projective seminorm
modulo the algebraic kernel equals the projective
seminorm of the quotient seminorms by lifting each
finite decomposition to arbitrary precision. Use
increasing defining seminorms and a rapidly convergent
series of finite tensors in the target. Lift its
successive tails with summable bounds in the first
$j$ seminorms. The sums give surjectivity, with
kernel the closure of the algebraic kernel by the
same infimum equality. The seminorm computation
also gives openness. All quotients here therefore
have those actual completed tensors as representatives.
The common pairing on the representatives descends
in both orders. Its left radical is the inverse image
of either final left radical, because the right maps
are onto. This proves the isomorphism on the reduced
spaces in (7.7) with their quotient topologies and
target actions. The same argument applies to the
right radicals.

## I7. The tensor topology of the block oscillator

For an orthogonal direct sum of real symplectic frames the
product identifies the completed projective product of the
two Schwartz spaces with the Schwartz space on the product
of position spaces. Indeed use the real Gaussian and the
normalized products $h_\alpha$ of creators divided by the
square roots of the multi-factorials. Normalize the one-letter
operators to $a_j=(x_j+\partial_j)/\sqrt2$ and
$a_j^*=(x_j-\partial_j)/\sqrt2$. They are formal adjoints,
their only nonzero mutual brackets are
$[a_j,a_j^*]=1$, and the $a_j$ kill the vacuum. Moving
one annihilator through the product gives the lowering
coefficient $\sqrt{\alpha_j}$, and creation gives
$\sqrt{\alpha_j+1}$. This proves orthonormality by induction
and polynomial Gaussian density gives completeness.
Each Schwartz seminorm of $h_\alpha$ grows at most polynomially
in $1+|\alpha|$ by the word norm comparison in I1. Conversely
the coefficients of a Schwartz function decay faster than any
power, using the arbitrarily high powers of
$1+\sum a_j^* a_j$ and integration by parts.
The same holds for the double indices on a product.
Hence
$$
           f\longmapsto
              \sum_{\alpha,\beta}
                 (f,h_\alpha h_\beta)\,
                    h_\alpha\otimes h_\beta
$$
converges absolutely for every projective seminorm and is
continuous, since a sufficiently high weighted $\ell^1$
sum is bounded by one of those word norms times a convergent
scalar sum. The product is continuous by direct differentiation.
The compositions are identities on Gaussian polynomials and
then by density. This also covers an empty frame.
