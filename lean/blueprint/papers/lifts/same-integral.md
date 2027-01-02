# The conjugate quotient at each positive deletion

[The application I84–87](doubled-pairs.md) ·
[The integral and its estimates](../../src/chapters/written_paintednorm.tex) ·
[First and second maps](../../src/chapters/written_rallisbound.tex) ·
[Corrections A02–A04](../../../../papers/BMSZ_JAMS_correction.tex) ·
[#2](https://github.com/jiajunma/unipotentrepn/issues/2) ·
[#76](https://github.com/jiajunma/unipotentrepn/issues/76) ·
[#695](https://github.com/jiajunma/unipotentrepn/issues/695) ·
[#707](https://github.com/jiajunma/unipotentrepn/issues/707)

At any painted deletion the pairing can be chosen
at the start of the step. Once chosen it must give
both the positive form and the bound used in the next
step. At the second, auxiliary integral of (RB15)
only a nondegenerate quotient pairing is needed.
We keep this distinction throughout.

## I154. The right member of the pair

Let $A$ be the source, $S$ the target, of complex
defining dimensions $n,N$ respectively, in one of the
six rows of (PI9). Take the normalized action $\omega$
on their joint Schwartz space $\mathcal S$ with the
compact vacuum and Lie action of [V3–4](../ac/passage.md).
Include the input twist at the outset. On the given
smooth Fréchet test space $E$ of $A$ let $\pi$ preserve
a continuous positive definite form $(x,y)_E$, linear
in the first variable. The map into the Hilbert
completion is continuous. The group acts there by
isometries, surjective by using inverses. Every orbit
is continuous by uniform approximation of the vector
by vectors of $E$ and isometry for all group elements.
The zero space is permitted.

Take the conjugate space $\bar E$ with its conjugate
action, $f(x)=\bar x$ and
$$
              J(y,f(x))=(y,x)_E .
$$
Thus $J$ is jointly continuous, bilinear, invariant
and nondegenerate. In the convention of
[realize_apply](../../../CombUnipotent/Analysis/PositiveReal.lean)
its realization at $x,y$ is $J(y,f(x))$. With an
input twist by a unitary character $\gamma$, act
on $\bar E$ by the conjugate twist. The two factors
cancel in the invariance identity and the coefficient
against a fixed second vector acquires precisely
$\gamma(g)$. The same rule applies on all sheets.
For the wave factor $L\phi=\bar\phi$ is the map to
the conjugate oscillator, represented in the right
Schwartz model by pointwise conjugation. Use the
conjugate action there, so $L$ intertwines by
definition.

On the completed projective tensors put
$$
  V=E\widehat\otimes\mathcal S,\qquad
  V'=\bar E\widehat\otimes\overline{\mathcal S},\qquad
  C(y\otimes\phi)=f(y)\otimes L\phi .
$$
The two conjugate-linear maps respect balancing,
since moving a scalar across a tensor sign results
in the same conjugate scalar. This defines a continuous
conjugate-linear map on the projective tensors, by
transporting both seminorms in each finite decomposition
and taking the infimum. The inverse is obtained in
the same way with $f^{-1}$ and $L^{-1}$. Extension
to the completions and density give mutually inverse
maps, intertwining both groups. This verifies the
choice of $C$ in [conjMap_pure](../../../CombUnipotent/Analysis/PositiveRealTensor.lean).
It does not identify the conjugate with a separately
prescribed dual.

## I155. One integral for the form and the order

Assume the coefficient bound (PI3) on $E$ of order
$\mu$ on the given pairing. Write
$$
 D=\mu+N-\nu',\quad \delta=2c,\quad
 a=c/2,\quad b=c^2,\quad L(D)=\max(\delta-D,0).
$$
Here $c=1,2$ in ordinary and starred type, and
$\nu',\nu$ are from (PI1) on $A,S$. Let $D>0$.
On finite tensors use
$$
 I(y\otimes\phi,C(x\otimes\psi))
     =\int_A (\pi(g)y,x)_E\,
                (\omega(1,g)\phi,\psi)\,dg .                \tag{Q1}
$$
Fix one positive Haar normalization, also in the
formation of the radical. For every $s\in S$
the same integral with $\omega(s,g)$ is the
coefficient after target translation of the left
input. By (PI2)–(PI6), including the absolute
estimate [JAMSIntegralMargin](../../../../sheaf/dag/nodes/JAMSIntegralMargin.json),
its integral of absolute values is at most
$$
       p(y)p_1(\phi)q(x)q_1(\psi)
            (1+T)^k e^{-a(n-L(D))T+bI(t)} .                  \tag{Q2}
$$
Here $t$ denotes the nonnegative target polar variables,
$T=\sum_i t_i$ and $I(t)=\sum_i i t_i$ with indices
starting at zero. The four seminorms are continuous.
In detail the off-diagonal minima in (PI4) cost at
most $I(t)+I(r)$ before multiplication by $b$, with
$r$ the source variables. For the diagonal use
$b\min(t_i,r_i)\le aL(D)t_i+aD\min(r_i,T)$.
After cancellation in the source density the decay
in the excess is
$\exp(-aD\sum_j(r_j-T)_+)$. Integrating the polynomial
factor on the box and its successive tails gives
the polynomial in (Q2). This also covers equality
$D=\delta$, for which $L(D)=0$.

Sum over both finite decompositions. Taking their
infima gives a bound by a product of continuous
projective seminorms, uniform on compact sets of $s$.
In particular at fixed $s$ the map to $L^1(A)$ of
the integrand extends by completeness. For fixed
$g,s$ the coefficient itself is a continuous
bilinear form on the completed tensors by the
projective seminorm bound at those group elements.
It agrees almost everywhere with the $L^1$ limit.
Indeed take convergent finite-tensor approximations
to both inputs and a subsequence whose successive
$L^1$ differences are summable. The sum of their
absolute differences is finite almost everywhere,
and the pointwise limit is the indicated coefficient.
Thus (Q1) on the completions is still the actual
integral and (Q2) remains valid with projective
seminorms. Density also gives uniqueness from (Q1).

The source group is unimodular by invariance of
the nondegenerate trace pairing on its Lie algebra.
Right and left translations in (Q1) make simultaneous
source differences vanish on each side separately.
The target acts by the oscillator and preserves the
pairing by unitarity and commutation. On closed
radicals put $V_0=\ker_{\rm left} I$ and
$V'_0=\ker_{\rm right} I$. Inversion in (Q1) gives
$$
             I(y,Cx)=\overline{I(x,Cy)}\quad(x,y\in V).
$$
It suffices to check pure tensors and use continuity.
Thus $C V_0=V'_0$. The two open quotient maps give
a conjugate-linear homeomorphism on quotients, and
the induced pairing is nondegenerate. It is
continuous since the product of the two quotient
maps is open. Taking infima of the two seminorms
in the bound for the **integrated value** gives
order $n-\nu-L(D)$ on this pair. This last step
does not require pointwise vanishing of the
integrand against a vector of the radical.

## I156. Positivity at the square-integrability threshold

Use the assumptions of I155 with $D\ge\delta$
and the sizes of a painted deletion. Write $x>0$
for the deleted row. The source and target size
rules are $N=R_0+\lambda_s$ and
$n=R_0-x+\lambda_{s'}$ for the dual size $R_0$.
Here $\lambda_B=1$, $\lambda_C=\lambda_{C^*}=-1$
and the other shifts are zero. In a compact source
use the orthogonal projection onto simultaneous
invariants times its positive Haar mass. For a
noncompact source set $d=\nu'+e$, with $e=1$ in
**source** types $B,C^*,D^*$ and zero in the others.
The table of [the actual splittings](../../../../sheaf/dag/nodes/UnitarySplitOscillators.json)
is obtained by subtracting the two size formulas.

| Target | Source | $d$ | $N-d$ |
|---|---|---|---|
| $B$ | $M$ | $n$ | $x+1$ |
| $D$ | $C$ | $n$ | $x+1$ |
| $C$ | $D$ | $n-2$ | $x+1$ |
| $M$ | $B$ | $n-1$ | $x$ |
| $D^*$ | $C^*$ | $n$ | $x+1$ |
| $C^*$ | $D^*$ | $n-2$ | $x+1$ |

The two target summands need only be nondegenerate,
so the parity and size tests in (PI9) suffice. In the
first row take the size $n$ oscillator through the
linear symplectic group and pull it back. The remaining
odd block then carries the prescribed sign. For a
product polarization the two Heisenberg actions factor,
and the compact vacuum multipliers multiply by addition
of the grading differences. Thus the scalar in comparing
the two implementations respects the actual compact
and kernel action. Equivalently insert any unitary
scalar character of comparison in the second factor,
which leaves all estimates unchanged. Here the ratio
is a scalar because the integrated Heisenberg kernels
contain all the rank-one Schwartz kernels, and the
group law on the same preimage makes it a character
as in (PI9). At $d=0$ this retains the scalar action.

We detail the use of [the matrix cutoff](../../../../sheaf/dag/nodes/UnitaryCutIntegral.json).
For $\nu'>0$, take $\tau$ the size $d$ factor on the
source. Its Schwartz coefficients are bounded by a
constant times $e^{-adR}$, $R=\sum r_j$. For every
$\epsilon>0$, raising this bound to $2+\epsilon$
and multiplying by the source density leaves at
most $C_\epsilon e^{-a\epsilon d R}$, integrable
since $d\ge\nu'>0$. This is the dense space required
in the convolution power proof of (PI7). Take
$\sigma$ the tensor of the input Hilbert action and
the other oscillator, retaining the character of
comparison. On any finite list of product vectors
from the test spaces a common bi-compact majorant
for its coefficients is
$$
      C(1+R)^l e^{-a(\nu'+\mu+N-d)R+b I(r)}.
$$
The product with $\Xi_A$ and Haar density has at
most a polynomial times $e^{-a(D-e)R}$. This is
integrable even when $d=\nu'$ and $D=\delta$.
For the entries containing **both** factors use
absolute integrability from (Q2).

For clarity, the matrix test only needs the
spherical product identity and (PI7). Compressing
to a compact cutoff gives a self-adjoint convolution
matrix since the cutoff is real and symmetric and
the coefficient matrix at the inverse is its adjoint.
One can take cutoffs equal to one for the defining
height at most $j$, linear down to zero at $2j$.
Their supports are compact since the matrices
and inverses are bounded in closed matrix groups
and the covers are finite. The Schur estimate in
(PI8) shows that the regular matrices converge in
operator norm. For the positive limit $A_0$, put
$z=\|A_0\|$. Compression to the span of any vector
and its image gives $\|zI-A_0\|\le z$ by finite
Hermitian diagonalization. For any tuple $v$,
(PI7) therefore gives
$$
 \liminf_j(\tau(h_j)v,v)
     \ \ge\ \big(z-\limsup_j\|zI-\tau(h_j)\|\big)\|v\|^2
     \ \ge\ 0 .
$$
Here $h_j$ are the cutoff coefficient matrices
including every cross entry. This works also at
$z=0$. By absolute convergence their diagonal
pairings tend to the diagonal of (Q1) on the
corresponding finite tensor sum. The positivity
comes from the Gram square in (PI8). No claim
that the truncated coefficient matrices are
positive convolution operators is needed.

If the source is noncompact and $\nu'\le0$, (PI1)
and the defining signatures leave just $O(1,1)$.
Indeed a noncompact quaternionic pair requires at
least two quaternionic dimensions, and a noncompact
symplectic or odd orthogonal group has $\nu'>0$.
For $O(1,1)$ average the whole unitary tensor over
$\lvert\log\lvert u\rvert\rvert\le T$ on both signs and both swap pieces
as at the end of (PI9). The normalized squared norm
is the integral of the diagonal coefficient times
the overlap fraction, bounded by one and tending
to one. Apply (Q2) and dominated convergence.
This proves nonnegativity here as well. Products
of Schwartz waves span a dense subspace in the
joint Schwartz topology by the product polynomial
Gaussians of V3. Use density in both projective
tensors and continuity in I155 to obtain
$I(y,Cy)\ge0$ on the entire completion.

## I157. Iteration on the same Fréchet quotient

Under I156 the two-vector inequality for the Hermitian
form $I(y,Cx)$ identifies the null space with $V_0$
because $C$ is onto. Indeed nonnegativity on
$y+zx$ for every complex $z$ forces a vector of
zero square to have zero pairing with $x$.
The descended form on $E_1=V/V_0$ is therefore
positive definite, even if $E_1=0$. Its invariance
and continuity follow from I155. Its unitary
completion exists by the argument of I154. For
the next step take the conjugate space of $E_1$
and the pairing given by the form just obtained.
The conjugate homeomorphism in I155 identifies
this pairing with precisely the pairing in (Q2)
after descent, so its order is $n-\nu$.

Here are the remaining properties of $E_1$ in this
use. The completed projective tensor is Fréchet,
by taking products of two countable defining
families of seminorms and then completing. The
quotient by its closed radical is Hausdorff and
Fréchet. To see completeness use an increasing
sequence of defining seminorms. On a Cauchy
sequence in the quotient choose a subsequence
whose successive differences have lifts of size
at most $2^{-j}$ in the first $j$ seminorms.
The sum of these lifts converges upstairs and
gives the limit of the whole sequence downstairs.
The target acts on the wave factor alone and its
Schwartz derivatives are continuous. On compact
coordinate sets any finite list of these derivatives
is equicontinuous by the seminorm bounds for the
Schwartz model, or by the uniform boundedness
argument of V2. Tensoring with the identity and
integrating the derivative along a coordinate
segment give the same derivatives on the completion
by density. Closed invariance passes them to the
quotient by difference quotients. In particular the
next use can differentiate each **specified** orbit.

For moderate growth, the seminorms of the waves
are equivalent to the $L^2$ norms of words in
coordinate multiplications and derivatives. One
direction uses an integrable polynomial denominator.
For the other multiply a translated wave by a fixed
smooth cutoff equal to one at zero, integrate the
mixed first derivative in all coordinates from
outside the support up to zero and use Cauchy–Schwarz.
Expanding by the product rule bounds the value by
finitely many global $L^2$ norms independently of
the translation. Apply this to each polynomial
multiple of each derivative, including the identity.
The zero-dimensional case is the scalar norm.
The letters are linear combinations of Heisenberg
letters. Unitary covariance transforms each by the
inverse linear change, whose entries are polynomially
bounded in the defining matrices and inverses.
This gives polynomial bounds for every fixed word.
Tensor with the unchanged source and take the infima
of the quotient seminorms to obtain moderate growth.

Assume as in the recursion that the preceding pair
$E_K$ on the **source** compact group is admissible
of finite length. Use [V5–6](../ac/passage.md) with
this pair and the oscillator of I154. On generators
the arrow from the polynomial quotient is
$$
               [p\otimes y]\longmapsto[y\otimes e_P(p)] .
$$
Here $e_P$ is the polynomial Gaussian realization
with its given vacuum. The source relations vanish
by balance in I155 and differentiation, and V4
identifies the target actions. The image is dense
by density in each factor. On each target compact
isotype the finite multiplicity argument of V5 and
[W4](quotients.md) gives a **finite-dimensional** image,
which is thus closed. Project the dense image by
the continuous compact projector to see that it
is exactly that isotype of $E_1$. This also works
in the Hilbert completion by continuity of the
inclusion and the same projections there. Hence
the pair at the next stage is exactly the quotient
pair of V6. It is admissible and of finite length
by the finite length of the polynomial lift in W4.
No positivity test above assumed finite length
of its own output. Nonvanishing requires the
separate comparison in I86.

## I158. The auxiliary quotient and the two orders of integration

For the test (RB15) let $m$ be the last target
size. Retain the first lift of I157 and its
conjugate and set $E_*=n+m-2\nu$. For (RB15) assume
$E_*>0$, as checked from the block sizes in I84.
The order of the first quotient is $n-\nu$, so
the second margin is exactly
$(n-\nu)+m-\nu=E_*$. Apply I154–155 with the groups
changed accordingly. This constructs the second
pairing and its two radical quotients with **ordinary**
convergence. Use the smooth tensor and finite
projection proof of I157 on these Hausdorff
quotients as well. That proof uses only continuity,
balance, target invariance, the corresponding
radicals and the polynomial bound for the source
pair. The assertion that the second quotient has
an invariant positive definite form is unnecessary.

For a finite sum of elementary tensors in (RB15)
take absolute values before integrating over the
first source. Use (Q2) with $L(D)=0$ and multiply
by the last wave estimate and the middle Haar
density. The exponent in the middle variables is
bounded by
$$
 (-anT+bI(t))-amT+(2a\nu T-2bI(t))
                    =-a E_* T-bI(t).
$$
An arbitrary fixed polynomial factor is integrable
with this bound. The same holds for finite sums
and all determinant twists. Thus the double
integral gives both orders by absolute convergence.
Integrating first over $A$ gives the translated
coefficient of the first quotient, tested against
its conjugate. It passes through the same radical
for every middle group element. Integrating over
the middle group now gives the second pairing.
The reciprocal test against every vector on the
right therefore vanishes on the left radical of
this second pairing. This is the analytic input
for the factorization in (RB14), prior to using
surjectivity of the reciprocal tests.

## I159. Exact inputs to the native reductions

Take the normalized [Schrödinger pair](../../../CombUnipotent/Analysis/NativeOscillator.lean)
with the specified two compact vacuum lines and
dual signatures. The comparison with V3–4 fixes
both the compact and infinitesimal actions. When
changing to product coordinates in I156, transport
the whole integral by the same isometric Schwartz
identification. If a character is carried on the
second factor include it in the coefficient of
that factor. We use the following data for each
new row.

* For the right vector space take [Bar](../../../CombUnipotent/Analysis/IntegralCycleFamilyBar.lean)
  and the [conjugate action and pairing](../../../CombUnipotent/Analysis/NativeConjugate.lean)
  of I154. The maps toBar and ofBar are continuous
  mutually inverse conjugate-linear maps, so the
  first has dense range. By (Q1) and realize_apply
  the Lean form at $x,y$ on the input is $(y,x)_E$.
  This is the required unitary form, including the
  chosen source twist.
* The orbit continuity required on the source holds
  initially on the seed and subsequently by I157.
  The native coefficient tests use the exponent
  $\mu$ of that same form. By (PI2) and the
  comparison of $\Psi$ with $e^{-aR}$ in (PI3),
  the seminorm bound (PI3) is bounded by a polynomial
  times $\Psi^\mu\Xi$. This holds also for negative
  $\mu$ since the ratio of the two positive weights
  is bounded above and below. A polynomial on the
  full self-adjoint tangent space is available.
  For source rank $r'$ use
  $1+R\le(1+r')(1+\sum_j r_j^2)$ and
  $\sum_j r_j^2=\operatorname{tr}_{\mathbf C}(H^2)/(2c)$
  on that space, by its polar eigenvalues.
* The inequalities for [positive](../../../CombUnipotent/Analysis/NativePositive.lean)
  are $N\ge\nu'+e$ and $\mu>\nu'+e-N$. The first
  holds by the last column of I156, also for compact
  source since the subtraction is only numerical.
  The second follows from $D\ge\delta>e$.
  For the [given Haar density](../../../CombUnipotent/Analysis/NativeFirst.lean)
  take the continuous integral $I$ characterized
  by (Q1). The initial convergence witness for its
  construction can be different. The product
  tensors are dense, so two continuous extensions
  with these pure values agree. Apply
  [prescribed_bound](../../../CombUnipotent/Analysis/NativeLift.lean)
  with this $I$ and the **chosen** $\mu$ to obtain
  the bound at the next order. For the stored Haar
  measure the single implication
  [ClassicalGroup.theorem_6_15](../../../CombUnipotent/Analysis/IntegralTenPositive.lean)
  also returns an integral, positivity, the projection,
  paired quotients and this bound together. In either
  case the reduced pairing is the one in I157.
* At the second integral use just $E_*>0$ and
  [the first integral reduction](../../../CombUnipotent/Analysis/NativeFirst.lean)
  with this new source. No assertion about a chosen
  smooth dual of the second quotient enters the
  projection of (RB14).

Thus the positivity theorem with a separately
prescribed right module in [#76](https://github.com/jiajunma/unipotentrepn/issues/76)
is a stronger problem. For A-2.1 the direct proof
of I154–158 and the inputs to the existing reductions
refer to the same two completed tensors at every step.
This does not assert that the reductions have been
instantiated in Lean.
