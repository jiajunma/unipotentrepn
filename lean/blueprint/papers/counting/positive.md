# Positive realizations of the linear and unitary pairs

[JAMS §§2 and 12.2](https://doi.org/10.1090/jams/1082) · [A08](../../../../papers/BMSZ_correction.tex#L83) · [Algebraic comparison](unitary.md) · [The two integral calculations](../../src/chapters/written_unitarylift.tex) · [#409](https://github.com/jiajunma/unipotentrepn/issues/409) · [#410](https://github.com/jiajunma/unipotentrepn/issues/410)

Use [the positive signature lift](../../src/chapters/written_unitarylift.tex)
for (UT1)–(UT12). The following details give the inputs to
its construction and identify the outputs. Our test spaces
are inside concrete unitary spaces. At no point do we need
to extend an arbitrary pair.

## D1. Fourier convention and density

Use Lebesgue measures and the unitary Fourier kernel
$(2\pi)^{-d/2} e^{-i x\cdot y}$. This sends Schwartz functions
continuously to Schwartz functions by differentiation
and integration by parts. For inversion multiply under
the inverse integral by $\exp(-\epsilon |y|^2/2)$.
Fubini gives convolution by the Gaussian of covariance
$\epsilon I$. For the Gaussian transform differentiate the
one-dimensional integral, integrate by parts to obtain
$f'(t)=-tf(t)$ at variance one, and square the integral at
zero using polar coordinates. Dilation and products give
the stated covariance and total mass one. Splitting at
a small ball proves convergence to the original function
by uniform continuity. Dominated convergence removes
the multiplier and proves inversion. Applying it inside
the pairing of two Schwartz functions gives the norm
identity. Compact truncation, approximation by step functions
on boxes and convolution with smooth compact bumps of
mass one give density in $L^1$ and $L^2$, simultaneously
for their intersection. In detail, truncate also the
values to bound the simple function approximation and
cover its finite-measure level sets up to small measure
by finite unions of boxes, by regularity. The convolution
changes the resulting bounded approximation only near
box boundaries. Thus the transform is unitary and agrees
with the absolutely convergent transform on $L^1\cap L^2$
by uniform convergence and $L^2$ convergence to the same
limit. A nondegenerate linear pairing and arbitrary
positive coordinate measures only change the norm by a
fixed positive factor.

In canonical position coordinates the operators
$\partial_j+x_j$ annihilate the Gaussian. Their common
kernel is the Gaussian line by multiplying by the
inverse Gaussian and differentiating. Opposite letters
$x_j-\partial_j$ commute. Their products on the Gaussian
give the monomials times the Gaussian up to nonzero
leading coefficients and lower degrees, by differentiation.
This proves linear independence and identifies the
creation model by the commutators. These Gaussian
polynomials are dense in Schwartz space by
[V3](../ac/passage.md#v3-the-polynomial-image-in-the-actual-oscillator).
In particular on a direct sum of position spaces,
finite sums of separate Schwartz products are dense
as well.

## D2. Polarization and paths

To use the local symplectic operators of the positive
signature lift along a continuous path, multiply values
on successive increments $s_{i+1}s_i^{-1}$, with the
last factor on the left. On a sufficiently fine mesh all
increments inside each subinterval lie in the multiplication
neighborhood, by compactness. Inserting points has no effect
by the local law, so common refinement proves independence.
In a homotopy with endpoints fixed subdivide the parameter
square until the same assertion holds on every small
rectangle. The two products along its short paths between
opposite corners are both the single diagonal value. Move
the path one rectangle at a time. This proves the homotopy
assertion. Concatenating with a right translate proves
multiplication of lifted paths. A compact operator with the
given covariance conjugates every small increment into
the prescribed one by differentiating along small paths.

In a symmetry-adapted basis the adjoint of a symplectic
or indefinite unitary isometry is again an isometry.
For $s^\dagger s$ the isometry equation carries eigenvalues
to their reciprocals under the form. Thus every real power
is an isometry, and $s(s^\dagger s)^{-t/2}$ retracts the
group to its compact subgroup while fixing compact
elements. Positive powers vary continuously, for example
by uniform polynomial approximation on compact positive
spectral intervals. On a covering group this deformation
lifts from the identity map, by local lifting on products
of short subintervals and uniqueness on intersections.
The compact symplectic isometries in the real model
form a unitary group, connected by diagonalizing and
varying the eigenphases. Each component of the product
of the two covering groups meets the compact subgroup.
Path operators on its identity component and the prescribed
compact operators therefore combine to a group action.
Two such factorizations differ in the compact part of
the identity component, which is connected by the
retraction. Conjugation compatibility proves the group
law and the local construction proves strong continuity.

In the Hom model, on a positive complex coordinate with
real directions $1,i$, the latter has letter $-\sqrt2\,i x$
when $1$ has letter $\sqrt2\,\partial_x$. The bracket
is $-2i$ for the imaginary part of the form linear in
its first variable. Their combination with coefficients
$1,-i$ is proportional to creation. At a negative
coordinate the second letter changes sign, giving
annihilation. Taking dual letters with bracket
$[d,z]=1$ gives exactly the choice in H1 up to rescaling
each dual basis pair. Symmetrization changes the row
product by $n/2$ and the negative column product by
$-N/2$. Thus the polynomial identification respects
both Lie actions. On all components the vacuum character
of H1 squares to the determinant on creators. Its
differential and the prescribed values on deck elements
give the specified actual compact lift. This verifies
the matching of (UT1), including the empty factors.

## D3. Normalized positive induction

For any of the real flags used here take a unitary
action of the actual Levi on a Hilbert space $H$.
Assume its compact-finite space $M$ is an admissible
pair of smooth vectors. Allow a unitary character
on any linear factor, respecting the central identifications.
For $g=kp$ use sections
$$
   f(kp)=\delta_P(p)^{-1/2}\sigma(p)^{-1}f(k),\qquad
   \delta_P(p)=|\det(\operatorname{Ad}(p)|_{\mathfrak n_0})|.
$$
Use the compact $L^2$ norm, with left translation.
This is isometric. At the fixed flag the real tangent
is $\mathfrak g_0/\mathfrak q_0$ and has determinant
absolute value $\delta_P^{-1}$ by the invariant trace
pairing with the radical. This identifies $\|f\|^2$
in frame coordinates with a density, with its value
at the compact frame normalized by the invariant
compact volume. Change of variables proves invariance
for every component. Local smooth lifts of flags
exist by the inverse function theorem on a complement
to the stabilizer, using the compact transitivity
of N1. In these charts continuity of the Levi action
proves continuity of translation on continuous sections
in compact sup norm. Such sections are dense in $L^2$
by scalar approximation in finitely many compact
charts on simple vector-valued functions. Thus the
action on the completion is strongly continuous.

Compact matrix projections use continuous finite sums
of products of matrix entries by compact orthogonality.
Their images have continuous representatives and lie
in the finite translates of the corresponding coefficient
functions with finitely many vectors in $H$ as values
of the coefficients. The span of the actual values is
therefore finite dimensional and is stable under the
compact Levi by covariance. All values are in $M$.
Conversely every regular section with values in $M$
is compact finite. Such sections agree with the
compact-finite ones just computed by V1, since
regular extension preserves the covariance by density.
They are smooth vectors. Indeed each uses finitely many
smooth Levi vectors and the local compact factorizations
can be differentiated uniformly over a finite compact
cover. For $g=\exp(-tY)k$ the two derivatives of its
compact and parabolic factors are $-kZ_Y,-U_Y$ in N1.
This gives exactly (N1) with the actual half trace,
at zero added parameter. Inversion $f(k)\mapsto f(k^{-1})$
identifies this calculation with left covariance and
right translation in (UT8)–(UT11).

For a simple compact-finite pair this unitary realization
is irreducible. Every nonzero closed invariant subspace
contains a nonzero compact-finite vector by V1.
Differentiating there keeps its vectors inside the
closed subspace. Hence it contains the entire pair,
dense again by V1.

## D4. Matching the two successive actions

Use (UT4)–(UT7) with $k=N-n$ at least the preceding
width, adding $k$ hyperbolic planes to $W$ for the final
space $Z$. The two-step estimate uses only the absolute
bound on representatives. At each stage take finite sums of
Schwartz tensors with the preceding test vectors, modulo
the kernel of the positive semidefinite form. The estimates
bound the norm by the corresponding projective seminorms,
so the test inclusion is continuous and differentiation
on the outer factor passes to the Hilbert completion.
Compact averaging on a test tensor acts on just this
one factor. Thus every projection used to compare
two quotients can be performed before completing the
test space.

In a symplectic polar decomposition of the real action
on the tensor space, the positive part can be diagonalized
by an orthogonal symplectic matrix. Indeed paired
eigenvalues $\lambda,\lambda^{-1}$ have orthonormal
eigenspaces exchanged by the compatible orthogonal
complex structure. Choose paired bases, using complex
orthonormal bases at one. On the diagonal squeeze use
the expanding singular directions as positions, which
gives the supremum factor $\prod_{\lambda>1}\lambda^{-1/2}$.
This justifies the real singular-value estimate in
(UT5). For (UT8) write the position translation by
$q$ as displacement by $q$ in the canonical symplectic
space and by $\sqrt2 q$ in the function argument of D1.
Use $T=x/\sqrt2$ as matrix argument, with the constant
change of measure. Then the lower shear multiplier
$\exp(-i x^t C x/2)$ is exactly
$\exp(-i\operatorname{tr}(Y T^\dagger J_V T))$ for
$C$ defined by the indicated momentum pairing, since
$\operatorname{Im}\operatorname{tr}((-TiY)^\dagger
J_VT)=\operatorname{tr}(Y T^\dagger J_VT)$.
This fixes the scale in the Gram transform. Right
translation on the compact flag in (UT9) is the
induction of D3 in inverse coordinates.

## D5. All the pairs of the four rows

For A-2.1 the two linear rows use the actual cyclic
[positive flag spans I49–51](../lifts/linear-columns.md).
The [open fibre argument I42–48](../lifts/open-fibre.md)
gives uniqueness and the odd-height exclusion in the
quaternionic row. For the real row the
[bound I77–80](../lifts/real-cut.md) applies to any finite
list of competitors and agrees with the number of
distinct positive spans. Thus passing to a larger list
is impossible. Integrate by [I5](../lifts/polar.md)
on the specified group in every case.

Use [the direct construction I33–37](../lifts/unitary-columns.md)
on the two unitary rows. The argument uses the quotient
in (33) only in the direction of the upper bound. The double
then proves the required lower bound for the integral
quotient. The stronger identification below retains the
comparison for A-12.5 and the mixed bijection of C-2.16.

Identify the signed generator convention in H5 with
(12.3). Delete the first box of every row in the
painting and shift the rest left. A surviving $r$
must remain an $r$ and a surviving dot or $s$ must
remain in that two-letter set. The generator sign of
a surviving row is determined by the presence of $r$.
H5 therefore gives the unique repainting after
deletion, arranged with minus first among ties.
It is a painting by the prefix argument there.
This is exactly the prescribed descent with its bit.
Induct on the number of columns starting with the
one-dimensional seed in the indicated sector.

For an allowed history the simple algebraic lift
maps onto the compact-finite image of the positive
integral by the density and projection argument after
(UT6). At the doubled diagram (UT12) proves that
the image is nonzero, so the pair map is an
isomorphism. In particular the positive form pulls
back to an invariant positive **definite** form on
this very algebraic pair. The completion has the
stated group and deck action. Exhaustion and separation
now follow from H5. By H6 the same induction of
histories works for ordinary tensor with the restricted
dual, at each step using the preceding positive
form to identify the dual. This proves the corrected
A-12.5 on pairs, with the actual unitary realization.

For mixed unitary parameters first apply the empty
and signature tests of C-2.15. In the nonempty range
use H7 and H8. The trivial character flag for complex
GL gives a unitary realization of its unique member
by D3. Apply D3 again to it and the positive good
pair, with the phase splitting of H8. This realizes
the normalized pair of C-2.16 with its positive form,
and all simple pairs occur. For the real and
quaternionic linear rows of C-2.12 apply D3 directly
to the one-dimensional unitary flag characters.
All these actions are irreducible by D3. This proves
the four type A rows of A-2.1.

## D6. The completed tensor used by the recursion

For this comparison use exactly the Schwartz models.
Define $S$ at zero to be the seed. Recursively put
$$
 S_V=\big(\mathscr S_{V,W}\widehat\otimes_\pi S_W\big)
          /\overline{\operatorname{span}\{ht-t:h\in G_W\}} ,
$$
where the subscript $\pi$ here means the projective tensor
topology and $h$ acts diagonally. Use the Fréchet quotient.
In a countable increasing list of defining seminorms it
is complete. Indeed extract a Cauchy subsequence whose
successive differences lift with errors bounded by
$2^{-j}$ in the first $j$ seminorms, sum the lifted
differences and recover convergence of the full sequence.
Hausdorffness follows by taking closed differences.
The outer group acts continuously and smoothly, with
the indicated compact and kernel actions. To see this
on the completed tensor, differentiate the explicit
local shear, linear and Fourier formulas on its first
factor. Each derivative on a compact coordinate box
is bounded in each Schwartz seminorm by a fixed larger
one, by differentiating polynomial phases, matrix
substitution and Fourier kernels. Tensor these bounds
with any second seminorm and take infima in the
projective norm. Taylor's formula with the next
derivative gives the asserted differentiability on
the completion. Passage through the invariant closed
subspace is then legitimate since differentiation is
a limit of differences. On the dense finite tensors
the previous stage already has this property.

The iterated test tensors map continuously with dense
image into these spaces and into the integral Hilbert
models in the following sense. Start with the raw
finite tensor of all the Schwartz factors and the seed,
without dividing by integral radicals. Its projective
seminorms bound the maps to the successive Hilbert
completions by (UT6). At a stage assume $S_W$ carries
the continuous map to the previous Hilbert model with
coefficient bound (UT4) for continuous seminorms of
$S_W$. The proof of (UT6) then bounds the new norm on
$\mathscr S_{V,W}\otimes S_W$, for vectors in the
dense raw span first. The bound in quotient seminorms
follows directly from (UT4) on $S_W$, so the map on
this span factors through the indicated algebraic
tensor and extends continuously to its completion.
More explicitly, the square of the norm is the
integral (UT5) there on finite tensors in the dense
span. The integrand depends only on their actual
images, and the bound is by a square of a projective
seminorm, obtained by the triangle inequality on
all finite tensor decompositions in the span. These
use the induced seminorms from $S_W$. One can also
extend the bounded bilinear map one argument at a
time before forming the projective tensor. Its range
is dense. It kills diagonal differences by (UT5),
first on the raw span by translation, then everywhere
by continuity. Invariance of the raw span here follows
from the outer Schwartz action. It therefore gives
a continuous equivariant map $S_V\to H_V$.
The estimate on each coefficient of (UT6) extends
by continuity, and taking infima over the two lifts
gives (UT4) for the next stage on $S_V$. This proves
the induction without a surjectivity assumption on
any Hilbert comparison.

Project in $S_V$ to a fixed large compact type.
The polynomial Gaussians tensored with the preceding
compact-finite space have dense image before projection
by D1, V1 and the defining completion. Their image is
preserved by projection because the polynomials are
compact finite. It factors through the algebraic
quotient of H2 by differentiation of the small
differences. Inductively that quotient is simple and
has finite compact multiplicities by H5, so its
projected image is finite dimensional and closed.
It is the entire projection. The same polynomial
map followed by $S_V\to H_V$ gives the isomorphism
on compact-finite parts proved in D5. Thus the two
maps are isomorphisms on those parts, and the
continuous Hilbert map has zero kernel by V1.
This proves all three cycle identifications on the
given histories and positive definiteness on $S_V$
itself. Its completion for this norm is exactly $H_V$.
