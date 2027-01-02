# Trace tests for the actual positive columns

[A-2.1](../THEOREM21.md) · [The columns I132](mixed-plane.md) · [Separated tests](paired-tests.md) · [(S2)–(S6)](../../src/chapters/written_separation.tex) · [#322](https://github.com/jiajunma/unipotentrepn/issues/322) · [#707](https://github.com/jiajunma/unipotentrepn/issues/707) · [#782](https://github.com/jiajunma/unipotentrepn/issues/782) · [#802](https://github.com/jiajunma/unipotentrepn/issues/802)

## I134. Which axes to use

Use all six full groups of I118, the $bh>0$
positive columns of I132, with $m>0$. Write $N$
for a fixed good residual pair, $\Theta_N$ for
its unitary trace on smooth compactly supported
tests and $Y$ for the induced column. All actions
are the actual ones of I132.

Let $\mathbf D=\mathbf R$ on the ordinary rows
and $\mathbf D=\mathbf H$ on the two starred rows.
A line means one dimension over $\mathbf D$, of
complex defining dimension $e=1,2$ respectively.
A scalar block has size $d_j=k_j/e$ over $\mathbf D$.
Put $l=\sum_jd_j=m/e$. Choose $l$ hyperbolic pairs
of lines with the prescribed complement $W_0$,
using the paired frames in I116. Use positive real
dilations on the first lines and inverse dilations
on their mates. Their joint centralizer $L$ is the
product of $l$ copies of $\mathbf D^\times$ and
the isometry group on $W_0$, with the preimage
and common signs of I132 when needed. In one slot
write
$$
          g_i=\exp(u_i)q_i,\qquad
 q_i\in\{1,-1\}\text{ or }\operatorname{Sp}(1).
$$
Its action on the mate is inverse adjoint. In
paired unit frames this has log modulus $-u_i$
and the same unit part, up to choice of paired
bases. Use compact probability on the quaternion
units and $du_i$ on log modulus. Use the specified
sign branch in the real case, and local lifts on
a finite cover.

Take disjoint bounded open intervals ordered
$u_1>\cdots>u_l>0$ and their negatives. Work on
boxes where the complementary spectrum lies
strictly between the innermost two bands in log
modulus, with a margin on test supports. For any
given compact residual test support this is possible
by bounding the matrix and its inverse in a compact
neighbourhood. Allow all unit parts. With a subset
of axes the separated open just requires disjointness
of those bands from the remaining spectrum. In the
linear groups use only the prescribed bands without
mates. For a block centralizer $L$ define
$$
 D_{G/L}(y)=
  \left|\det_{\mathbf R}\left(1-\operatorname{Ad}(y)
                    \mid\mathfrak g_0/\mathfrak l_0\right)\right|^{1/2}.
$$
Use Haar densities throughout and identify functions
with densities by the indicated Haar measure.
Normalized restriction will be defined by I136.
No local density for a character is assumed.

## I135. The trace and induction formula on the full groups

Use [the compact estimates and integration](../../src/chapters/written_hilbert.tex)
for I132. Here are the details extending the arguments
through (S2) to the full orthogonal groups as well.
On each compact type $E$ put $d_E=1-\sum X_i^2$
in an orthonormal real compact frame for an invariant
metric, reading its scalar there. It is at least one.
For every module used here the multiplicity of $E$
is at most $C\dim E$ for a fixed $C$. Indeed the
good pair and the finite-length column are admissible
with finite symbols on the nilpotent slice. Apply
the [orbit evaluation](quotients.md) to the finitely
many reduced layers, using a fixed fibre over each
open orbit. On intertwiners the kernel is the
corresponding space of maps to the submodule
vanishing there, with smaller support. Each fibre
estimate is at most its dimension times $\dim E$.
For the inducing pair take products with the
scalar characters and retain the common sign. Full
compact isotypic projection and averaging are exact.
All these bounds use only finite lists of orbits and
apply also on a disconnected compact group.

For any smooth compactly supported scalar test $f$,
integration by parts bounds the norm of the projection
of $U(f)$ into the isotype by $d_E^{-j}\|D_K^j f\|_1$,
$D_K=1-\sum X_i^2$ on tests. Its rank is at most
$C(\dim E)^2$. Sum by dyadic bands using the compact
grid estimate of [chapter 30](../../src/chapters/written_givenform.tex)
and choose $j$ large. This gives absolute trace norm
convergence and a continuous trace on any fixed test
support. Compact convolution on both sides approximates
the test with all derivatives on one enlarged compact
support by [V1](../ac/passage.md). Thus the trace is
invariant by conjugation, additive under the orthogonal
splittings in I132 and unchanged by pair isomorphism
of positive simples. For the latter the ratio of forms
on finite isotypes commutes with the pair by invariance
and is scalar by the eigenvalue test. Integration then
intertwines the specified groups by UH4. For a full
invariant central word $z$ acting on the pair by
$\chi(z)$ we have
$\Theta(z*f)=\chi(z)\Theta(f)$, with
$X*f(y)=\left.\frac{d}{dt}\right|_0 f(\exp(-tX)y)$.
First use tests finite on both compact sides. Their
operators have compact-finite range and differentiation
of the integral uses differentiation in $L^1$ of the
test. Then pass to the same approximation.

Write $P=AU$ for the actual inducing parabolic with
Levi $A$ and unipotent radical $U$, and $\Delta$ for
its modulus on the radical, as in I132. Use real compact
probability $dk$, with
$$
           dg=dk\,\Delta(a)\,da\,dn,\qquad g=kan .
$$
Indeed this measure is left compact and right parabolic
invariant, by the determinant on the radical. These
translations are transitive by the orthonormal frames
of I132. The fibre is compact Levi probability and a
single choice of the scale of $dn$ gives Haar density,
also for a point radical. All reductive groups here are
unimodular by their invariant trace pairings. For the
inducing action $\tau$ the required formula is
$$
 \Theta_Y(f)=\Theta_\tau\left(
       a\longmapsto\Delta(a)^{1/2}
        \int_{K_0\times U} f(kan k^{-1})\,dk\,dn\right).
$$
To see it write the translated section at $k$ as an
integral with $f(ky^{-1})$ and put $y=k'an$. Invert
the Levi and change $n$ to $a n^{-1}a^{-1}$ with
Jacobian $\Delta(a)$. This gives the kernel (S2b)
with $f(kan{k'}^{-1})$, the displayed half modulus
and $\tau(a)$. For a test finite on both compact sides
the translates in $k,k'$ have finite spans. Compact
Levi covariance thus puts all kernel values between
fixed finite sums of compact Levi isotypes, of finite
dimension. Expand in the $k'$ coefficients and input
matrix functionals. Every term has form
$b(k')\,v(k)\,d(-)$ with $v$ a continuous covariant
section, by choosing independent coefficients and
functionals. Its trace on sections is
$\int b(k)d(v(k))\,dk$, exactly the trace after
integrating the diagonal kernel on the inducing
space. The functional on sections is bounded in
the integral norm by Cauchy–Schwarz. This computation
uses only evaluation on continuous sections.
The supports of $a,n$ involved are compact, by
compactness of both frames and closedness and product
coordinates of the parabolic. The transform is
continuous in all test derivatives there, so the
formula extends by the preceding approximation.
This proves (S2) here for the full groups and actual
covers, without a restriction on the number of
components.

## I136. A frame formula with whole quaternionic lines

For I134 conjugation identifies $G\times_L L_{\rm sep}$
with its open image in $G$, on the indicated ordered
branch. The right change of frame is
$(x,y)\mapsto(xa,a^{-1}ya)$. To verify this, take the
real or quaternionic spectral subspace in each chosen
band and its mate. Their projections are polynomials
in the matrix by coprimality of the band factors of
its characteristic polynomial. These factors vary
smoothly, since the differential of multiplication
of monic factors of prescribed degrees is invertible.
Indeed reduce a zero variation modulo each factor
separately to kill its variation, and count dimensions.
Reality, or quaternionic structure, preserves each band.
The corresponding primary sums pair trivially except
with the reciprocal bands by invariance of the form.
This follows also for generalized eigenvectors by
moving the relatively prime factors across the
pairing by inverse adjoint. Thus each selected line
is isotropic and paired perfectly with its mate.
On quaternionic lines we keep the two complex roots
in a **single** band, even when they coincide.

Complete such pairs to isometric frames. One can
choose them smoothly locally by pivoting, taking
dual bases and orthogonal complements. More explicitly
near a reference complement project a fixed frame
to the varying complement and correct its Gram form
by the inverse square root of the ratio near identity.
The ratio is self-adjoint for the reference form
and respects the real structure, so the convergent
power series gives the required correction. The full
orthogonal group permits both orderings at a maximal
flag. Quaternionic changes commute with $J$ and a
complex isometry commuting with $J^2=-1$ has positive
real determinant, by conjugate eigenvalue pairs and
even real primary dimensions. Thus in $D^*$ there
is no determinant obstruction to these frame changes.
Use local lifts in a cover. The ambiguity is exactly
$L$. In particular the coordinate statement includes
points where the complementary matrix is singular
in the sense of conjugacy classes. Only the specified
spectral separation matters.

Conjugation in the frame directions has absolute
Jacobian $D_{G/L}^2$ relative to quotient Haar and
Haar on $L$. At the identity frame its differential
modulo $\mathfrak l_0$ in translated coordinates is
$\operatorname{Ad}(y^{-1})-1$, and the complement
has adjoint determinant of absolute value one by
the trace pairing. All eigenvalue ratios between
different bands avoid one. The inverse function
theorem gives the claimed open chart, with the
inverse already described. The same proof works
inside a linear block without mates, using changes
of basis.

For an invariant distribution $\Theta$ define its
normalized restriction $T=R_L^G\Theta$ by
$$
 \Theta(f)=T\left(y\longmapsto D_{G/L}(y)
                 \int_{G/L} f(xyx^{-1})\,d\dot x\right)
$$
on these charts, using a partition and local frames
for the integral. The expression inside $T$ need
only be defined with the chosen representatives.
In changing them the pairing is unchanged by
$L$-invariance of $T$. Here is a construction
and uniqueness proof. Pull back the generalized
function relative to Haar density to the product
$G\times L_{\rm sep}$ by conjugation, a submersion.
In submersion coordinates this means integrating
test densities over the free variables before
pairing, which is compatible with compositions by
iterated integration. The result is constant in
the first variable by left invariance. In coordinates
the left-invariant derivatives span all coordinate
directions, and a test density of integral zero in
a box is a sum of coordinate derivatives. Subtract
one bump times the integral in the first variable,
integrate the difference in that variable, and
repeat in the other variables. This also works
with parameters. Translations identify the constants
on the different components. The resulting generalized
function on $L$ is invariant by the frame changes.
Multiply it by $D_{G/L}$ to obtain $T$. The Jacobian
just computed gives the displayed identity, including
for distributions by the definition in coordinates.
A bump of quotient integral one on a single frame
chart and division by the nonvanishing $D_{G/L}$
recover arbitrary local tests of $T$. This proves
uniqueness and the vanishing implication. Successive
restrictions along separated axes compose, since
submersions compose and the quotient determinants
multiply. No evaluation on a non-submersive slice
has been used.

## I137. Central restriction on one selected axis

Take one of the separated hyperbolic pairs in a
good residual group in these coordinates. Work
on the open even if other bands lie farther out.
Let $P_1=L_1U_1$ stabilize the expanding line.
Its Levi contains the **whole** linear factor
$\mathbf D^\times$. The branch with that band on
the first line is open and closed in the support
of the test transform of I135. Indeed the diagonal
and the corresponding triangular matrix have the
same spectrum and the band has exactly one
$\mathbf D$-dimension. The same holds on the mate.
Use compact test supports inside the separated open.

On this branch the transform $f_1^+$ of I135
has the same pairing as the frame test of I136
against **every** invariant Levi distribution.
For the proof put $n=y^{-1}xyx^{-1}$ with
$x\in U_1$. Exponential and logarithm on the
radical are triangular polynomials. In successive
positive dilation grades this substitution has
linear part $\operatorname{Ad}(y^{-1})-1$ and terms
in earlier grades. The linear parts are invertible
by separation, including for a whole quaternionic
line. The map is bijective by successive solution.
Haar in these coordinates is Lebesgue up to scale,
since translations have triangular Jacobian one.
The Jacobian of the substitution times
$\Delta_1(y)^{1/2}$ is $D_{G/L_1}(y)$ by the
perfect duality between opposite radicals.
In the Haar formula of I135 the change from
$kyn$ to $kxy$ by $x=yny^{-1}$ shows that
$dk\,dx$ gives quotient Haar on $G/L_1$ with
compact Levi probability in the frame fibres.
Thus the expression in the transform is the
average of the frame test with those compact
frame changes. Pair first with the invariant
distribution to remove this average. All the
integrations on a local test range over common
compact sets by I135 and the triangular inverse.
They commute with distributional pairing by
approximation with Riemann sums with every test
derivative.

For a full invariant central word $z$,
$$
                (z*f)_1^+=z_{L_1}*f_1^+ ,
$$
where $z_{L_1}$ has the same shifted polynomial
on the shared complex Cartan. Indeed before compact
averaging put $Rf(y)=\Delta_1(y)^{1/2}
\int_{U_1} f(yn)\,dn$. It kills $X*f$ for a
radical letter by translation in $U_1$. A Levi
letter acts after $R$ as itself plus half the
radical trace. Order PBW with radical on the
left, then Levi, then opposite. Weight zero
implies that any opposite letter forces a radical
letter. The surviving projection is central in
the Levi by covariance. Evaluated on a lowest
weight $\gamma$ it gives the polynomial at
$\gamma-\rho_G$ by the [triangular calculation](../ac/mixed-pbw.md)
in opposite order. The half trace changes this
argument to $\gamma-\rho_{L_1}$. This proves
the polynomial identity by [Z4c](../ac/trace.md),
also on a product with $\mathfrak{gl}_2$ and
with abelian or zero residual factors. Compact
averaging commutes with the original central word,
and selecting the branch commutes by locality.

Consequently the normalized restriction $T$ of
a trace with central evaluation $\chi$ satisfies
$T(z_{L_1}*\phi)=\chi(z)T(\phi)$ on arbitrary
local tests. Indeed by I135 and the preceding
calculation it holds on $f_1^+$. Both functionals
in this equality are invariant, so by the pairing
identity they agree on the frame tests of I136,
which recover all local tests. This argument fixes
the half-trace sign before taking any compact
coefficient.

## I138. Averaging one quaternionic line

Write $\lambda=(\lambda_1,\ldots,\lambda_b)$
for the residual **Cartan coordinates before**
removing the axis, using $b$ here only for the
rank. Put
$$
           P(v)=\prod_{\alpha=1}^b(v^2-\lambda_\alpha^2).
$$
Keep multiplicities and zeros. Define
$$
 Q_{\mathbf R}(v)=P(v),\qquad
 Q_{\mathbf H}(v)=P((v+1)/2)\,P((v-1)/2).
$$
For a real line keep either sign. For a quaternionic
line test the normalized restriction against the
constant function $1$ on the unit quaternions,
with Haar probability. Call the resulting
distribution $T_0$. Then
$$
                       Q_{\mathbf D}(\partial_u)T_0=0 .
$$
All complementary variables are distributional
parameters in this identity.

To prove it form the polynomial
$\mathcal P(w)=\sum_{j=0}^b(-1)^j z_j w^{b-j}$
of full invariant central words for the elementary
symmetric functions in the squares, with $z_0=1$.
On $T$ the projected polynomial acts by
$\prod_\alpha(w-\lambda_\alpha^2)$ by I137.
Before evaluation, in shifted Levi variables its
polynomial is the product over the linear coordinates
and the remaining coordinates of $w$ minus their
individual squares, by the same restriction rule.
For a real line the first such coordinate is the
dilation letter $H$, with $\exp(uH)$ the positive
dilation. Substituting $w=H^2$ gives the zero
central word by injectivity. This gives the real
identity on transposition.

For $\mathbf H^\times$ the coordinates are
$u$ and $q\in\operatorname{Sp}(1)$, a direct
product. The complexified linear algebra is
$\mathfrak{gl}_2$, with $H=E_{11}+E_{22}$ and
the compact factor complexifying to
$\mathfrak{sl}_2$. For example the pure imaginary
unit matrices in the quaternionic model on
$\mathbf C^2$ complex-span the traceless matrices.
Testing constantly on the compact factor kills
its letters. On the shifted center this operation
puts the two coordinates at
$$
                    (H+1)/2,\quad (H-1)/2 .
$$
Indeed for arbitrary central scalar $x$ take the
one-dimensional module $A\mapsto(x/2)\operatorname{tr}A$.
The two weights are $x/2,x/2$ and the triangular
shift is $(1/2,-1/2)$. Equality for all $x$
is a polynomial identity in $H$. Thus in the
Levi center after killing the traceless letters,
substituting either $w=((H\pm1)/2)^2$ into the
projected polynomial gives zero. This is compatible
with all the remaining central operators by tensor
product. Use the projected equations also on the
successive dilation derivatives of a test, still
constant in the compact variable. Since $H$ on
tests is $-\partial_u$, each of
$P((\partial_u\pm1)/2)$ kills $T_0$. Their product
gives the asserted even operator. In particular no
angular regularity, Weyl integration or choice of
a square root at an angular endpoint is needed.

All the good heights in $C^*,D^*$ are odd, so by
the half-neutral string formula every $\lambda_\alpha$
is an integer. It follows that
$Q_{\mathbf H}(v)\ne0$ for **every even integer** $v$.
In the ordinary cases $Q_{\mathbf R}$ is nonzero
on each bad string by opposite parity, including
zero when that occurs. These are statements about
the original good parameter. There is no replacement
of it by a parameter obtained after differentiating
in several axes.

## I139. All flag assignments

Use the open of I134 for the full induced action.
A fixed real flag splits under all the spectral
projections of I136. Indeed each flag subspace
is stable under polynomials in the matrix and
each projected subspace is still real or
quaternionic. On each selected band it is either
zero or the entire line, even at a repeated
complex eigenvalue on a quaternionic line.
The final plane is isotropic. Therefore each
pair of bands has exactly one of the following
assignments.

* One line, expanding or contracting, enters
  at a specified jump. Write $S_j$ for the
  indices entering jump $j$ and let $\epsilon_i$
  be $+1$ or $-1$ according to the choice there.
* Neither enters. Both lines remain in the good
  isometry quotient. Write $R$ for these indices.

This is a disjoint open and closed decomposition
on the incidence of a matrix and a fixed flag,
by the ranks of idempotents. For the chosen
assignments remove the selected lines. The resulting
flag on $W_0$ has jumps $d_j-|S_j|$ in
$\mathbf D$-dimensions. Omit zero jumps. Conversely
adjoining the lines in those slots recovers
the unique full flag over any such smaller flag.
Its remaining middle, together with the pairs in
$R$, is precisely the original good quotient.
A negative jump or impossible smaller signature
gives no flags. These identifications are smooth
on the rank charts. In particular every subdivision
with $|S_j|=d_j$ and every reciprocal choice occurs
when $R$ is empty. The smaller flag is then a point.

There is no determinant condition on these choices
in $B,D$. At a maximal plane both real components
occur on the **full** group. In $D^*$ the constructed
plane is real. At maximal dimension it meets $V_i$
in zero, since the form $B(L-, -)$ is nondegenerate
on a real plane by C1. Indeed for an eigenvector
there its pairing with the plane would be zero.
Thus only the real component of I116 occurs,
and every change of quaternionic frame is allowed.
All covers act on the same flag spaces. The sign
of the lift on the coefficient will be accounted
for separately.

## I140. The determinant on an assignment

Here is the incidence formula with all the axes
present. Use $P=AU$ as in I135. On an assignment
split the slots of $A$ as in I139. Write $A_1$
for the block centralizer inside $A$ of these
dilations in an adapted flag frame. It is the
product of the corresponding linear groups with
their selected lines split off and the remaining
isometry group with its retained pairs split off.
Use the prescribed preimages. Denote by $P_0$
the parabolic of the smaller flag in $G(W_0)$.

For the moment use smooth coefficient functions
on the incidence in adapted frames. The induced
formula of I135 is integration over fixed flags
with the delta density of $gy-y=0$, multiplied by
$\Delta_P^{-1/2}$ and the Levi coefficient.
Here $y$ denotes flag coordinates. To verify the
description take a reference flag. In $g=kan$
the equations with $y$ fixed remove the compact
quotient coordinate, leaving $\Delta_P\,da\,dn$
by I135, with compact stabilizer probability.
Use compact translates for an arbitrary flag.
The density in the flag variables and the
determinant of the delta transform inversely
under a coordinate change. Equivalently, in any
submersion chart take the density on the zero
set by division by the coordinate density in
the equations, which makes this computation
independent of flag coordinates. Group conjugation
on the pair of variables preserves this prescription,
with Levi blocks changed by conjugation in their
frames.

On the block slice of I136 the smaller flag
locus in that assignment has tangent equal to
the zero weights of the simultaneous dilations.
Indeed in $\mathfrak g_0/\mathfrak p_y$ the
zero weights come from $L$, whose axis factors
fix the selected lines and act trivially on the
smaller flag. Let $C$ denote the matrix of the
action at a fixed flag on the remaining, normal
directions. They have no eigenvalue one by the
separation of the bands. In coordinates adapted
to the smaller locus the normal equations have
zero solution on the locus and derivative $C-1$
in the normal coordinates. Integrate them out
by the inverse function theorem. The residual
equations are exactly the smaller incidence,
submersive in its remaining group variable
by transitivity. The determinant contributed
is $|\det(1-C)|^{-1}$. The ratio of the inverse
half moduli for the two flags is $|\det C|^{1/2}$
by the tangent determinant. Thus the factor
before normalized restriction is
$$
        |\det(1-C)\det(1-C^{-1})|^{-1/2}.
$$
This includes disconnected full orthogonal flags
and a point as smaller flag. All determinants
are real and absolute.

In the flag filtration of the Lie algebra the
tangent and the radical are dual by the trace
pairing, and the middle is the flag Levi. Retain
the nonzero weights of the dilation torus. All
these filtrations and weights are preserved by
the matrix in the incidence. Multiplication of
determinants in this filtration shows that
$D_{G/L}$ cancels the displayed factor, leaving
**exactly** $D_{A/A_1}$ on the corresponding
Levi blocks. Thus the remaining integration is
the smaller normalized flag formula, with the
coefficient normalized inside the original
Levi. The tangent densities cancel independently
on both flag spaces and the Haar densities for
the group and its centralizer are related by
I136. In particular there is no sign or count
of compact components to insert for a flag in
a second component.

## I141. Passing to the good trace

For clarity the generalized functions in I140
are used as follows. On the whole incidence
in a flag frame the coordinates are a flag,
$a\in A$ and a radical variable. Thus projection
to $a$ is a submersion. Changing the density of
the smooth integral by the Levi trace generalized
function pulled back under this projection is
exactly I135. This commutes with cutoff and
partition on charts. A variable choice of frame
requires a check since the adapted matrix alone
need not be a submersion to $A$.

Adjoin an independent variable $c\in A$ and
replace $a$ by $cac^{-1}$. For any invariant
coefficient its pullback agrees with the old
one, constant in $c$. This follows in the free
coordinates $(c,a,\ldots)$ by invariance at
each fixed $c$ and then integration. It remains
true after right translating $c$ by any smooth
function into $A$ on the incidence, since this
is an invertible change of that extra variable.
Use this to take an adapted flag frame before
removing the extra variable. A bump of Haar
integral one on the free frame suffices in
these identities.

On the selected assignment the adapted matrix
in $A_1$ consists of the selected linear axes,
the retained pairs in the good factor and the
Levi coordinates of the smaller incidence.
All these variables are free, since the latter
incidence has the same product charts as above.
Reciprocal choice is just an invertible change
on an axis. Keeping the variable $c$ therefore
supplies a submersion to $A$ by I136 applied
in $A$, also when a linear block has no remaining
plane. The pulled back generalized function is
$R_{A_1}^A\Theta_\tau/D_{A/A_1}$, constant in
the framing variable. This identity uses the
definition by submersion in I136, or the ratio
of its two determinant factors. Now approximate
in the free $A_1$ variables, after local cutoff,
by smooth functions and keep the framing variables
free. All integrations in I140 are continuous
in this operation. Indeed on each compact test
support they are integration of smooth densities
over submersion coordinates or multiplication
by fixed smooth determinants. Differentiation
in the free variables is justified on a common
compact support in the coordinate charts.
The flags are compact, and a finite partition
suffices. Thus I140 applies with exactly the
normalized restrictions of the actual inducing
coefficients.

Concretely the contribution of this assignment
to $R_L^G\Theta_Y$ is the normalized induction
transform for $P_0$ in the $W_0$ variable applied
to the following coefficients, leaving all axis
variables as parameters.

* In each linear block use its scalar character
  times its internal $D$ for the lines in $S_j$.
  Read their log moduli as $\epsilon_i u_i$.
* In the good factor use the normalized restriction
  of $\Theta_N$ for the pairs in $R$ and no
  other pairs. With no retained pair this is
  $\Theta_N$ itself in the residual variable.

The factors split in the product Levi by the
tensor action. On the finite common quotient use
the local product lifts. Descent on overlaps uses
the trivial action of its kernel. Haar densities
may be pulled to a product with the probability
average on the finite kernel, so no choice of lift
is counted twice.

In particular for $i\in R$ take that restriction
**first** inside the good factor. Subsequent
restriction is in its complementary group by
composition in I136. The smaller induction, the
other block coefficients and the other frame
changes are independent of this retained line
variable. Hence the assignment is killed by
$Q_{\mathbf D}(\partial_{u_i})$ of I138, using
the constant compact test on this line in the
quaternionic case. This remains true on averaging
the other quaternionic axes as well. One can use
product boxes throughout, with smaller pivot
charts and a finite partition only in the other
variables. In fact all matrices in the smaller
fixed flag incidence have diagonal spectra in
the complementary band or its prescribed subsets.
The separation applies on a neighbourhood of
every test support, and the assignment indicators
are locally constant on the incidence. Thus no
derivative of a moving cutoff or residual
normalization is being discarded. This reasoning
does not pair a character distribution directly
with a singular conjugacy class.

## I142. Extracting all quaternionic columns

Let $\mathbf D=\mathbf H$. In I141 average each
unit part against $1$ with probability Haar on
$\operatorname{Sp}(1)$. The order of this testing
and the log derivatives is immaterial by the
product charts. Consider first $R=\varnothing$.
In a scalar block of dimension $d$ over $\mathbf H$
order its assigned log moduli
$v_1>\cdots>v_d$ with $v_j=\pm u_{i_j}$.
The only internal nonzero dilation weights in
its Lie algebra are the quaternionic Hom spaces
between distinct lines. For $a<b$ write
$\tau=v_a-v_b>0$. The two opposite blocks
have actions $\exp(-\tau)U$ and the contragredient
on real dimension four, where $U$ is orthogonal
of determinant one. Indeed multiplication on the
left and right by unit quaternions preserves the
norm and the unit group is connected. By trace
duality their contribution to the positive square
root $D$ is
$$
             e^{2\tau}\det_{\mathbf R}(1-e^{-\tau}U).
$$
In detail the other determinant is
$e^{4\tau}\det(1-e^{-\tau}U)$ and the smaller
factor is positive by continuity from zero to
$e^{-\tau}<1$. This uses the whole Hom space.
There is no discriminant for the two complex
entries of a **single** quaternionic line.

The product in this block is an exponential
polynomial. Before compact averaging its unique
largest exponent for the ordered $v$ is
$$
        \sum_{a=1}^d 2(d+1-2a)v_a ,
$$
with coefficient one. Choosing a nonconstant
term in even one determinant subtracts a positive
integer multiple of a positive gap. Every
exponent has integral entries between
$-2(d-1)$ and $2(d-1)$, since the two-line
polynomial has entries of absolute value at
most two. Unit averages change the lower
coefficients and preserve the leading one.
The scalar character on a starred block is
trivial.

Let $\alpha$ be the decreasing rearrangement
of the absolute values of all the entries
$2(d_j+1-2a)$, $1\le a\le d_j$. Every entry
is even, including possible zeros. For any
$u_1>\cdots>u_l>0$ the largest possible dot
product over all assignments is
$\langle\alpha,u\rangle$. Indeed changing a
negative contribution to positive increases
it strictly, and transposing two unequal
inverted entries increases it strictly. Equality
then requires the exponent vector $\alpha$.
It is attained. Match slots to positions of
the same absolute level, and take reciprocal
sign equal to the sign of the slot when nonzero,
arbitrary otherwise. Within each block the
positive slots are ordered first, then its
possible zero, then the negative slots in
decreasing signed order. The assigned $v$ have
exactly this order, since the absolute levels
control the order of the $u$. Every contributing
leading term therefore has coefficient one,
and a nonleading choice can never attain the
maximum. Every assignment so obtained is allowed
by I139. Their total coefficient $c_*>0$ is
independent of the good representative $N$.
In particular the conclusion holds for blocks
of quaternionic dimension one.

Put $B=2(\max_j d_j-1)$ and
$A=\{-B,-B+1,\ldots,B\}$. For each position $i$
use the polynomial
$$
     D_i(z)=\frac{Q_{\mathbf H}(z)}{Q_{\mathbf H}(\alpha_i)}
          \prod_{\nu\in A,\ \nu\ne\alpha_i}
                        \frac{z-\nu}{\alpha_i-\nu}.
$$
It is defined by I138 even at repeated levels.
The product of $D_i(\partial_{u_i})$ kills
all terms with $R\ne\varnothing$ by I141 and
commuting derivatives. In the other terms it
retains precisely
$$
                   c_* e^{\langle\alpha,u\rangle}\Theta_N .
$$
No good trace is evaluated pointwise. Test in
$u$ with a bump of integral one times
$e^{-\langle\alpha,u\rangle}$ and in $W_0$
with the arbitrary prescribed residual test.
Equivalently use the transposed polynomial on
this bump as in I25. Its support stays in the
box. Thus a linear relation on the starred
column traces gives the same relation on the
good traces, after division by $c_*$. The
operator can be chosen once for the list even
though the box may depend on the residual test.

## I143. Extracting the ordinary signs on the full group

Let $\mathbf D=\mathbf R$ and put $s_i=q_i=\pm1$.
First fix the lifts in $M$. Represent $s_i e^{u_i}$
on the linear preimage by the root $\zeta_i=1$
if $s_i=1$, $\zeta_i=\mathrm i$ if $s_i=-1$.
Use the residual lift in the complementary block.
By [J144](../parabolic/mp-levi.md) the products of
the preimages commute across the different blocks
and have the prescribed simultaneous sign relation.
Conjugation taking an axis to its mate preserves
this reading. Indeed a compact quarter turn in that
plane inverts the positive path from the identity,
so inverts its lift by uniqueness. The sign and
the quarter turn commute in the compact determinant
cover. Both lifts commute with the other blocks by
the block law in [J142](../parabolic/mp-phase.md).
Permutations preserve the total root by conjugation
in the linear preimage. Hence on every assignment
with $R=\varnothing$ the common factor is exactly
$\prod_i\zeta_i$. Divide by it for each sign choice.
It is independent of all $u_i$, so this does not
affect the equations on retained axes. Changing a
residual sheet changes both the genuine trace and
the reading on the lift by the same sign. At
residual rank zero use the two-point group as
before. There is no root in the other three rows.

For $R=\varnothing$ the two opposite real Hom
spaces for assigned lines $x_i=s_i e^{\epsilon_i u_i}$
and $x_j=s_j e^{\epsilon_j u_j}$ in a common
linear block give
$$
 \big|(1-x_i/x_j)(1-x_j/x_i)\big|^{1/2}
                       =\frac{|x_i-x_j|}{|x_ix_j|^{1/2}}.
$$
The determinant sign on a marked block is the
product of the $s_i$ in that block. Linear
characters have no further dependence. Thus
after the common division the all-linear part
is exactly the assignment sum of
[I25–26](paired-tests.md) times $\Theta_N$.
Use all assignments, including at a maximal
plane in $D$, by I139. A change of residual
frame acts by the full residual group, so in
particular there is no determinant correction
acting on just one residual trace.

Apply the operator (I23) with the good polynomial
$Q_{\mathbf R}$ in I138. All retained assignments
vanish by I141. For the all-linear ones use (I25)
in decreasing signed log modulus order within
each block. The largest exponent vector has
the sorted absolute values of the string entries.
Every assignment giving that vector has leading
coefficient one before the signs, since the
Vandermonde expansion has its unique maximum
in that order. The reciprocal choices are forced
off zero and both possible at zero. Test with
(I24) and take the signed average for a fixed
subset of the axis positions. By (I26–27) the
result is zero unless the subset has exactly
$b_v$ positions of each absolute level $v$,
where $b_v$ counts the slots on the marked
blocks at this level. When these counts match,
the multiplier is
$2^o\prod_v b_v!(n_v-b_v)!>0$ where $n_v$ counts
all slots at that level and $o$ counts the odd
blocks.

For clarity the assignment sum uses **labelled**
blocks. Thus only the number $r_a$ of marked
blocks of each size matters. For a largest
size $a>1$ the level $(a-1)/2$ counts two slots
per marked copy and none from a smaller size.
Remove the recovered multiset and repeat, then
read any size-one marks at zero. This recovers
all $r_a$ for I132 whether the first or the last
copies in each tie are chosen. The positions with
the required counts exist by matching marked
slots to slots of the same level. Consequently
a trace relation yields, for each separate list
of the $r_a$, the corresponding relation on the
good traces. The full group calculation uses
neither the split-frame selection of I27 nor
an isomorphism between the two special restrictions.

## I144. Independence of the residual traces

Apply the last trace test in [chapter 6](../../src/chapters/written_separation.tex)
to the actual full residual group. Here is a proof
also when the group is disconnected. A linear
relation from I142 or I143 holds for every smooth
compactly supported test, since we were free to
choose residual chart supports and sum by a finite
partition. Let $e$ be a finite sum of compact
isotypic projections meeting each of the finitely
many positive residual simples. Its range in each
is finite dimensional. Each projection is integration
against the compact character projector for the
full compact group, including the covering kernel.

Take bumps of integral one shrinking to the identity
with nonnegative Haar densities. Translate on the
left by any $k$ in the compact group, differentiate
on the left by any enveloping word $a$ and convolve
on both sides with the measure for $e$. The resulting
functions are again smooth compactly supported.
Their traces converge to
$$
                    \operatorname{tr}(e\,dU(a)U(k)e)
$$
on the corresponding representations. In fact the
bump operators converge strongly to the identity.
The map $e\,dU(a)$ on smooth vectors extends boundedly
by moving the adjoint word to the fixed finite
smooth range of $e$. There is only a finite trace
on that fixed range to take. Thus the same relation
holds for all sums of words times compact letters,
which form the acting algebra by covariance.

Choose a basis of each $eN$ and put the basis
vectors in separate copies of that simple.
Their combined tuple generates the finite direct
sum over all the residual classes. Otherwise a
nonzero map to one of the simples would kill
the tuple by semisimplicity of the finite sum.
Such a map is a scalar row on just the copies
of that simple, since an endomorphism has an
eigenvalue on some nonzero finite isotype and
the kernel after subtraction is a subpair.
This contradicts linear independence of its basis.
Consequently a sum of words times compact letters
can act on the chosen bases as identity on just
one and zero on the rest. The trace relation gives
its coefficient times the positive dimension of
that basis equal to zero. This proves independence.
It covers a compact residual group, the trivial
group and a residual two-point group as well.

## I145. Coverage on all six full groups

Take any nonempty half bad list with $bh>0$.
A relation among the multiplicity columns of
I132 gives the same relation among their traces
by the finite orthogonal decompositions and
I135. For the starred rows apply I142. For the
ordinary rows apply I143 separately to each
sign count, with all choices in $D$ and the
total root in $M$. By I144 every coefficient
is zero. Thus the multiplicity columns are
independent. By [I133](mixed-plane.md) every
simple pair occurs and has a positive invariant
form. This uses only traces of the **constructed
positive representations**. No candidate pair
needs a prior trace or realization.

For $bh=0$ use the emptiness in I131. For one
bad pair the shorter argument [I117](mixed-operators.md)
applies directly. With no bad rows use
[I92](good-records.md) and
[I109](orthogonal-return.md) on the full good
packet. In this last case the columns are precisely
one representative per simple and the multiplicity
matrix is the identity. This proves the six isometry rows on
pairs under precisely the prescribed ideal and
sector. Use UH1–4 for integration and I21–24
with I30–32 to return to the given action.
Neither irreducibility of each column nor the
comparison of signed cycles under induction
is required for this implication.
