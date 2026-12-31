# The open graph and the star product

[JAMS 6.7 and 7.1–8](https://doi.org/10.1090/jams/1082) ·
[#3](https://github.com/jiajunma/unipotentrepn/issues/3) ·
[compact version](../../src/chapters/written_rallisbound.tex) ·
[the actual smooth embedding](embedding.md)

Use an original group $A$, final group $U$ and the ambient
group $R$ on the reversed first space plus the second.
Write $n,m$ for the two complex dimensions. In the split
comparison $m=n+2\kappa$, the ambient space has dimension
$2l$ with $l=n+\kappa$. Write $\epsilon$ for its symmetry
sign, $c=1$ in ordinary and $c=2$ in quaternionic types,
$a=c/2$. Let $X,X'$ denote the given smooth actions on $A$
paired by a continuous nondegenerate invariant bilinear form.
Use all compact components. For metaplectic groups lift the
two blocks by the specified maps with reversed compact root
on the reversed block, and use the required genuine actions.

## O1. Orders before opening the orbit

For the arbitrary doubled group the polar coordinates of
$(h,1)$ are those of $h$ padded with zeros. Indeed the
positive singular values and their multiplicities give
these coordinates, reversal preserves the positive metric,
and additional dimensions have singular value one.
The row constant for $R$ exceeds that for $A$ by $m$,
including either parity of the orthogonal groups. Thus the
two spherical bounds (PI2) give
$$
 \Xi_R(h,1)\le C(1+T)^d\Psi_A(h)^m\Xi_A(h),
               \qquad \Psi_R(h,1)=\Psi_A(h).
$$
For orders $\mu,\lambda$ on $A,R$ with
$\mu+\lambda>-m$, multiply the coefficient estimates,
restrict and use the radial density. The two spherical
factors cancel the growing exponential and the remaining
bound is polynomial times $\exp(-a(\mu+\lambda+m)T)$,
integrable on the chamber. At compact rank zero use finite
mass. The resulting absolute bound is a product of continuous
seminorms. The star pairing therefore extends to the two
completed projective tensors, still by the coefficient
integral, by the $L^1$ argument of [I1](integrals.md).
The quotient by its closed left radical is a smooth Fréchet
action of $U$ of moderate growth by tensoring, restriction
and passage to the quotient. For smoothness on these tensors,
differentiate on finite sums. Uniform bounds on compact
sets for the orbit and all derivative operators follow from
the tensor seminorms and continuity of all Lie words on the
factors. Uniform convergence along coordinate segments
gives the derivative formula on the completion.

For a split space of size $2l$ take a scalar Siegel series
of character $\chi$ with $|\chi|=|\det_{\mathbf C}|^\beta$
on the maximal plane. Its reciprocal uses $\chi^{-1}$. The
radical is the exterior square for $\epsilon=1$ and the
symmetric square for $\epsilon=-1$, by the adjoint equation
between the opposite planes. Thus its modulus is
$|\det_{\mathbf C}|^{l-\epsilon}$, multiplying the diagonal
weights after complexification. The product of reciprocal
sections transforms by the inverse modulus, the tangent
Jacobian on the flag. Compact probability integration
therefore pairs the series invariantly. It is nondegenerate
by taking the conjugate compact test, since the character
has modulus one on the compact stabilizer.

For $g^{-1}k$ take triangular decomposition adapted to a
complete Witt frame of the plane. Write $h_i$ for the real
diagonal logarithms, starting at $i=0$. There are $l/c$ of
them and the logarithm of the absolute determinant on the
plane is $c\sum h_i$. This follows from the real or
quaternionic triangular factors, all compact diagonal
matrices having determinant of modulus one. Bounding the
two compact pictures by their suprema leaves the positive
majorant
$$
        \int_K\exp\big(-a(l-\epsilon+2\beta)
                      \textstyle\sum h_i(g^{-1}k)\big)\,dk .
$$
The coefficient of $h_i$ in $\rho$ is
$a(2l-\epsilon-c)-c^2 i$ by (XI2). Its difference from
$a(l-\epsilon+2\beta)$ is bounded in absolute value by
$a(l-c+2|\beta|)$ for $l>0$. Also
$\sum|h_i|\le T(g)$. Indeed take the diagonal minor of the
full triangular factor choosing the expanding entry in
each reciprocal pair, repeated $c$ times. Compact diagonal
units can be removed or retained in whole blocks. Its
absolute determinant is $\exp(c\sum|h_i|)$, bounded by the
norm of that exterior power, at most $\exp(cT(g))$. Thus
the majorant is bounded by
$$
         \exp(a(l-c+2|\beta|)T(g))\,\Xi_R(g)
$$
by inversion symmetry. It has order $c-l-2|\beta|$ and
does not depend on the plane or phases. For $l=0$ take one.
The compact model is admissible of finite length by C3,
C6 and C8 with the scalar Levi character. At the trivial
flag use the character itself.

Consequently the strict bound in 7.5 is precisely
$$
                       \mu>2|\beta|-\kappa-c .                 \tag{O1}
$$
All estimates include the reciprocal modules, the same
scalar integration measures and the actual preimages of
the parabolics.

## O2. Frames, densities and the diagonal character

Suppose the original space embeds in the final one with
split perpendicular complement. Fix a real-structure-stable
isotropic $\kappa$-plane $E$ in it and let $P\subset U$
be its stabilizer. Identify $E^\perp/E$ with the original
space. A maximal ambient plane projecting onto the reversed
first space meets the second in a plane $E'$ of dimension
$\kappa$. The isotropy equation puts the second entries in
$(E')^\perp$. Modulo $E'$ they give the graph of an isometry
from the first space with its original form, onto by dimension.
Conversely take the inverse image of such a graph. These are
smooth coordinates by solving on pivot minors. Thus in local
compact frames $k$ of $U/P$ the open locus has coordinates
$$
                (h,k)L_0,\qquad
           L_0=\{(w,w+e): w\in V_A,\ e\in E\}.
$$
The fibre variable runs over the matrix group of $A$. Use
lifts and normalized kernel mass for a cover. Equally, the
middle isometry in $U$ alone moves through the fibre, so
this is the open homogeneous space of (7.15). The stabilizer
inside $U$ acts as the identity on $E^\perp/E$. It consists
of the linear block and radical, with their indicated
preimage. In a cover the choice of lift on the middle
identity is absorbed by the other factor.

This locus is conull. On each component of the compact
frames some frame gives full projection. In the orthogonal
case either sign of each nonempty definite space of $R$ can
be obtained by a reflection on one of its two summands,
preserving the open condition. This also works for $\kappa=0$.
The other compact matrix factors are connected by moving
successive complex unit vectors for unitary transformations or
quaternionic unit vectors with their mates. The rank minors
are analytic, rational in translated Cayley charts. A minor
nonzero at one point cannot vanish on another open box of
the same component by propagation along overlapping boxes.
The zero set of a nonzero polynomial is null by induction
using the one-variable root bound and integration. A finite
cover preserves this conclusion. At size zero the empty
projection is surjective.

Write $F$ for a section of the large normalized series and
$f_k(h)=F((h,k))$. Write $a_0,b$ for the linear and middle
parts of $p\in P$, in the product before any identification
of kernels. Let $\chi_0$ be the restriction to the linear
part and $\chi_1(b)=\chi((b,b))$ on the diagonal. The
element $(b,p)$ fixes $L_0$, with diagonal actions $b,a_0$.
The triangular remaining part acts trivially in the
character since its elementary matrices are commutators
with a diagonal dilation. The diagonal contribution
$\chi_1$ is quadratic. Indeed on ordinary linear groups
a scalar character is trivial on the connected
determinant-one part by elementary matrices. On quaternionic
linear groups the absolute complex determinant is positive
and its kernel is connected with Lie algebra the real
commutator algebra. Polar contraction reduces connectedness
to compact symplectic connectedness, and the bracket claim
follows by complexifying to the trace-zero algebra. For
the covered symplectic middle the diagonal of the deck
element maps to one by the block product of opposite
compact roots. This also holds in size zero. The diagonal
character descends to the matrix symplectic group and is
trivial by connectedness and its perfect Lie algebra.
Consequently $(X\otimes\chi_1)\boxtimes\chi_0$ descends
through the common kernel of the small Levi by genuineness.
On matrix orthogonal middles retain the possible determinant.

The large modulus restricts to the small modulus. The
middle determinant has absolute value one, and the small
exponent is $n+\kappa-\epsilon=l-\epsilon$ from the
middle rectangular block and the corner square. Factoring
$(h,kp)=(hb^{-1},k)(b,p)$ gives
$$
 f_{kp}(h)=\Delta_P(p)^{-1/2}
       \chi_0(a_0)^{-1}\chi_1(b)^{-1} f_k(hb^{-1}).             \tag{O2}
$$
The formula uses arbitrary $k\in U$ for the extension
off the compact picture. Both choices of lifts give the
same value with the indicated covariance.

For a reciprocal section $H$ the ambient invariant pairing
is, up to a fixed positive factor,
$$
                 \int_{K_U}\int_A f_k(h)H((h,k))\,dh\,dk .
                                                               \tag{O3}
$$
Indeed the half-moduli give the density on the base by O2
and Haar measure in the fibre is unchanged by the frame
change. The groups are unimodular by their invariant forms.
Thus this is the same density on the open up to a constant,
since the ratio is smooth and invariant on a transitive
orbit. Conullness gives (O3) on the whole flag.

## O3. The Schwartz subspace

In the open homogeneous coordinates of O2 take the
Schwartz sections in (7.17). In a finite collection of
relatively compact base charts with local compact frames
use all derivatives on the charts and all invariant
derivatives in $h$, weighted by arbitrary powers of
$$
                   M(h)=\max(1,\|h\|,\|h^{-1}\|)
$$
in the positive defining metric. These are the Schwartz
seminorms in this picture. Indeed the fibre is cut out by
the isometry and real structure equations, the inverse is
given by the adjoint, and right and left derivatives are
related by the adjoint coefficients of polynomial growth.
One can take the base charts by solving on nonzero minors
and orthonormalizing with positive square roots, shrinking
before taking closures. The compact transition matrices and
all their derivatives are then bounded. In these coordinates
polynomially weighted derivatives defined by the matrix
embedding are controlled by the displayed family and
conversely. To see the fibre assertion directly, at $h$
use the parametrization $h(1+Z)(1-Z)^{-1}$ on a fixed
small ball of skew $Z$. Each derivative of this chart
and of its inverse restricted at its centre is bounded by
a power of $M$ by the product and inverse rules. Its jets
are obtained from invariant derivatives by Taylor expansion
at the identity and conversely. The same description
pulls back on the finite cover. On the compact charts a
partition of unity hence gives a complete Fréchet topology
by uniform convergence of weighted derivatives. The
stabilizer covariance uses $\Delta_P$ on the linear part
by O2, as required by normalized Schwartz induction.

We check extension by zero including its topology. Use the
smallest singular value $\sigma$ of the projection of a
maximal plane onto the reversed space, counting as many
values as the dimension of that space. If $n=0$ everything
is compact. In a graph frame the domain of projection
orthogonal to its kernel consists of $(w,kw')$ with
$w'=h^{-1}w$ in the middle. Hence
$\sigma=(1+\|h^{-1}\|^2)^{-1/2}$, comparable with $M^{-1}$
since the adjoint relation makes the two operator norms
equal. As the projection is represented in smooth
orthonormal frames on a finite cover of the flag,
$\sigma$ is Lipschitz there by the minimum formula on the
dual unit sphere. Thus $\sigma$ is bounded above by a
constant times distance to the complement, when nonempty.

In the other direction write $h$ in compact polar coordinates
and let one largest nonnegative exponent tend to infinity,
leaving all the other exponents and compact factors fixed.
In orthonormal singular frames each affected plane line has
normalized coordinate pair proportional to $(e^{\pm t},1)$,
with the quaternionic mates changed together when present.
The limiting lines give a plane with deficient projection.
The length of this path from its initial value is at most
$C e^{-t}$ by differentiating the normalized pairs. Hence
distance to the complement is at most $C/M$. For compact
$A$ the whole graph locus is compact as a bundle and conull,
hence the entire flag.

All coordinate and scalar frame changes between the open
picture and smooth compact flags cost at most a power of
$M$ at each fixed derivative order. Here is an explicit
check. In a compact orthonormal frame of the moving plane
write $D$ for its projection to the first space. Then
$D^\dagger(DD^\dagger)^{-1}$ is a right inverse of
norm $\sigma^{-1}$ and $1-D^\dagger(DD^\dagger)^{-1}D$
projects to the intersection. Its second component
identifies $E'$ by a projection in the compact base.
Project the second rows of the right inverse to the
chosen middle to recover $h^{-1}$ up to compact frame
changes. Differentiating these formulas introduces only
powers of $\sigma^{-1}$, since the inverse Gram norm is
$\sigma^{-2}$. In the forward direction apply $(h,k)$ to
a frame of $L_0$ and form the orthogonal projector by the
inverse of its Gram matrix. Both the matrix and its inverse
on their images cost powers of $M$. Passing to local compact
frames of these projections has bounded derivatives on
shrunken charts. The Levi transition is obtained by
multiplication with these frames and restriction to the
fixed plane. Its entries and inverse have the same growth
bounds. Any derivative of a character uses its constant
Lie derivative on the logarithmic matrix differential, and
its absolute value and reciprocal cost fixed powers of $M$
by (6.5). This proves the assertion also in lifted charts.

Consequently all derivatives of a Schwartz section in
compact frames tend to zero to every order at the
complement. Extension by zero is smooth and flat there,
by the difference quotient at each boundary point,
inductively on derivatives. Conversely a flat smooth
section satisfies estimates of every positive power of
the distance for all derivatives by Taylor's formula in
compact charts at a nearest boundary point. The reverse
distance bound and polynomial frame costs give all the
Schwartz estimates. Both directions use only finitely
many seminorms per asserted estimate. This proves the
closed embedding as the intersection of the kernels of
the boundary jets. Invariance, smooth action and moderate
growth follow from the ambient series since the open is
block stable. Apply the same construction to the reciprocal
character on the same charts.

## O4. Integrating the open tensor

Let $Y$ be the smooth normalized small induction of
$(X\otimes\chi_1)\boxtimes\chi_0$, with $Y'$ the reciprocal
one from $X'$. They are smooth Fréchet of moderate growth
and finite length on compact types. Use the compact
model C3, finite generation and length C6 and derivative
bounds C8, with the given scalar extension on the product
Levi which descends by O2. At $\kappa=0$ simply take
the original actions with the indicated character.
The compact integral of the fibre pairing is invariant
by cancellation of scalar characters and the density
Jacobian. It separates in both directions by choosing a
local compact frame, a fibre test nonzero at a point and
a nonnegative bump in a neighbourhood where the real
part after adjusting phase stays positive.

On the open test space define
$$
            \mathcal T(F,x)(k)=
                 \int_A f_k(h)\pi(h^{-1})x\,dh .               \tag{O4}
$$
Use the reversed identification for the input action.
On the cover the two deck signs cancel. Every compact
derivative and seminorm on this integral is absolutely
controlled by the Schwartz seminorms of O3 and continuous
seminorms on $X$. In fact the source operator costs a
fixed power of $M$ for each seminorm and $M^{-b}$ is
integrable for large $b$ by the radial bound (PI2).
Integration on growing compact sets thus converges in
the Fréchet space, as do the differentiated integrals.
The result has the required covariance by (O2), setting
$h=s b$ on the right, which contributes $\pi(b^{-1})$.
Block translation proves equivariance under $U$ and
invariance under the simultaneous $A$ action, by left
translation of the fibre variable. Consequently the map
extends continuously from the completed projective tensor
to $Y$. Use the identical formula on the reciprocal spaces.

This map has a continuous linear right inverse. Split
a small section $y$ over a finite smooth partition of
unity with supports inside compact base charts. In each
local frame and on a relatively compact fibre patch form
$$
                  (k,h)\longmapsto
                    b(h)\pi(h)y(k)
$$
with $b$ smooth of compact support and integral one.
Here $k$ denotes the local base representative and $y$
includes the cutoff. On a cover take $b$ deck invariant
on both patches so these values have the prescribed sign.
Extend locally supported sections by zero, using the
transformations of O2 to recover the other frames. Formula
(O4) gives back $y$.

To verify that this construction lands in the completed
tensor with continuous dependence on $y$, work on a
coordinate box containing a compact support and extend
periodically from a larger box where the function vanishes
near the faces. Take the vector Fourier coefficients by
integration. In every seminorm they decay faster than
any power by integration by parts, bounded at each rate
by finitely many uniform derivative seminorms. Multiply
the scalar exponentials by another cutoff in the larger
box equal to one on the original support, extending them
as local scalar sections. Every required scalar seminorm
grows only polynomially in the frequency, since the
supports stay fixed. Thus the sum of these scalar sections
tensored with their vector coefficients converges for
every projective seminorm with the asserted continuity.
Its value is the original vector function. Indeed the
absolutely convergent series has the same coefficients,
and uniqueness follows by averaging against products of
the probability kernels
$|\sum_{j=0}^{d-1}e^{ijt}|^2/d$ with normalized circle
measure. These kernels concentrate at one by the geometric
sum formula. The same series can be integrated termwise
in (O4). Use finitely many smaller boxes and patches as
needed. This proves surjectivity in both pictures.

For compactly supported open tests, insertion of (O3)
in the star pairing and $s=t^{-1}h$ gives, up to its
fixed positive normalization,
$$
 \int_{K_U,A,A} f_k(s)H((h,k))
                 B(\pi(hs^{-1})x,x')\,dk\,dh\,ds
       =(\mathcal T(F,x),\mathcal T'(H,x'))_Y .              \tag{O5}
$$
The equality uses invariance to split the two translated
variables and the definition of the small pairing. It
continues to all completed open tensors. Indeed invariant
derivatives of a smooth cutoff of
$(1+\|h\|_{\rm HS}^2+\|h^{-1}\|_{\rm HS}^2)/j$ supported
where this quantity is at most two and equal to one
below one are bounded at each order uniformly in $j$.
This follows by differentiating the matrix factors on
the transition annulus. The cutoff is independent of the
compact frame by compact invariance. Rapid decay therefore
gives approximation by compactly supported tests in O3.
Use continuity and tensor density. The two surjections
and separation identify the left and right kernels
precisely. The constructed right inverses are continuous,
so the quotient identifications are homeomorphisms.
This proves 7.6.

## O5. Passing from open to arbitrary reciprocal tests

For arbitrary scalar sections the graph frame satisfies
$$
 |f_k(h)|\le C\|F\|_\infty
        \exp(-a(l-\epsilon+2\beta)T_h).
                                                               \tag{O6}
$$
The determinant of the plane factor is
$\det_{\mathbf C}((1+h^\dagger h)/2)^{1/2}$ since the graph
has metric twice the original one and its image has
metric $1+h^\dagger h$. The extra isotropic plane is
unchanged and perpendicular in this metric. Multiplying
reciprocal singular values gives $\prod(\cosh t_i)^c$,
including quaternionic repetitions. This proves (O6),
with $-\beta$ for $H$.

In (O5) take absolute values **before** integrating.
Put $\mu_-=\min(\mu,0)$. Submultiplicativity of the
greatest exterior power norm, with degree allowed to
vary, gives $T_{hs^{-1}}\le T_h+T_s$ since its logarithm
is $cT$. Thus the last coefficient is bounded by source
seminorms times
$$
             C(1+T_h+T_s)^b
             e^{-a\mu_-(T_h+T_s)}\Xi_A(hs^{-1}).
$$
With (O6) all other factors are radial in $h,s$. Average
in $h\mapsto hk_0$ for compact $k_0$. Tonelli and the
spherical product replace the last weight by
$\Xi_A(h)\Xi_A(s)$ by inversion symmetry. For
$\nu_A=n-\epsilon-c$ the two residual margins are at
least
$$
        l-\epsilon-2|\beta|-\nu_A+\mu_-
                =\kappa+c-2|\beta|+\mu_- .                     \tag{O7}
$$
If this number is positive, the radial density and (PI2)
give an integrable majorant, including both fibre
integrations.

There is an additional range in (O1) when $\mu>0$ and
$2|\beta|\ge\kappa+c$. For that range we only need a
dominating function in the **original** order of the
star integral. We now give a bound for the entire
range. For an arbitrary reciprocal $H$ use the cutoffs
of O4 in the open coordinates, extended by zero. Their
absolute values are bounded pointwise in compact frames
by $|H|$, and they converge to $H$ on the conull open.
For each fixed $t\in A$ the compact flag pairing against
$\Pi(t)F$ therefore converges by dominated convergence.
For the integral over $t$ use the positive majorant in
O1 for $R$, times the absolute coefficient bound on $X$.
It is integrable by (O1), independently of the cutoffs.
This proves convergence against any fixed pure left
tensor and pure reciprocal source vector. The bound is
by the product of one continuous left projective seminorm,
a continuous source seminorm on $X'$ and the uniform
compact scalar bound on $H$. Approximate any completed
left tensor by finite sums with error in this seminorm,
uniformly in the cutoffs. Hence vanishing on open
reciprocal tests implies vanishing on all pure reciprocal
tensors and by continuity on their completion. The same
proof with the two actions exchanged proves the other
direction of 7.7. No density of the flat sections in
the smooth compact topology is needed.

## O6. The surjection on smooth stars

Write $W,W'$ for the two radical quotients on the full
tensors. The open injections induce continuous maps
$Y\to W$, $Y'\to W'$ by O4 and O5. Their pairing agrees
with that of $Y,Y'$ after the fixed positive normalization.
The maps are injective. Moreover $W$ is separated by
$Y'$ by O5, and every nonzero vector in $Y'$ is detected
by $Y$. The pairing on $W\times Y'$ is continuous by
the open quotient map and the continuous right inverse
in O4. Apply B5 with source $Y$, reciprocal $Y'$ and
larger action $W$, which is smooth by O1. This proves
the equivariant homeomorphism in 7.5, also for the
reciprocal by swapping. The normalization can equivalently
be absorbed in that reciprocal pairing.

For later use we record the formula on compact types
directly. Under (O1) the right side of (O4) on arbitrary
compact-finite $F,x$ converges by compact radial cutoffs
inside a finite sum of compact isotypes of $X$. In fact
for each $k$ the right $K_A$ types of $f_k$ lie in one
fixed finite list by (O2) with compact middle $b$. As a
function of $k$ the sections lie in the left finite type
list of $F$, whose matrix coefficients also have finite
right list. Allow the fixed diagonal character. Translating
the vector integral and changing $h$ on the right show
the asserted finite type bound, independently of the
cutoff. Multiplicities are finite. Test against a dual
basis in $X'$. Equations (O6) and (PI2)–(PI3) now give
absolute convergence, uniformly in $k$, since the
single-variable margin is
$\kappa+c-2|\beta|+\mu>0$. The same holds in the
reciprocal series.

To identify this formula with the inverse of the
homeomorphism, test against the open quotient on the
other side using compactly supported graph tests. The
insertion giving (O5) is absolute when one fibre
variable stays compact. For the other variable use the
single-variable estimate with the dual test translated
over a compact set. Its continuous seminorms stay
bounded. Thus (O5) gives exactly the pairing of the
cutoff limit with the open test. These tests cover the
reciprocal by the right inverse in O4. This proves the
formula. Finally the map on compact-finite algebraic
tensors is onto the compact-finite small induction.
Those tensors are dense before quotienting. Project to
a finite list of $K_U$ types after applying the map.
The projection preserves the tensors because the large
scalar vector has finite compact span. Its target is
finite dimensional by C3, hence the projected images
are the entire target on that list. The diagonal
compact differences and Lie images for $A$ vanish by
translation and differentiation of the star pairing.
This proves (RB11)–(RB12) in the specialized notation.
