# Continuation on the two flag bases

[Counting v4, (4.4)–(4.5) and C-6.14](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=29) · [#758](https://github.com/jiajunma/unipotentrepn/issues/758) · [Regular pairs](extensions.md) · [Integral lines](frames.md) · [Change of system](nonintegral.md)

We compute the action on the flag families. The calculation
uses two elementary identities, one on a projective line
and the other on the affine torsor of determinant-one
frames. In particular, dimensions of Weyl representations
will not be used to compare specified vectors.

## W1. Coherent family maps

Use the notation of E5. For every $\lambda\in\Lambda$ put
$$
 \begin{aligned}
   (A_R E_\gamma)(\lambda)
     &=\sum_i(-1)^i[H^i(Y,\mathcal I_R(\gamma,\lambda))],\\
   (A_R B_\gamma(1))(\lambda)
     &=\sum_i(-1)^i[H^i(Y,\mathcal L_R(\gamma,\lambda))].
 \end{aligned}                                                     \tag{K48}
$$
Here and hereafter use the complex vector space on
all primed symbols at $v=1$. Both rows give coherent
families and agree as the indicated single linear map.
For finiteness apply D4 and L4 of the flag argument at
each scalar parameter. The invariant symbol and compact
symbol bounds used for admissibility require only the
scalar and the equivariance conditions. The central
action on cohomology is the specified one by L2,
also for singular weights. Thus these are classes of
admissible finitely generated pairs in the prescribed
block, with the full group action.

For a character $\beta$ of the complex matrix torus,
write $\mathcal B_\beta$ for the line bundle of
fibre character $\beta$. Tensoring with this line
takes the two objects at $\lambda$ to the corresponding
ones at $\lambda+\beta$. Indeed the diagonal Lie
action changes the vertical weight by $\beta$ as
in L3. It is an exact equivalence with inverse twist,
preserves (K12) with precisely the indicated increment,
and commutes with normal extension and open push
by local trivialization, or by restriction and
adjunction for an equivalence. It therefore also
takes the unique simple submodule to the required
one. For a finite tensor from (6.1) take the
trivial vector bundle with that action. Its stable
filtration by the Borel weight lines at the base
flag, transported by the complex group, is an
equivariant bundle filtration with these lines
as quotients. The tensor filtration is exact over
functions since the bundles split locally, and
is stable under the diagonal Lie letters and all
compact components. Only the successive quotients
need scalar vertical actions. The cohomology
Euler sum therefore satisfies exactly the tensor
equations, with weight multiplicities. This also
covers virtual tensors by linearity. The compact
values of these tensors are the ones through
$\iota$ by the analytic weight calculation.

At a regular antidominant point for $R$ on the
integral roots the cohomologies reduce to sections
by L3 and give (K46). Evaluation is injective
and onto there by C-4.1. This proves both the
compatibility in (K48) and that $A_R$ is an
isomorphism onto the primed coherent space.
For the use of the primed sector take the central
projector commuting with tensors or restrict to
the indicated simple basis at evaluation.
Every necessary regular point exists by adding
large multiples of $-2\rho_R$.

For $w\in W_\Lambda$ there is a covariance
formula with the cross action of (4.5),
$$
                A_{wR} E_{w\times\gamma}
                          =w(A_R E_\gamma).                      \tag{K49}
$$
In fact the marking changes to $\xi w^{-1}$,
giving the same physical flag at the new system.
The physical scalar at $\lambda$ is the old one
at $w^{-1}\lambda$. The increment of (4.5)
is exactly the difference that evaluates
$\Gamma$ at $w^{-1}\lambda$ and replaces its
reference delta by the new one. The latter
cancels in (K12), while the physical $p_y$
does not change. Thus the two operators have
the same leading label and ordinary extension
by E5. This proves (K49) at every parameter.
It is a formula comparing **different** systems.

## W2. Relative operator calculus

We record explicitly how to use (K32) for the maps
below. Use left notation by converting both sides
with (K30). For a smooth map $p$ with fibre dimension
$r$ the ordinary operator pullback on the left uses
the pullback of the function module and the chain
rule. Its analytic test is smooth pullback with
shift $[r]$ by the product calculation in E3 in
local coordinates. Direct image is computed by
$$
               Rp_*\big(\Omega_{p}^{\bullet}
                                  \otimes M\big)[r]              \tag{K50}
$$
with the relative connection differential. Indeed
the transfer on product coordinates is the operator
ring on the base with the ordinary function module
in the fibre variables. Resolve this last module
by the left Spencer complex. Tensor and cancel
the base volumes in (K30) to get (K50). The base
operator action uses horizontal lifts. Changing
a lift by a vertical field changes the Lie action
by the differential anticommutator of contraction
with that field. This is the ordinary Cartan
formula, checked on functions, sections and
one-forms by the Leibniz and curvature-zero rules.
Thus the action on cohomology for a projectable
field can also be read by letting the actual field
act on the coefficients and on relative forms.
The relative complexes glue by (K32), and the same
calculation with a global vertical difference
gives the homotopy also on the chart complex.

In particular for equivariant maps the actions on
the direct image cohomologies are strong. On the
relative complex the derivative of the group acts
by the projectable fields just described. More
intrinsically, pull (K32) to the product with the
group, constant in the group variables. This
commutes with the image by the affine chart
resolution and flat pullback, and the action
identification is an operator map in all variables
as in E3. Differentiating it gives the assertion.
The same argument identifies the group actions
in (K39) for such maps. The local projection
calculation works with additional frame tori.
For a subtorus acting freely with trivial stabilizer
values on the powered action, take invariant
sections in that direction. This is inverse to
ordinary operator pullback by the weight argument
of O5 with vertical value zero. One can also take
a specified scalar weight in the remaining torus.
On product charts these operations commute with
relative forms and images along the other variables
by exactness of weight spaces. Lie letters are
computed by the same lifts. This describes any
twisted partial flag operators used below by
ordinary ones before taking their weights.

## W3. An integral wall

Let $\alpha$ be simple in $R$ and integral. Then
$$
                 s_\alpha A_R=A_R(1+U_\alpha(1)).                 \tag{K51}
$$
Choose $q$ regular antidominant on the integral
system and put $h=-\langle q,\alpha^\vee\rangle>0$,
so $\tau=1-h$ in R4. We prove the identity on any
coherent equivariant module $\mathcal M$ of this
twist, transported to $s_\alpha q$ by the line
$\mathcal B_{h\alpha}$. This suffices on the
ordinary extensions by W1.

First normalize by (K14), writing
$M^0=\mathcal M\otimes\mathcal B_{-\tau\omega}$.
Use $\widehat G$ for this temporary twist, so
a line for $\omega$ is available. By W2 it
is the model on $Y$ of a module on $X_\alpha$
obtained by descending under scaling. Indeed
on $X$ changing the torus weight by $-d$ times
a character implements the line twist by O5.
In the coroot direction the new weight is
zero. In (K13) take direct image under $\pi$
and ordinary left pullback under $\pi$, then
return to the original twist by
$\mathcal B_{\tau\omega}$. This defines a
bounded complex with coherent cohomology by
F1, W2 and smooth pullback. For the last
coherence assertion use product charts, where
the added constant connection is finitely
presented. The kernel values after the last
twist are the original ones since the central
actions on the partial line are trivial on
the variety and retained on the coefficients.

Its class on (K46) is $U_\alpha(1)$ of the
original class. In fact the de Rham calculation
is (K17) by (K39) and W2. For a simple input
use E4, R4 and R5. The shift for descending
under scaling is undone in pulling back to
the original frame space. The assertion for
every input follows by additivity, with (K46)
applied to alternating cohomology of the complex.

It remains to compute the global sections Euler
class of this operation in the original block.
Write $\bar\pi:Y\to Y_\alpha$ for the flag
projection and put
$$
                 V=\bar\pi_* \mathcal B_{\tau\omega}.
$$
This is a homogeneous vector bundle with no higher
images, since the line has degree $-\tau=h-1$
on the projective line. In fact the positive
weight-one fibre is the tautological line of
the two-column model. The sections of its
$(h-1)$-st dual power are binary forms, with
a fixed central character from the original
line. Their Borel weights are
$\tau\omega+i\alpha$ for $0\le i<h$ by the
two coordinates. The radical of the parabolic
acts trivially on the fibre bundle over that
line since it is contained in every flag
radical there. The relative cotangent line
has fibre weight $\alpha$.

By (K50), the projection formula for the
bundle $V$ and the vanishing just proved,
the desired Euler class is the Euler class
on $Y$ of
$$
       \bar\pi^*V\otimes
              [M^0\longrightarrow\Omega^1_{\bar\pi}
                                           \otimes M^0][1],       \tag{K52}
$$
where the unshifted first term is in degree
zero. To verify the formula one may first do
both pushes on a product chart over a partial
frame. Taking the horizontal weight gives the
relative differential on $M^0$. Pulling the
result back and twisting by the return line,
then taking line cohomology, tensors the
partial result by $V$. Pushing that tensor
back inside the first relative complex gives
(K52). The maps are equivariant and use the
projectable Lie action on relative forms from
W2, so this computes the diagonal pair action.
The temporary covering values cancel also on
this expression.

Filter $\bar\pi^*V$ by its Borel line filtration
as in W1 in **each term**. The two lists of
twists of $\mathcal M$ after cancellation are
$i\alpha$ with $0\le i<h$ in degree $-1$ and
$(i+1)\alpha$ for the same indices in degree
zero. Each has admissible finite cohomology in
the sense of D4, so the hypercohomology Euler
class is the difference of these sums even
though the relative differential need not
preserve the filtration. It telescopes to
$$
    [R\Gamma(\mathcal M\otimes\mathcal B_{h\alpha})]
                             -[R\Gamma(\mathcal M)] .
$$
Here brackets on a complex denote the alternating
sum of its cohomologies. This proves (K51) by
evaluation injectivity, since $s_\alpha q=q+h\alpha$.
It includes $h=1$ with a single line in each list.

## W4. An affine determinant test

For a nonintegral simple $\alpha$ put $R'=s_\alpha R$.
We claim
$$
                     A_R=A_{R'} T_\alpha(1).                      \tag{K53}
$$
The integral positive systems agree, so use a
single regular $q$ antidominant for both. Work
on $X$ and use left operators. For a module $M$
at the input take on the space $W$ of S1 its
ordinary operator pullback $P=p_1^* M$. Apply
$p_{2+}$. This gives a bounded coherent complex
on the output frames and sends the test of
a simple to (K19). Here is the verification
for the nonproper part of this assertion.

Compactify as in S1. Near the missing section
use the coordinates there, in particular
$x=w/z$ for the input frame with first-line
section $w$ and missing divisor $z=0$. By
the Euler argument of O5 in the scaling
direction, in these coordinates $P$ is the
exterior product of a coherent module on the
first-line chart, the ordinary constant connection
in the extra affine direction and a rank-one
module in $z$ with nonintegral Euler eigenvalue.
For example in the old scalar coordinate the
eigenvalue is $-\tau$ on the chosen weight,
so in $z$ it is $\tau$. This local description
follows by taking the chosen torus eigenspace
in a product chart and multiplying by all
Laurent powers. Taking that eigenspace gives
a coherent module over the other operators
by the same finite generation argument as
in O5.

The direct extension is ordinary localization
since the inclusion is affine. In one variable
the localized module with $z\partial$ eigenvalue
$\tau$ on its generator is the quotient by
the single relation $z\partial-\tau$. Indeed
differentiating gives every negative power,
since no factor $\tau-j$ vanishes. Normal
ordering as in F6 proves independence. On
the analytic test at zero the transposed
differential, up to sign, has diagonal entries
$j+1+\tau$ on the nonnegative powers. It has a
convergent inverse since these numbers avoid
zero and grow linearly. Thus that test vanishes
at the missing section and agrees with ordinary
extension with zero stalk there. The calculation
remains valid with a coherent module in the
other variables by resolving it locally as in
O1. The coefficientwise inverse converges on
smaller polydiscs in all parameters. This proves
coherence and the comparison for the open part
of the compactification. Now apply F1, (K39)
and W2 to the projective projection. On the
ordinary open the test is the pullback shifted
by one, so the output at a simple is precisely
(K19), with its equivariance by the same
restriction and action argument as in E3.
In particular (K46) on the output computes
$T_\alpha(1)$ on the input classes by S1–S4.
All statements here use the torus of the output
identified by $s_\alpha$ as in S1.

## W5. The two relative derivatives

We calculate sections of this operator image.
The right action of the rank-one group on the
two columns gives operators $E,F,H$ on $P$ by
differentiation along
$$
 (x,x'+b x),\qquad (x+b x',x'),\qquad
                         (c x,c^{-1} x') .
$$
For $H$ use the logarithmic derivative at
$c=1$. They satisfy
$[H,E]=2E,\ [H,F]=-2F,\ [E,F]=H$, as follows
by acting on the two columns and then by the
operator relations. These are the derivatives
of right motion of the arguments. They commute
with the left Lie and compact actions. With
respect to the powered torus on **sections**
the action of $a$ uses argument multiplication
by $a^d$ on the first frame and by $s_\alpha(a)^d$
on the second. Thus $H$ acts as the coroot
differential of this action divided by $d$.

On inverse images in $W$ of affine charts in
$Y$ via the **first** flag projection, $E$
is locally nilpotent on sections of $P$ and
$\ker E$ consists exactly of the sections
from the first frame. Indeed $p_1$ is an affine
translation torsor, with fibre derivative $E$.
These assertions in a translation chart are
polynomial differentiation over the coefficient
module and the assertions glue by a finite
cover. On these invariant opens $H$ is diagonal
with all weights nonintegral. The power kernel
acts by (K11) since a $d$-th root of unity on
the coroot fixes both frames. Consequently the
weights are congruent to $-\tau$ modulo integers.
All sections are finite sums of weight sections
by the algebraic torus action.

For any vector space $C$ with these three properties
one has
$$
       C=\bigoplus_{a\ge0}F^a\ker E,\qquad
                F\text{ injective},\qquad C/FC=\ker E             \tag{K54}
$$
where the last identification is induced by
inclusion. For a primitive vector $u$ of weight
$p$ the identity
$E F^a u=a(p-a+1)F^{a-1}u$ follows from the
brackets. The iterated coefficient of $E^a F^a$
is nonzero. Thus the largest power in any finite
dependence is impossible by applying that many
$E$'s, after separating weights. Conversely for
a weight vector with last nonzero derivative
$E^a c$, subtract the unique multiple of
$F^a E^a c$ killing that derivative and continue
downwards. This gives the decomposition, and
both other assertions follow from the same
nonvanishing.

By (K50) the relative complex for $p_2$ is
$$
                         P\xrightarrow{F}P\eta_F
$$
in degrees $-1,0$, where $\eta_F(F)=1$. On the
above opens the two terms have no higher
cohomology. Indeed the frame preimage of an affine
open is affine and $p_1$ is affine. The same holds
on intersections. Thus the alternating cover
complex computes the global image cohomology
by the relative complex, even though the opens
used are defined by the first projection.
Inclusion of the $E$-kernel times $\eta_F$ in
degree zero is a quasi-isomorphism on this
calculation by (K54). This comparison respects
restrictions and left Lie and compact actions.
For compact action use also the pulled back
covers on the product with the acting group as
in D4. The functional $\eta_F$ is invariant
under left motion and has **weight $d\alpha$**
for the paired right power action on sections.
Indeed argument multiplication by $a^d$ sends
the tangent $F$ to $\alpha(a)^d F$, by conjugating
the negative root vector by $a^{-d}$.

It follows that the weight $-dt$ of the original
section complex becomes $-dt+d\alpha=-dt'$,
where $t'=q+\rho_{R'}$ is read in the fixed
abstract coordinates. All other weights shift
in the same way. The identification is exactly
the output convention of S1 and preserves the
central sector. Taking these weight spaces in
derived global sections is the same as taking
global sections on the flags after O5, because
the torsor is affine and taking weights is exact.
Thus the original and output alternating classes
agree at $q$. By W4 the output class is evaluated
by $A_{R'} T_\alpha(1)$ and the input by $A_R$.
C-4.1 gives (K53). In particular one must use
(K22) on paired genuine rotations. No permutation
assumption for those symbols is made in (K54).

## W6. The based map of flag families

For the original block embedding write $P$ for
(K23) on its first copy at $v=1$. In this paragraph
it acts on the ordinary symbols. Put
$$
       \varphi_R=A_R P(A_{R_b}\otimes A_{R_g})^{-1}.              \tag{K55}
$$
This map is independent of $R$. To check an
integral adjacent change, (K49) and (K51) give
$$
   A_{s_\alpha R}
       =A_R(1+U_\alpha(1))\,P_{s_\alpha}^{-1},
$$
where $P_s$ permutes the paper symbols by
$s\times$. Each factor on the right after
$A_R$ respects (K23) and agrees on it with
the corresponding change in the active factor
tensored with the identity. For the first one
use C4. For the permutation use (4.5) and
C-6.12. The same argument works when the
other factor is empty. For a nonintegral change
use (K53) on both sides and C4. The maps in
(K53) are invertible by S3–S4. Thus (K55)
is unchanged across each wall. All systems are
connected by such steps, by following a generic
line segment between chambers, avoiding
codimension-two intersections.

For $w\in W_b\times W_g$ apply (K49) on all
three groups and use cross equivariance again.
It gives $\varphi_{wR}=w\varphi_R w^{-1}$,
so the map intertwines this entire group,
including its elements outside $W(\Lambda)$.
It is injective by C-6.13 and W1. Moreover
it takes the product of the two families
$A_{R_f} B_f(1)$ to $A_R B_{\Phi_1(b,g)}(1)$
by U6. This proves the coherent and based
comparison for the flag families. For the
paper take $R=-R_0$, so dominant points in
the paper are antidominant on the integral
roots of this system.
