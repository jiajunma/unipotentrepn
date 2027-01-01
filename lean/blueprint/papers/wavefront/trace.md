# Local character tests on a real reductive group

[JAMS, Appendix A.1](https://doi.org/10.1090/jams/1082) · [Counting v4, (7.11)–(7.12)](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=51) · [#709](https://github.com/jiajunma/unipotentrepn/issues/709) · [#286](https://github.com/jiajunma/unipotentrepn/issues/286) · [#765](https://github.com/jiajunma/unipotentrepn/issues/765)

We give a calculus with one real parameter. Its products
require only Taylor coefficients and absolutely convergent
Fourier integrals. In particular we can test a character
at singular elements without first replacing it by a
function on the regular set.

Use a real reductive group $G$ as in Appendix A.1,
Lie algebra $\mathfrak g_0$, complexification
$\mathfrak g$, maximal compact $K$, with a nondegenerate
invariant real symmetric form when identifying the Lie
algebra and its dual. We need the usual finite component
and compact Cartan decomposition hypotheses of the
reductive class. Finite covers retain the entire preimage
of $K$. Use F1 on the identity component, extending the
compact actions algebraically on each finite span.
Here the connected compact algebraic group is the
complexification of $K^0$. This suffices even when
some other components act by outer automorphisms. All
compact types and the finite component actions are
retained. Use the following two kinds of **given** action.

* A continuous unitary action with smooth compact-finite
  vectors forming a finite length admissible pair.
* For A.3 a given smooth Fréchet action of moderate
  growth with that algebraic finiteness and admissibility.

Only the first action is used for the positivity arguments.
No existence or equivalence of smooth realizations will
be needed. Let $I$ denote the annihilator of the pair.
Write $\xi$ for a real functional, corresponding to $i\xi$
in the character convention of (A.1).

## T1. A polynomial bound on the compact types

Give the pair $X$ a word filtration from a finite compact
generating space. The associated module is finite over
the symmetric algebra of the noncompact tangent space.
Indeed an infinitesimal compact letter preserves each
filtered piece. The support is nilpotent. To see this,
the central words invariant under $K$ act by scalars on
a simple pair, by taking an eigenvector on a nonzero
finite isotype and then its invariant kernel. Hence each
satisfies a monic relation on the finite length pair.
For an invariant polynomial on the complex Lie dual
use its symmetrization. If components permute the
polynomials take the coefficients of the product over
those components of the linear factors with these
polynomials as roots. The connected adjoint action
fixes each polynomial so these homogeneous coefficients
are invariant under the entire group. The monic
relations imply that all positive degree coefficients
vanish on the support. Thus the original homogeneous
positive degree invariants vanish there, including
the linear central coordinates. The nilcone test is
[D2](../joseph/cone.md#d2-the-zero-set-and-the-jacobian).
The same test applies to the symbol ideal of $I$.

There are finitely many complex compact orbits in
this nilpotent slice. To check the assertion on a
complex nilpotent orbit use the fixed points of
$-\theta$ there, identifying the noncompact dual
with the noncompact summand by a form respecting the
Cartan decomposition. If this set is nonempty the
involution preserves the orbit. The fixed locus is
smooth. In coordinates at a fixed point average a
chart with its transform by the involution on the
source and its derivative on the target. The result
is equivariant with the original invertible differential.
The fixed tangent space at $x$ is
$[\mathfrak k,x]$, by decomposing a bracket into the
two eigenspaces. Thus the orbits of the connected
complexified compact group are open
there. More explicitly, the orbit map has
surjective differential onto the fixed locus, and
its constructible image contains an open set in
each component it dominates. Translating this set
gives openness at every orbit point. A finite type
space has only finitely many disjoint open orbits
of this kind. The complex nilpotent list is finite
by the triple argument in [the orbit calculation](../joseph/orbits.md).

For a finite equivariant symbol module use powers
of the radical of its annihilator to reduce to
a reduced support, since some power annihilates
the module. We may restrict to the connected compact
group. Restricting any full type $E$ gives an upper
bound on the dimension of its intertwining space and
preserves the sum of its constituent dimensions with
multiplicities. On each open orbit the sheaf is
locally free by generic freeness and translation.
For an irreducible compact type $E$, a map from
$E$ to its sections there is determined by the
linear map to one fibre. Take all open orbits at
once. The kernel of restriction is a fixed finite
module on the remaining smaller support. Induction
on the number of orbits and exact compact projection
give
$$
                   [E:X]\le C\dim E .                          \tag{T1}
$$
Indeed the filtration and its graded sum have the
same compact multiplicities by splitting each
finite stage. This argument includes nonreduced
symbols and gives one constant for all types.

Put $D_K=1-\sum X_i^2$ in an invariant orthonormal
basis of the compact Lie algebra and write $d_E$
for its scalar. The sum of $(\dim E)^2$ for
$d_E\le R$ is polynomially bounded. For any finite
selection take the corresponding compact matrix
coefficients. They have this total dimension by
compact averaging. On their span the sum of squared
$L^2$ norms of derivatives of length $j$ is at most
$R^j$ times squared norm by induction. On finitely
many relatively compact coordinate boxes covering
$K$, bound each first derivative in supremum by
finitely many of these $L^2$ norms. Multiply by
a cutoff on a larger box and integrate the mixed
partial once in each direction from outside the
support, then apply Cauchy–Schwarz. Thus a grid
of inverse polynomial mesh detects the functions,
since a unit function in $L^2$ of probability Haar
measure has supremum at least one. This proves
the bound by counting grid points. The finite
group case uses the points themselves.

## T2. The trace on the given action

In the unitary case use the original Hilbert space.
For the given smooth action we explain how to take
a Hilbert norm while preserving the compact traces.
Choose finitely many continuous linear functionals
$u_i$ separating a finite-dimensional subspace
meeting every simple subpair nontrivially. Such
a subspace exists. The sum of all simple subpairs
is finite semisimple since lengths are bounded.
Take one occurring compact type for each of its
finitely many isomorphism classes and take the sum
of the corresponding finite isotypes.

Take a symmetric compact generating neighbourhood
$D$ containing $K$ in its interior and stable by
both compact translations. It exists by compact
generation of a Lie group with finitely many
components, since the subgroup generated by a
neighbourhood is open and contains the identity
component. Write $\ell(g)$ for word length in $D$
with length zero on $K$. Volumes of $D^j$ grow
at most exponentially. Indeed cover $D^2$ by finitely
many left translates of $D$ and iterate. By moderate
growth $|u_i(U(g)v)|\le e^{c(1+\ell(g))}p(v)$ for
a continuous seminorm $p$. The group norms in the
definition are bounded on $D$ and submultiplicative.
Convolve $e^{-A\ell}$ on the right with a nonnegative
smooth bi-compact bump of integral one. Denote the
result by $w$. It is bounded above and below by
positive multiples of $e^{-A\ell}$ by subadditivity.
All derivatives along $g\mapsto g\exp X$ of fixed
order are bounded by constants times $w(g)$ by
differentiating the bump. For $A$ sufficiently large
$$
        \|v\|_B^2=\sum_i\int_G |u_i(U(g)v)|^2 w(g)\,dg
$$
is continuous, and $U(a)$ acts by right translation
with norm bounded on compact sets. We use unimodularity,
which follows from the invariant nondegenerate form
by taking absolute determinants. The kernel is group
stable, closed and hence differentiation stable.
On the compact-finite module it is zero by the
choice of the functionals, since vanishing in norm
implies vanishing of all the continuous functions in
the integral. The whole kernel is zero since finite
compact convolution approximates the identity. For
this last fact take a continuous approximate identity
on $K$ and approximate in $L^1$ by compact coefficients
as in V1. To check density for any compact group
here, take smooth self-adjoint bumps at one of mass
one and with shrinking supports. Their right convolution
on $L^2(K)$ is compact self-adjoint, by the continuous
kernel and uniform approximation by finite sums of
products. Its nonzero finite eigenspaces consist of
continuous functions and are invariant by left
translation. Evaluation at one expresses them by
matrix coefficients. A vector orthogonal to all
these eigenspaces is killed by all the bumps and
is zero by convergence to the identity on $L^2$.
This proves density also for $L^1$ by approximation
of bounded functions. Boundedness of the compact
translates of a given vector suffices in each
seminorm.

In the Hilbert completion $B$ the action is strongly
continuous by density and local boundedness. It is
unitary on $K$. Compact projections have the same
finite-dimensional ranges by continuity and density.
Thus the space is the orthogonal sum of the original
compact isotypes. In the smooth case it is a closed
right invariant subspace of a finite sum of the
weighted spaces $L^2(G,w\,dg)$. Denote the orthogonal
projection from this sum by $P$.

Write $P_E$ for compact projection by the character
integral and let $a$ be a smooth compactly supported
density. For $U(a)=\int U(g)a(g)$ integration by
parts in the left compact variable gives
$$
     \|P_E U(a)\|\le d_E^{-j}\int\|U(g)\|\,|D_K^j a|(g).
                                                                  \tag{T2}
$$
Right projection has the analogous bound. Translation
of the density shows that convolution produces smooth
vectors. The estimates persist with any prescribed
fixed number of derivatives.

By (T1), (T2) and the polynomial count, the sum of
the $P_E U(a)$ converges to $U(a)$ in trace norm.
Use the rank times the norm on each term and sum
over dyadic ranges. This gives the character
distribution, independent of the norm chosen.
Indeed both sides are determined by their values
on tests finite under both compact actions. Those
operators have finite rank and the trace is the
original one on the pair. Finite compact convolutions
approximate any test in all smooth seminorms on a
common compact support, by the approximation above.

Cyclicity with bounded operators gives conjugation
invariance and, on differentiating translations of the
test, the trace identity for commutators with Lie
letters. A word of $I$ on the left of a test acts by
zero. Approximate each output by compact convolutions
in every derivative norm, using continuity of all
derivatives under compact translation. The word kills
the resulting finite vectors. This proves the assertion
also on the given Fréchet action, by the continuous
injection into the norm completion.

## T3. Shrinking tests and their exact symmetries

Fix Lebesgue measure $dX$ and dual Lebesgue measure
$d\xi$ in dual bases. For a Schwartz function $f$ on
$\mathfrak g_0^*$ set, with $m=\dim G$,
$$
 \check f(X)=(2\pi)^{-m}\int e^{-i\xi(X)}f(\xi)\,d\xi,
 \qquad f(\xi)=\int e^{i\xi(X)}\check f(X)\,dX .
$$
For $0<h\le1$ put
$$
 Q_h(f)=\int\check f(X)\chi(hX)U(\exp hX)\,dX,\qquad
 L_h(f)=\operatorname{tr}Q_h(f),                                \tag{T3}
$$
where $\chi$ is real and even, one near zero and
smoothly supported inside a fixed exponential chart.
This is a density convention. In logarithmic coordinates
the density tested against the character is
$h^{-m}\check f(Y/h)\chi(Y)\,dY$. In particular we
need no choice of Haar constant. Fourier inversion in
these coordinates follows from the Schwartz inversion
calculation by linear change and the indicated scaling.

Use $O(h^\infty)$ to mean bounded by every positive
power with its own constant. For a smoothing operator
we include estimates after any fixed left and right
Lie derivatives, in operator norm, trace norm and
absolute sums of diagonal traces as in T2. On
Schwartz families the estimates below are bounded by
finitely many Schwartz seminorms for each required
order. On compact symbol or density supports these
may be replaced by finitely many uniform derivatives.
All such statements include bounded sets of tests.
The norm of $Q_h(f)$ is bounded uniformly by a constant
times $\|\check f\|_1$. Derivatives of fixed order and
absolute traces cost at most a fixed inverse power
of $h$ by (T2), changing variables in $L^1$ on the
chart. Changing the cutoff costs $O(h^\infty)$ since
the difference uses $|X|\ge c/h$. The same argument
applies with any fixed number of derivatives in
compact auxiliary parameters.

Taking $\operatorname{Ad}^*(g)\xi=\xi\circ\operatorname{Ad}(g^{-1})$,
we obtain
$$
\begin{aligned}
 U(g)Q_h(f)U(g)^{-1}
    &=Q_h(f\circ\operatorname{Ad}^*(g^{-1}))+O(h^\infty),\\
 L_{a h}(f)&=L_h(f(a\,\cdot))+O(h^\infty),\qquad a>0 .
\end{aligned}                                                     \tag{T4}
$$
These are changes of variables, uniformly with $g,a$
in compact sets, $a$ bounded away from zero. In fact the
second identity is exact with the same physical cutoff.
Thus $L_h$ annihilates infinitesimal adjoint derivatives
up to rapid errors by differentiating the first identity
and taking traces. In Hilbert norm $Q_h(f)^*=Q_h(\bar f)$.

Define $\Sigma$ by deleting from the real dual every
open patch on which $L_h$ is $O(h^\infty)$ on compact
smooth tests. It suffices to test each fixed function.
On a fixed compact support the rescaled functionals
at any prescribed power of $h$ are pointwise bounded,
hence equicontinuous. Indeed the closed sets defined
by a common integer bound cover this complete metrizable
space. One has interior by Baire, and taking differences
gives a bound near zero. This proves the required
finite derivative estimate at that power. Partitions
of unity combine finitely many patches. In particular
$\Sigma$ is a closed invariant cone.

## T4. The symbol calculus used by the trace

For smooth compactly supported frequency symbols
the product of the two tests in (T3) has the expansion
$$
             Q_h(f)Q_h(g)\sim Q_h(f\star g),
 \qquad f\star g=\sum_{j\ge0}h^j B_j(f,g),\qquad B_0(f,g)=fg.
                                                                  \tag{T5}
$$
Each $B_j$ is a finite sum of products of derivatives
of the two factors with polynomial coefficients in
the dual coordinates. In particular it vanishes off
the intersection of their supports. The meaning of
the expansion through $j<l$ is a remainder of order
$h^l$ in operator norm and $h^{l-C}$ in each of the
stronger estimates of T3, where $C$ depends on the
estimate but is independent of $l$. It will always
be possible to take $l$ arbitrarily large before
taking an asymptotic coefficient.

Here is a proof including uniformity. Make the initial
charts small enough that the product stays in a larger
chart. In their logarithms set
$$
       Z=h^{-1}\log(\exp hX\exp hY).
$$
Substitute $Y=h^{-1}\log(\exp(-hX)\exp hZ)$ for fixed
$X$, using the absolute Jacobian in $Z$. The inverse
map and the Jacobian are smooth at $h=0$, with values
$Z-X$ and one. Use cutoffs smoothly extended by zero,
inserting a larger output cutoff identically one on
the product support. Work throughout on a smaller
star-shaped chart so the inverse formula is available
at every intermediate Taylor parameter on that support.
For instance take the initial norms below $\epsilon$,
the output norm below $4\epsilon$, and the chart for
the inverse product larger than $8\epsilon$, shrinking
$\epsilon$ as necessary.

A fixed number of parameter or coordinate derivatives
of the inverse formula is bounded by a polynomial in
$|X|+|Z|$. This follows by writing the logarithm at
$h$ as the integral of its derivative along the segment
from zero and differentiating smooth functions on
the larger compact chart. The elementary product
bound $|Z|\le C(|X|+|Y|)$ holds at each parameter,
by the mean value theorem. Thus the differentiated
integrand is rapidly decreasing in $(X,Z)$ to
arbitrary order, from $\check f(X)$ and the derivatives
of $\check g(Y)$. Taylor remainder integrated in $X$
is $O(h^l)$ in every fixed Schwartz seminorm in $Z$.
At zero all nonconstant cutoff jets vanish. The
coefficients are convolutions of derivatives with
polynomial factors, by the homogeneous Taylor terms
of the inverse map. Fourier inversion gives precisely
the asserted differential expressions. The extra
chart cutoff for the resulting operators changes
only rapid tails. This proves (T5). The same proof
allows Schwartz symbols and arbitrary bounded sets
in these spaces.

We will use products with linear and polynomial
symbols too. For $X\in\mathfrak g_0$ write
$D_h(X)=(h/i)dU(X)$. Left multiplication by $D_h(X)$
has leading symbol $\xi(X)f(\xi)$, and has differential
coefficients supported on $\operatorname{supp} f$.
Indeed use a point mass at $sX$ in the first inverse
Fourier variable and apply $(1/i)\partial_s$ at zero.
All the estimates above hold after this derivative.
At order zero the inverse formula is translation by
$-sX$, giving the indicated sign. Use the same
argument on the right. Iteration gives the expansion
for every word. In particular occurrences of a polynomial
symbol may be cut off identically one near the other
compact support if the same ordering of letters is
retained. In this assertion the coefficient of every
order is cut off in the expansion. For the single
letter this agrees with multiplying by $Q_h$ of the
cutoff linear function, since (T5) has the same local
differential coefficients. The same point-mass argument
without differentiation gives leading symbol
$e^{i\xi(X)} f(\xi)$ for multiplication by $U(\exp hX)$
with $X$ in a bounded set.

## T5. Parametrices and the annihilator

If a word operator scaled by the power of $h/i$
corresponding to its degree has leading polynomial
$p$ nonvanishing on a neighbourhood of the support
of $f$, construct a right-hand test for that operator
by starting at $f/p$. Subtract its defect from $f$
one power at a time, correcting by the desired
coefficient divided by $p$. By T4 each correction
is smooth and supported in $\operatorname{supp} f$.
Through any order $l$ this gives
$$
    Q_h(f)=(h/i)^s dU(A)
           Q_h\left(\sum_{j<l} h^j b_j\right)+R_l              \tag{T6}
$$
for $A$ of filtered degree $s$, with $R_l$ as in T4.
The same induction works for multiplication on the
other side and uniformly for compact families with
a common lower bound on $|p|$ there. It also works
for a word with complex coefficients by complex
linearity and the actual homogeneous symbol.
If $A\in I$ the main term vanishes by T2. Taking
arbitrarily large $l$ gives
$$
              \Sigma\ \subset
     \mathfrak g_0^*\cap V(\operatorname{gr} I)                 \tag{T7}
$$
under complexification. Multiplying by $i$ for (A.1)
does not affect the algebraic inclusion, by homogeneity.
In particular $\Sigma$ consists of nilpotent elements.

## T6. Positivity to leading order

Here is the property replacing exact unitarity
for a given smooth action. On any frequency patch
where $L_h=O(h^{-b})$ as distributions, for $b$
of either sign and each smooth $f$ supported in
a compact subset of the patch,
$$
   \|Q_h(f)\|_{\rm HS}^2
              =L_h(|f|^2)+O(h^{1-b}).                         \tag{T8}
$$
In a unitary representation this follows from T4
by taking the trace. In the weighted norm of T2
the adjoint of $U(a)$ is the compression by $P$
of multiplication by $w(g a^{-1})/w(g)$ followed,
in operator notation, on the right by right
translation by $a^{-1}$. This follows by changing
variables in the inner product. On the small
exponential chart all derivatives in the logarithm
of $a$ of this multiplier are uniformly bounded,
independently of $g$. This follows from the
derivative bounds on $w$ and comparison under
bounded right translation.

Taylor expand this ratio for $a=\exp hX$.
Upon integration against $\overline{\check f(X)}$
we obtain
$$
 Q_h(f)^*=Q_h(\bar f)+
       \sum_{1\le|\alpha|<l} h^{|\alpha|}
           M_\alpha Q_h(c_\alpha\partial^\alpha\bar f)
                          +O_{\rm op}(h^l).
$$
Here $M_\alpha$ are fixed bounded compressed
multipliers, with $c_\alpha$ the constants from
Fourier differentiation. The remainder bound
uses the integrable $l$-th moment and only local
boundedness of translation. Multiply this equation
by $Q_h(f)$ and take traces. The remainder is
arbitrarily small in powers of $h$ by taking $l$
large, since $Q_h(f)$ has a fixed polynomial
trace norm bound. If all such Hilbert–Schmidt
squares are $O(h^{-B})$, Cauchy–Schwarz for the
two Hilbert–Schmidt factors bounds all the
nonconstant terms together by $O(h^{1-B})$.
The first term gives $L_h(|f|^2)+O(h^{1-b})$
by (T5) and the assumed local bound. Start with
the polynomial estimate of T3, independent of $f$
on the patch. The argument improves $B$ to
$\max(b,B-1)$, including on the differentiated
tests which still have the same support. A finite
iteration proves (T8), uniformly on bounded test
families.

Consequently off $\Sigma$ these operators are
rapidly small in Hilbert–Schmidt norm. Any fixed
derivatives on either side have the same property
by T4, as the remainder may be estimated in trace
norm. So does the trace norm itself, by writing
$Q_h(f)=D_K^{-j}D_K^j Q_h(f)$ and using (T1) for
the inverse power with large $j$. Also any leading
distributional limit on a patch, after multiplying
by a real power $h^b$, is nonnegative. Indeed (T8)
tests its value on $|f|^2$. For a nonnegative
smooth test $u$ use the square of
$\eta\sqrt{u+\epsilon}$ with $\eta$ a compact
cutoff equal to one near its support, then take
$\epsilon$ to zero. A positive distribution is
a measure, since on a compact set the test is
bounded in absolute value by its supremum times
a fixed nonnegative cutoff. Equivalently these
bounds extend the functional by uniform approximation
to continuous compactly supported tests.

## T7. Which wavefront directions are tested

At a nonzero $\xi$, $\Sigma$ is precisely the
wavefront set of the character at the identity,
in the real frequency convention. The ordinary
local test for absence is rapid decrease of the
Fourier transform of a cutoff character in a conic
neighbourhood of $\xi$, with cutoff one near zero
in logarithmic coordinates. Smooth nonzero density
changes do not matter. Multiplication by a smooth
cutoff convolves with a rapidly decreasing transform,
preserving rapid decrease in a slightly smaller
cone. This follows by splitting the integral where
the convolving variable is smaller or larger than
a small fixed multiple of the output norm, and using
the polynomial growth of the compact distribution's
transform. In particular if the direction is absent,
(T3) gives rapid decrease for every test in a small
ball about it. Indeed in the physical chart the
kernel is
$$
 h^{-m}(2\pi)^{-m}\chi(Y)
     \int f(\zeta)e^{-i\zeta(Y)/h}\,d\zeta .
$$
Use cutoff independence to fit the chosen chart.

Conversely take $\xi$ off $\Sigma$ and choose
$\eta$ identically one near $\xi$ with compact
support off $\Sigma$. For $\zeta$ close to $\xi$
and a smooth density $\psi(Y)\,dY$ supported near
zero consider
$$
       A_h(\zeta)=\int e^{-i\zeta(Y)/h}
                       \psi(Y)\,U(\exp Y)\,dY .
$$
We claim $Q_h(\eta)A_h=A_h+O(h^\infty)$ in the
estimates of T3. In the convolution kernel at
$Z$ substitute
$Y=\log(\exp(-hX)\exp Z)$ with the Jacobian
in $Z$. Factor out $e^{-i\zeta(Z)/h}$.
The remaining linear phase in $X$ is
$e^{i\zeta(L_Z X)}$, where $L_0=1$ and
$-L_Z X$ is the first derivative of the
substitution in $h$. Make the support and chart
so small that $L_Z^*\zeta$ stays in the region
where $\eta$ is one on the whole output support.
This is possible also for the input $Q_h$ by
cutoff independence. All orders of Taylor expansion
of the remaining amplitude give polynomials in
$X$. At zero the amplitude is $\psi(Z)$.
Every positive order term has positive $X$ degree
since at $X=0$ the substitution is exactly $Z$
at each $h$.

The Taylor remainders after any fixed number of
$Z$ derivatives are bounded by the corresponding
power of $h$ times a polynomial in $|X|$. For the
phase use the integral remainder after subtracting
the constant and linear terms and dividing by $h$.
All phases are real in the exponent multiplied by
$i$, so differentiation introduces only polynomial
bounds. Integration against $\check\eta(X)$ reads
the value and derivatives of $\eta$ at $L_Z^*\zeta$.
Only the zeroth term survives. Differentiating the
factored phase costs a fixed inverse power per
derivative, absorbed by expanding further. This
proves the claim in trace norm by (T2).

Now $A_h$ is bounded in operator norm by its fixed
compact amplitude and the local action bound.
T6 gives rapid trace norm for $Q_h(\eta)$, and
hence for $A_h$. Taking traces proves absence in
the entire smaller cone. This proves both directions.
For a unitary action the same reasoning excludes
the direction uniformly in all unit matrix coefficients.
Conversely, if the operators $A_h$ were uniformly
rapid in operator norm on a cone and all smaller
cutoffs, they would have rapidly small traces
there. Indeed $D_K^j A_h$ costs only a fixed
inverse power and has amplitudes in a bounded
finite span for each $j$, and $D_K^{-j}$ is
trace class for large $j$. A single local cutoff
suffices by the same smaller-cone convolution
argument with the operator norm. Thus the two
tests agree. We include the origin for a nonzero
representation, as in the orbit-closure convention
of Counting. For a nonzero action the support
defined by (T3) also contains zero. Otherwise the
closed cone would be empty and T6 would force
$Q_h(f)$ to tend to zero for all compact $f$,
contrary to its strong limit $f(0)\operatorname{Id}$
by dominated convergence.
