# The leading distribution on one group

[JAMS, p. 93](https://doi.org/10.1090/jams/1082) · [Conventions and estimates](trace.md) · [#286](https://github.com/jiajunma/unipotentrepn/issues/286) · [#709](https://github.com/jiajunma/unipotentrepn/issues/709)

We prove existence of the orbit expansion needed in
the induction rule. Work in the setting of T1–T7 and
with the Fourier sign of (T3). For a nonzero action
let $D$ be the largest half dimension of an orbit in
$\Sigma$. We will prove
$$
       h^D L_h\ \longrightarrow\
          \sum_{\dim S=2D,\ S\subset\Sigma} c_S\beta_S,
       \qquad c_S>0                                           \tag{L1}
$$
on Schwartz tests. On the right a full $G$-orbit is
used once, with the canonical measure on all of its
components. For the zero action the distribution and
cycle are zero.

## L1. Real nilpotent strata

Identify with $\mathfrak g_0$ by (A.1), suppressing
$i$. The real nilpotent set consists of finitely many
connected adjoint orbits. Each is open and closed
in the real part of its complex connected orbit.
Indeed the latter is smooth of real dimension the
complex dimension, by conjugation and an averaged
coordinate chart as in T1, now with a real involution.
The brackets of the real Lie algebra give its full
tangent by taking real parts. The real connected
orbits are therefore relatively open and the
complement of each is open too.

For finiteness here are details of the elementary
real algebraic fact used. A set cut out by finitely
many polynomial equalities and strict inequalities
and Boolean operations in real affine space has
finitely many connected components. One can partition
space into finitely many connected sign sets for a
given polynomial list, by induction on the number of
variables. Use the last as the polynomial variable.
Partition the base first by the degrees including
identically zero. For each such choice take the
product of the nonzero polynomials. Refine by the
branches of Euclidean division of this product by
its derivative and subsequent remainders. Each branch
involves only polynomial sign tests on the base,
by clearing the already nonzero denominators. There
are finitely many by degree decrease. Intersect
these tests with the degree tests for each possible
product, using the induction hypothesis for their
common list. On a resulting connected piece the
monic square-free part has continuous coefficients
and constant degree. Its distinct real roots are
continuous in increasing order and their number is
locally constant, by separation of the simple roots.
For each original nonzero factor membership of
each root is locally constant too. In disjoint
small disks around the distinct complex roots,
the numbers of roots of that factor counted with
multiplicities stay constant by continuity, and
no new distinct product root can enter a disk.
Use the graphs and intervening open intervals.
These pieces are connected by the product
parametrizations of the intervals, including the
two unbounded ones. All signs are fixed there.
A constant product uses just the whole vertical
line. The induction starts at a point. Apply this
to the real points of each locally closed complex
orbit in the finite list of O2. It also follows
from O1 that the boundary of each real orbit is
a union of strictly smaller dimensional orbits.

Every real nilpotent $e$ has a real triple $(e,H,F)$
with $[H,e]=2e$, $[e,F]=H$, $[H,F]=-2F$.
For $e=0$ use the zero triple. For nonzero $e$ start
with a complex triple by [O2](../joseph/orbits.md#o2-nilpotent-triples-and-finiteness).
All possible $H$ are exactly the affine space
$$
             H+(\ker\operatorname{ad}e\cap
                                  \operatorname{im}\operatorname{ad}e).
$$
The inclusion follows from the equations. The
direction consists precisely of the highest
vectors of strictly positive weights in the triple
decomposition. Conjugating by their exponentials
in increasing weight reaches every element of this
affine space. At weight $j$ the correction to $H$
is $-j$ times the vector used, and all extra
changes have larger weight. The space is stable
under real conjugation so averaging gives a real
$H$. For this $H$ the element $F$ is unique since
there is no weight $-2$ in $\ker\operatorname{ad} e$.
Thus $F$ is real. In particular positive dilations
preserve each connected nilpotent orbit.

On a real orbit set
$$
 \omega_x([A,x],[B,x])=\langle x,[A,B]\rangle,\qquad
              \beta_S=(2\pi)^{-d}|\omega^d/d!|,\quad
                     2d=\dim S.                               \tag{L2}
$$
Invariance and nondegeneracy of the given pairing
give a well-defined invariant nondegenerate form
on the tangent, with closedness by the Jacobi
identity on infinitesimal action fields. This
also proves even dimension. The absolute volume
is invariant under the whole group, including
component permutations. At a point take mass one.
Under $x\mapsto ax$, $a>0$, the form pulls back
to $a\omega$ by the displayed formula. Thus the
density pulls back to $a^d\beta_S$.

## L2. A linear contraction on a slice

At a point $e$ of the orbit $S$ write
$\mathfrak c=\ker\operatorname{ad}e$,
$Z=\ker\operatorname{ad}F$ and choose an
$H$-stable real complement $\mathfrak v$ of
$\mathfrak c$. The eigenspaces are real by the
integer weights. The map
$$
      \Psi(Y,z)=\operatorname{Ad}(\exp Y)(e+z),
                \quad Y\in\mathfrak v,\quad z\in Z              \tag{L3}
$$
is a diffeomorphism on a small box about zero.
Indeed $[\mathfrak v,e]\oplus Z=\mathfrak g_0$
by the strings of the triple. There $S$ is just
$z=0$ after shrinking, by local closedness and
the orbit chart. For the zero triple this chart
is the identity with no $Y$ variables.

Let $P_a=a\operatorname{Ad}(\exp(-(\log a)H/2))$,
$a>0$. It fixes $e$. In (L3) it acts as
$$
 (Y,z)\longmapsto (A_aY,\delta_a z),\qquad
 A_a=a^{-\operatorname{ad}H/2}|_{\mathfrak v},
 \qquad (\delta_a z)_j=a^{w_j}z_j,\quad w_j=1+l_j/2,             \tag{L4}
$$
where $z_j$ is a lowest-weight coordinate of
weight $-l_j$, $l_j\ge0$. In particular all
normal weights are at least one. The tangent determinant at $e$ is $a^d$
by (L2). The full determinant is $a^m$ by
unimodularity and $m=\dim G$, so
$\det\delta_a=a^{m-d}$.

Choose Lebesgue coordinates so that in (L3)
ambient volume is $J(Y,z)\,dY\,dz$ with
$J(0,0)=1$ and $dY$ at zero giving $\beta_S$
on the tangent there. One may first normalize
$dY$ and then $dz$. The determinant calculation
gives $J(A_aY,\delta_a z)=J(Y,z)$ on the
common chart. Moreover
$J(Y,0)\,dY=\Psi(-,0)^*\beta_S$. To verify this
last identity, take any smooth test function on
the chart. An orbit derivative has integral zero
against $J(Y,0)\,dY$ if and only if the orbit
field has zero divergence for this density.
The ambient fundamental field has zero divergence
for $J(Y,z)\,dY\,dz$. At $z=0$ its normal component
vanishes, and its normal derivative has trace
zero. For this last assertion use the normal
frame transported by $\exp Y$. Flowing for time
$t$ changes frame by an element of the stabilizer
of $e$. Its adjoint determinant has absolute
value one and so does its determinant on the
tangent by (L2), hence also on the normal quotient.
This proves the vanishing. Thus both orbit
densities are invariant under the local flows
and agree at one point, proving equality.

## L3. Reduction to transverse tests

Use test supports inside boxes in (L3), shrinking
the inner box whenever necessary. Write
$$
                 R f(z)=\int f(\Psi(Y,z))J(Y,z)\,dY.
$$
There are distributions $D_h$ on a neighbourhood
of zero in $Z$ with a fixed polynomial bound in
$h^{-1}$, such that
$$
                  L_h(f)=D_h(R f)+O(h^\infty).                  \tag{L5}
$$
Choose a nonnegative smooth bump $\rho(Y)$ of
integral one. For a test $b$ on the transverse box
put $s b(\Psi(Y,z))=\rho(Y)b(z)/J(Y,z)$ and take
$D_h(b)=L_h(s b)$. In zero tangent dimension use
mass one.

To prove (L5) it suffices to treat $R f=0$.
In chart coordinates $fJ$ is then a sum of
$Y$ derivatives of compact tests. In the first
variable subtract a fixed bump of integral one
times the integral in that variable. Integrate
the difference from the left endpoint to obtain
a compact primitive. Repeat for the second
variable on the remaining integral, multiplying
the primitive by the first bump, and continue.
The final remainder vanishes. All operations are
continuous on compact supports with room in the
box. Each coordinate field $\partial_{Y_i}$ is
a smooth linear combination of fundamental fields,
by the logarithmic derivative of $\exp Y$. Write
a derivative $\partial_{Y_i} u/J$ as the ambient
divergence of $(u/J)\partial_{Y_i}$ in volume
$J\,dY\,dz$. Since each fundamental field has
zero divergence it is now a sum of fundamental
derivatives of compact tests. Apply (T4) and its
differentiated version. This proves (L5) without
any assumption on normal derivatives of $L_h$.

For $1/2\le a\le1$ combine (L4) with (T4) to get
$$
          D_{ah}(b)=a^{-d}D_h(b\circ\delta_a)+O(h^\infty)
                                                                  \tag{L6}
$$
for tests with the indicated pullback still in
the box. Indeed $R((s b)\circ P_a)=a^{-d}b\circ\delta_a$.
Take the original supports sufficiently small to
permit both pullbacks on this compact parameter
interval. All errors above are uniform in the
finite-seminorm sense of T3. In particular this
rule can be iterated **after** multiplying the
pulled test by a smaller fixed cutoff. The part
removed in that operation will be estimated on
an annulus, separately below.

## L4. All orders near an isolated stratum

Suppose $\Sigma$ in this chart is contained in
$z=0$. We allow also the empty intersection.
Let $E_h=h^d D_h$. There are constants $c_\alpha$
giving the expansion
$$
 E_h(b)\sim\sum_\alpha h^{w\cdot\alpha}\,
                       c_\alpha\,\partial^\alpha b(0).
                                                                  \tag{L7}
$$
Use a cutoff equal to one near zero for each
test monomial $z^\alpha/\alpha!$. Apply (L6).
Changing the cutoff on the pullback is a rapid
error by T3 since its support is off $z=0$.
After dividing by $h^{w\cdot\alpha}$, the change
of the rescaled value from $h$ to $a h$ is
$O(h^N)$ for every $N$, uniformly for
$1/2\le a\le1$. Sum this estimate on successive
halvings, with a last partial step. The values
converge to a constant $c_\alpha$ with error
$O(h^\infty)$. Uniformity in the last step
gives just one constant independent of the
initial scale.

For a remainder vanishing through degree $r-1$
use $T b=\eta\,(b\circ\delta_{1/2})$ with
$\eta$ a smaller smooth cutoff, equal to one
on half its support box, taking values in $[0,1]$.
On functions supported in this box,
$T^j b=\eta\,(b\circ\delta_{2^{-j}})$ for
$j\ge1$. Each fixed smooth seminorm of $T^j b$
is $O(2^{-jr})$. For derivatives of order
less than $r$ use Taylor's theorem at zero on
the differentiated function and use the chain
factors. For higher derivatives the chain factors
already suffice, since $w_i\ge1$. Derivatives of
the exterior cutoff are bounded. Now
$$
                E_{h/2}(b)=E_h(T b)+O(h^N)
$$
for every $N$, with error controlled by a fixed
seminorm for each $N$. Iterate toward a scale in
a fixed interval $[h_0/2,h_0]$ by doubling the
argument $h$ on the right. The evaluations there
are bounded by T3. At the $j$-th step the error
is at most $C_N(2^{j+1}h)^N 2^{-jr}$ in terms
of the original small scale $h$. Taking $N>r$
and summing gives $O(h^r)$, as does the evaluation
at the final scale. A preliminary fixed cutoff
changes the result only by rapid errors. Subtract
the Taylor monomials through degree $r-1$ to
obtain (L7) to every order, uniformly on bounded
families.

If all coefficients vanish, (L5) gives rapid
decrease on a neighbourhood. Otherwise use the
least nonzero weight in (L7). The corresponding
limit in (L5), with the power of $h$ adjusted
accordingly, is a nonzero positive measure by T6.
It is supported on $z=0$. Testing on $s b$ with
$b(0)=0$ must therefore give zero. The monomial
tests force that weight to be zero and $c_0>0$.
By L2 and L3 this proves
$$
          h^d L_h(f)\ \longrightarrow\
                          c_0\int_S f\,d\beta_S                 \tag{L8}
$$
on the chart. The constant is unchanged by the
group action by (T4). In particular an orbit open
in $\Sigma$ contributes its own full dimension to
the asymptotics there.

## L5. Extension across lower-dimensional strata

We first verify local finiteness in the **ambient**
space for (L2) on any nilpotent orbit $S'$ of
dimension $2D'$. It suffices to proceed by decreasing
dimension through its boundary, with the result
known on the orbit itself and away from its closure.
Use L2 and L3 at a stratum $S$ of dimension $2d$
in this boundary. Shrink so that every nilpotent
point off $z=0$ here has dimension strictly larger
than $2d$. This is possible by finiteness and the
frontier property of L1. On the punctured chart
the distribution given by integration on $S'$
satisfies (L5) without errors by the divergence
argument. Write $E$ for its transverse measure.
It is positive by the choice of $s$. For tests
away from zero it satisfies exactly
$$
 E(b)=r E(Tb)+r E(A b),\qquad
 r=2^{d-D'}<1,\qquad A b=(1-\eta)(b\circ\delta_{1/2}).           \tag{L9}
$$
In fact pulling the ambient test back by $P_{1/2}$
multiplies its integral by $2^{D'}$ and (L5)
contributes $2^d$. The box and $\eta$ are as in
L4, small enough that the uncut pullbacks fit
inside a larger chart.

For $b$ supported off zero the term $T^j b$
is zero for all large $j$, because $\delta_{2^{-j}}$
contracts the fixed box. All $A T^j b$ are supported
in one compact annulus and have supremum at most
$\|b\|_\infty$. The geometric sum in (L9) gives
a uniform mass bound for tests in the punctured
inner box. Pulling back by (L5) and exhausting
the complement of $z=0$ there proves local finiteness
since $S'$ itself misses $z=0$. This proves the
assertion by induction. The measure on $S'$ is
tempered. Its mass on a ball of radius $R>0$ is
$R^{D'}$ times that on the unit ball, by (L2).

Now let $\mu$ be the right side of (L1) with
coefficients supplied by L4. The formula is
already proved locally on the open complement of
the lower dimensional orbits in $\Sigma$. Take
such a lower orbit $S$ of dimension $2d$ in
decreasing order. Off $z=0$ the assertion holds
in our chart by induction. The transverse measure
$E(b)=\mu(s b)$ is finite on compact sets by
the preceding argument. Equations (L5) and (L9)
hold for it on the full inner chart with $D'=D$,
by invariance and homogeneity. For $E_h=h^D D_h$
subtract (L9) from (L6) to obtain with $F_h=E_h-E$
$$
 F_{h/2}(b)=r F_h(T b)+r F_h(A b)+O(h^\infty).
$$
The second term tends to zero, uniformly for the
tests $T^j b$ in place of $b$. Indeed $A T^j b$
are bounded in all derivatives on one compact
annulus. Convergence of distributions is uniform
on such a family, by equicontinuity as in T3 and
precompactness in the smooth topology from successive
uniform derivative bounds on a compact set. One
can obtain the latter by diagonal extraction on
a countable dense set for all derivatives and the
mean value theorem. The last error is uniform too.

Iterate to a fixed interval of larger scales as
in L4. All the error terms and annulus terms are
bounded by a constant times the corresponding
geometric factor $r^j$. Each of the first finitely
many tends to zero, and the remaining sum can
be made uniformly small. The last evaluation
on that fixed interval is bounded times $r^j$
with $j\to\infty$. This proves $F_h(b)\to0$.
Substitution in (L5) gives (L1) locally also
on this stratum. Thus the limit on compact
tests includes no extra boundary mass.

## L6. Schwartz tests and normalizations

We record why the local limits give (L1) on
Schwartz tests. For $R\ge1$ and $u$ supported
in a fixed compact annulus,
$$
                  L_h(u(\,\cdot\,/R))=L_{h/R}(u)
$$
exactly by (T3). The distributions $s^D L_s$
for $0<s\le1$ are bounded by a fixed finite
derivative seminorm on this annulus by T3 and
L5. Indeed apply the Baire argument of T3 to
the pointwise bounded family. Choose a smooth
unit ball cutoff, write one as this cutoff plus
the telescoping differences of its successive
dyadic enlargements, and apply to $f$. On the
annulus with $R=2^j$ the bound for $h^D L_h$
is $R^D$ times this seminorm on $u$, a fixed
annular cutoff times $f(R\,\cdot)$. Thus any
inverse power of $R$ is available by taking
sufficiently many Schwartz weights. The sum
converges uniformly in $h$, giving (L1) on all
Schwartz functions, with equicontinuity. The
convergence is uniform for bounded Schwartz
families by the same truncation and precompactness.
It also applies to tests converging in Schwartz
topology.

In ordinary exponential coordinates with a
test density $\chi(Y)\phi(Y/h)b(Y)\,dY$, divide
the trace by $h^{m-D}$. Apply (L1) to the Fourier
transform with exponential $e^{i\xi(X)}$ of
$\phi(X)b(hX)$. Extend $b$ smoothly with bounded
derivatives off the cutoff support. These functions
converge in Schwartz topology to $b(0)\phi(X)$
by the product rule and rapid tails. We obtain
$$
         b(0)\sum_S c_S
          \int_S\!\int e^{i\xi(X)}\phi(X)\,dX\,d\beta_S(\xi).
                                                               \tag{L10}
$$
The inner transform is taken first. In particular
for a Haar density in exponential coordinates
$b(0)\,dX$ is its tangent measure. Multiplying
by the square root of the exponential Jacobian
or by a smooth weight with value one at zero
leaves the formula unchanged.

For another smooth chart tangent to the identity,
substitute in the density before transforming.
On a sufficiently small support both coordinate
norms are comparable and all fixed derivatives
are bounded. The rescaled change has first
derivatives uniformly bounded and derivatives
of order $j\ge2$ bounded by $C_j h^{j-1}$.
The rescaled composition thus converges in
Schwartz seminorms by convergence on bounded
sets and the same rapid tails. The Jacobian
tends to one. A different linear differential
just transports the tangent density and the
dual coordinates. This proves the formula
also for the Cayley coordinates used below.

The leading character cycle is the sum of the
orbits in (L1) with these coefficients, using
(A.1) and (L2). Indeed (L10) is the leading
homogeneous character expansion, and it is nonzero
since a nonzero action has a nonempty support
and positive constants by T7 and L4. Its degree
and coefficients are unique. Fourier inversion
recovers the right side of (L1) and the orbits
are disjoint with positive measures. A second
nonzero leading limit at a different degree
is impossible on a test with nonzero coefficient.
No bound on the dimension of an induced
representation has entered the argument.
