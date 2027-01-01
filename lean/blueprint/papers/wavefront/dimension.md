# Excluding extra wavefront components of smaller dimension

[Counting v4, Theorem 7.5](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=51) · [JAMS, §§9 and 12](https://doi.org/10.1090/jams/1082) · [#765](https://github.com/jiajunma/unipotentrepn/issues/765) · [#285](https://github.com/jiajunma/unipotentrepn/issues/285) · [Local products](trace.md) · [Transverse expansion](limit.md)

Knowing just the largest homogeneous term of the character
leaves a question about the support of the wavefront **set**.
An orbit of smaller dimension could be maximal for inclusion
of closures without contributing to that homogeneous term.
We give a dimension argument to rule this out for the
representations used here. It uses no comparison between
the real and compact-complex nilpotent cones.

Let $U$ be a nonzero **unitary** action as in T1,
$I$ its pair annihilator in $\mathcal U=U(\mathfrak g)$.
Let $S$ be a connected orbit relatively open in $\Sigma$,
of dimension $2d$. Thus near each of its points only $S$
is seen in $\Sigma$. We prove
$$
  \text{there is a proper two-sided ideal } J\supseteq I
          \text{ with }\dim V(\operatorname{gr}J)\le 2d.        \tag{P1}
$$
A connected orbit is used throughout the local argument.
Finite component actions can be restored by taking all
translates. At a maximal ideal, or when all proper ideals
over the prescribed central data have the same sharp
lower dimension bound, this gives the required exclusion.

## P1. Orders on a finite set of words

Use $F=\mathbf C((h))$, $R=\mathbf C[[h]]$,
and the word filtration $\mathcal U_n$. Consider
$A\in F\otimes\mathcal U_n$. It acts on a local test
$Q_h(f)$ by a finite sum of words in $dU$ with Laurent
coefficients. We use the notation $A Q_h(f)$ for
this product, interpreting estimates to any finite order
by truncation. In detail, choose a fixed basis of the
word space. T2–T4 bound each basis operator on the
test in trace norm by a fixed inverse power of $h$.
Thus truncating the coefficients above any sufficiently
large index leaves every coefficient under discussion
unchanged to the required order. Only in calculations
with a fixed order do we evaluate the truncations as
actual operators. No convergence of a formal series at
positive $h$ is needed.

Put
$$
      N_h(A,f)=h^d\|A Q_h(f)\|_{\rm HS}^2 .
$$
By T4 and L4 this expression has a Laurent asymptotic
expansion in powers of $h^{1/2}$ for $f$ supported
in each isolated chart at $S$. Indeed the adjoint of a
real Lie letter is its negative on smooth vectors and
the smoothing products have the trace calculus of T2.
The trace of the product with its adjoint therefore
reduces to the symbol expansions, with disjoint
supports giving rapid errors. The lower order bound
is uniform on the chart for a fixed lower valuation
of the coefficients. The expansion also applies to
the polarized expression
$h^d\operatorname{tr}((A Q_h(f))^* B Q_h(g))$.

For any integer $j$ let $\mathcal F_n^j$ consist of
the $A$ with $N_h(A,f)=O(h^{j/2})$ on all such tests
along $S$. This is an $R$-module, with
$$
        h\mathcal F_n^j=\mathcal F_n^{j+4}.
                                                               \tag{P2}
$$
For this equality it is important that $N_h$ uses
the squared norm. Membership is uniform on bounded
families of tests on a fixed chart by the expansion
and vanishing of earlier coefficients. The spaces
are invariant under the connected adjoint group
by (T4) and unitarity. They are also invariant under
each infinitesimal adjoint letter. To see this even
on formal words, the derivatives of the finitely many
adjoint matrices on $\mathcal U_n$ lie in their
complex linear span as group elements vary, by
finite dimensionality. Use the very same constant
linear combinations on the Laurent coefficients.

Let $\mathcal J$ consist of words of every finite
degree of order $O(h^\infty)$ in this sense.
This is a proper two-sided ideal of $F\otimes\mathcal U$
containing $F\otimes I$. First, multiplication by
a Laurent scalar preserves it and the inclusion
of $I$ follows from T2. The unit is excluded by
(L8) and (T8) on a nonzero test on the orbit.
To multiply on the right by one Lie letter expand
that letter on $Q_h(f)$ by T4. After multiplication
on the left by the fixed word with Laurent
coefficients the remainder may be made arbitrarily
small in Hilbert–Schmidt norm, since differentiated
remainders have the same property with only a
fixed power loss. Each retained term is rapidly
small by definition. Left multiplication now
follows by commuting the letter to the right and
using the infinitesimal invariance just proved.
This establishes the ideal assertion.

## P2. The form on a single orbit

Fix $j,n$ and $A,B\in\mathcal F_n^j$. Let
$$
 (A,f\,;\,B,g)_j
   =\lim_{h\downarrow0} h^{d-j/2}
       \operatorname{tr}((A Q_h(f))^* B Q_h(g)).
$$
The limit exists by the expansion and Cauchy–Schwarz,
and is conjugate linear in the first entry.
It is balanced over ordinary smooth functions in
the following sense,
$$
          (A,f u\,;\,B,g)_j=(A,f\,;\,B,g\bar u)_j .            \tag{P3}
$$
It suffices to cut $u$ off about both supports.
In the first product replace $Q_h(fu)$ by
$Q_h(f)Q_h(u)$. Every error term after left
multiplication by $A$ tends to zero in the rescaled
Hilbert–Schmidt norm. In fact each term through
arbitrarily high order has a positive extra power
of $h$ on another test in the same patch. The
remaining tail is small by the fixed order bound.
Move the right multiplication around the trace,
use the exact adjoint of T3, then reverse the
replacement on the other side. This proves (P3).

It follows that there is a positive semidefinite
Hermitian form $B_x^j$ on the word space
$\mathcal F_n^j$ at each point of $S$, smooth
along $S$ on each pair of arguments, with
$$
         (A,f\,;\,B,g)_j=
               \int_S \bar f(x)g(x) B_x^j(A,B)\,d\beta_S(x).
                                                               \tag{P4}
$$
Indeed insert a cutoff equal to one around the
supports in the first position and put $\bar f g$
in the second. Disjoint supports do not contribute,
so the resulting functional on $\bar f g$ is
independent of the cutoff. On the diagonal it is
positive by testing squares and taking positive
approximations as in T6. It is a measure supported
on $S$, since outside $S$ the test is rapidly small.
Polarize to cover both arguments. The coefficient
is a finite sum of normal and tangential derivatives
of tests integrated on $S$ against smooth densities,
by (L5), (L7) and T4. Integrate tangential derivatives
by parts. Since the result is a measure, terms on
positive normal jets vanish, as can also be checked
by prescribing those jets with test value zero.
Thus its density is smooth. Positivity holds
pointwise by continuity.

The forms kill $\mathcal F_n^{j+1}$ and their
common kernel in $\mathcal F_n^j$ is exactly this
subspace by the half-integral expansion. Their
covariance reads
$$
     B_{\operatorname{Ad}^*(a)x}^j
       (\operatorname{Ad}(a)A,\operatorname{Ad}(a)B)
                  =B_x^j(A,B)                                 \tag{P5}
$$
for the connected group, by (T4) and (L2).
The main point is to bound the rank at a single
point by a constant independent of $n$.

## P3. Making a fixed test for the pointwise rank

Fix $x_0=e\in S$. Choose an isolated chart and
a smooth compactly supported $\chi$ on the dual
inside it, normalized by
$\int_S|\chi|^2\,d\beta_S=1$. Shrink its support
once as specified below, independently of all words
and of $n$. Suppose there are $M$ vectors $A_i$
orthonormal for $B_e^j$. We will bound $M$ even
if the word spaces are not known in advance to
have finite-dimensional quotients over $\mathbf C$.

Choose smoothly $k(x)$ carrying $e$ to $x$ on
the orbit chart, extended smoothly off it by
(L3). Express $\operatorname{Ad}(k(x))A_i$
as $\sum_p c_{ip}(x)A_{ip}$ with fixed
$A_{ip}\in\mathcal F_n^j$ using a basis of the
linear span of group matrices on $\mathcal U_n$
as in P1. Define
$$
      V_i=h^{d/2-j/4}\sum_p A_{ip}Q_h(\chi c_{ip}).              \tag{P6}
$$
Here and below choose finite Laurent truncations
deep enough that the discarded terms make $o(1)$
contributions to the rescaled Hilbert–Schmidt norms.
For a fixed finite list this choice can be made once
for all commutators used below. In fact infinitesimal
conjugation keeps the word degree and the compact
estimates for the test use the same power of $h$
when one replaces its symbol by fixed derivatives.
All products in (P6) then have finite polynomial
loss before localization, including the finite
powers from the prefactor.

These operators are bounded in Hilbert–Schmidt
norm as $h\to0$. So are all iterated commutators
with $dU(X)$ for $X$ in bounded subsets. Indeed
a commutator acts on the word by the infinitesimal
adjoint action and on the test by a fundamental
derivative up to rapid errors. Both operations
preserve the order estimate of P1. This argument
can be repeated with any fixed number of letters.
When $\eta$ is identically one near the support,
multiplication of $V_i$ by $Q_h(\eta)$ on either
side changes it by a rapid error, also after any
fixed derivatives. To see this, expand the words
on their tests first by T4. Multiplication by a
symbol constantly one near the resulting supports
is formally the identity. The corresponding
point mass at zero in the product proof has exactly
that action. The support statement and arbitrarily
high remainders prove the assertion.

For a smooth compact symbol $b$, (P4)–(P6) give
$$
 \lim_{h\downarrow0}
        \operatorname{tr}(V_i^* V_l Q_h(b))=
                   \delta_{il}\int_S b|\chi|^2\,d\beta_S.       \tag{P7}
$$
Use (P3) to put the multiplier on the right.
In particular the squared norms tend to one.
The rightmost operator in (P7) may be replaced
by $U(\exp hX)$ with $b=e^{i\xi(X)}$ on the patch,
uniformly for $X$ bounded. This is the point-mass
calculation of T4 on the right, with higher terms
tending to zero by the same estimates as in (P3).
That translation can also be moved past $V_l$ at
cost $O(h)$, by integrating its bounded commutator.
These arguments apply to actual smoothing operators
by differentiating their translated kernels in T2.

## P4. Translates and their off-diagonal estimates

Choose a real linear complement $\mathfrak v$ to
the infinitesimal stabilizer at $e$ as in L2.
In fixed linear coordinates take a small closed
box $B\subset\mathfrak v$ about zero. For $h>0$
use the grid
$$
        \mathcal D_h=B\cap h\mathbf Z^{2d},\qquad
        g_y=\exp y,\qquad V_{yi}=U(g_y)V_i.
$$
The number $N_h$ of grid points satisfies
$h^{2d} N_h\to \operatorname{vol}B>0$. At $d=0$
use a single point, with volume one. We have
$$
  |\operatorname{tr}(V_{yi}^*V_{zl})|
       \le C_r(1+|y-z|/h)^{-r}                                 \tag{P8}
$$
for every fixed integer $r$. The constants may
depend on the list. Here is a direct proof.

Take $w=g_y^{-1}g_z$ and $b=|y-z|>0$. The normalized
difference $\log w/b$ is uniformly close to the
unit direction $(z-y)/b$ when $B$ is small. This
follows by differentiating in $z$ at $z=y$ and
using the integral derivative along the segment.
The map $Y\mapsto\operatorname{ad}^*(Y)e$ is
injective on $\mathfrak v$. Hence for some real
unit $X$, the letter
$$
             Z=(\operatorname{Ad}(w^{-1})X-X)/b
$$
is uniformly bounded and $|e(Z)|$ is bounded below
by a fixed positive number. Indeed the derivative
in the unit direction has this lower norm by
compactness and the sign does not affect its norm.
Thus $|\xi(Z)|$ is bounded below on a common
small support neighbourhood of $\chi$, chosen
at the start. No word data enter this choice.

For any two of the localized operators $V,W$
in the estimate, let $W'=Q_h(p)W$, with $p$
a smooth cutoff divided by $\xi(Z)$, using a cutoff
one near their support inside the stated neighbourhood.
Then $D_h(Z)W'=W+O(h)$ in Hilbert–Schmidt norm.
In fact the error after subtraction is $h$ times
a localized family with bounded iterated commutators
of every fixed order. This follows from the
single-letter expansion in T4 on $p$ and the
negligible error of inserting a cutoff in P3.
For the commutator estimates differentiate the
conjugated expansion, including the linear letter
and the cutoff, as in (T4). All derivatives of
the principal product $\xi(Z)p$ under simultaneous
translation vanish on the smaller support. One can
also keep only a fixed finite expansion, using the
bounds after any prescribed number of derivatives
on its last error. The same properties hold for
$W'$, for commutators of $V,W'$ and for localization
to a slightly larger neighbourhood. For a prescribed
finite iteration take nested cutoffs in the common
neighbourhood.

Take the trace of the commutator of $dU(X)$ with
$V^*U(w)W'$. This trace is zero by T2. The middle
term of its product rule is
$$
      (ib/h)\operatorname{tr}(V^*U(w)D_h(Z)W').
$$
Thus $\operatorname{tr}(V^*U(w)W)$ is a sum
of such pairings with bounded localized families
and factors $h/b$ from the outside commutators or
$h$ from the error just described. Repeat $r$
times, with the same $w$ and $Z$, and use
Cauchy–Schwarz at the last step. Since $b$ is
bounded this gives $C_r(h/b)^r$. Use the original
norm bounds for $b\le h$. This proves (P8).
In particular there is no estimate of a trace
of a single group element in this calculation.

## P5. A bound independent of the word space

Form the Gram matrix $G_h$ of all $M N_h$ operators
in Hilbert–Schmidt norm. We claim
$$
      \limsup_{h\downarrow0}\frac{\operatorname{tr}G_h^2}{N_h}
                                                   \le C M       \tag{P9}
$$
with $C$ independent of $n,j,M$ and the orthonormal
list. For a fixed lattice difference $l=(z-y)/h$
write $g_y^{-1}g_z=\exp(hX_h)$. Then
$X_h=L_y l+o(1)$ uniformly, with $L_y$ linear
and close to the inclusion of $\mathfrak v$.
By (P7) the corresponding Gram entries converge
uniformly to the values at $y$ of
$$
             \delta_{ii'}\int_S
                    e^{i\xi(L_y l)}|\chi(\xi)|^2\,d\beta_S(\xi).
$$
These integrals decrease rapidly in $|l|$, uniformly
in $y$, with constants independent of the word list.
Indeed the derivative along the orbit of the linear
function $\xi\mapsto\xi(L_y l)$ has norm at least
$c|l|$ on this support by the same injective tangent
test as in P4. In chart coordinates integrate by
parts along its gradient divided by squared gradient
length, with each derivative of this vector field
bounded by a constant times $|l|^{-1}$ for $l\ne0$.

For each $l$ there are at most $N_h$ starting
points and just $M$ diagonal choices of the two
word labels. The other choices have zero limit.
Apply this bound first on any finite set of
differences. For the fixed list, (P8) bounds the
tail of the normalized sum of squares by a summable
lattice tail, taking $r>d$. Thus the limit superior
on all differences is bounded by the sum of the
squared uniform bounds on the limiting integrals,
times $M$. This proves (P9). In particular the
constants in (P8) need not be bounded as the word
degree varies.

Take a single real cutoff $\eta$ one near the support
of $\chi$ and all its translates by the small $g_y$,
still supported on the isolated chart. By (L8) and
(T8), $\|Q_h(\eta)\|_{\rm HS}^2=O(h^{-d})$. Let $P_h$
be the spectral projection of this self-adjoint
compact operator for eigenvalues of absolute value
at least $1/2$. It has rank at most $C_0 h^{-d}$.
Every $V_{yi}$ differs from $P_h V_{yi}P_h$ by a
rapidly small Hilbert–Schmidt operator uniformly
on the grid. Indeed multiplication by $Q_h(\eta)$
on both sides separately preserves it to that
order by P3 and covariance. Off $P_h$ the inverse
of $1-Q_h(\eta)$ has norm at most two.

After this replacement the Gram matrix has rank
at most $C_0^2 h^{-2d}$ since the operators now
belong to the endomorphisms of that finite space.
For fixed $M$ all normalized trace limits above
are unchanged since the grid grows only polynomially.
Also $\operatorname{tr}G_h/N_h\to M$ by (P7).
For the new matrix use
$(\operatorname{tr} G_h)^2\le
  \operatorname{rank} G_h\operatorname{tr}(G_h^2)$,
by Cauchy–Schwarz on its eigenvalues. Divide by
$N_h^2$ and take limits. The result is
$$
                     M^2\le C_0^2 C M/\operatorname{vol} B .
$$
This proves the uniform rank bound at $e$.

## P6. Counting tangent coordinates

The quotient $\mathcal F_n^j/\mathcal F_n^{j+1}$
has complex dimension at most $C_1(1+n)^{2d}$.
Here we use (P5) along the orbit with the finite
rank at one point. Choose $2d$ real ad-nilpotent
letters $X_l$ whose tangent images at $e$ form a
basis. Indeed the real span of conjugates of $e$
under the connected group is an ideal containing
$e$, generated as a vector space by nilpotents.
On the semisimple part its Killing orthogonal
complement commutes with that ideal. Equivalently
the ideal is the sum of the simple factors having
a nonzero component of $e$. It therefore supplies
the full tangent by brackets. For a point orbit
the list is empty.

Put $g(t)=\prod_l\exp(t_l X_l)$, and let $p_e$
be the quotient by the kernel of the form $B_e^j$.
The map
$$
             A\longmapsto
           \big(t\longmapsto p_e(\operatorname{Ad}(g(t)^{-1})A)\big)
                                                                  \tag{P10}
$$
takes values in vector polynomials of degree at most
$C_2 n$ in $2d$ real variables. Each letter undergoes
a fixed product of polynomial exponentials in the
adjoint representation. Multiplication of at most
$n$ such images gives the bound, unchanged after
reordering the words. Coefficients still belong to
$\mathcal F_n^j$ by interpolation at finitely many
$t$ and invariance. The value space has complex
dimension bounded by P5.

The kernel in (P10) is precisely the next level.
Vanishing gives vanishing of the pointwise norm
on a neighbourhood in $S$, since $g(t)e$ in
adjoint notation is a chart. Hence
$p_e(\operatorname{Ad}(g^{-1})A)$ vanishes for
all $g$ taking $e$ to this neighbourhood by (P5).
This is an analytic function on the connected
group, being a finite linear combination of matrix
entries on $\mathcal U_n$ with fixed coefficients,
as in P3. It vanishes everywhere by continuation
along overlapping exponential neighbourhoods.
The common kernel assertion of P2 proves the claim.
The dimension bound follows by counting monomials,
including degree zero.

## P7. From the orders to a complex ideal

Put
$$
 W_n=(F\otimes\mathcal U_n)/
          (\mathcal J\cap(F\otimes\mathcal U_n)).
$$
Use the images $F_n^j$ of $\mathcal F_n^j$ there.
Their intersection over increasing $j$ is zero
by definition, since all preimages differ by an
element in every level. Their union is $W_n$ by
the polynomial estimates of T3–T4 and (L7).
For the latter assertion there is a common lower
bound on the possible order determined by the
finite word degree, the lowest Laurent exponent
and $d$, independent of the chart. By (P2) and
P6 the quotient $F_n^0/hF_n^0$ has dimension at
most $4 C_1(1+n)^{2d}$.

Here it is necessary to count independent words
over $F$, even if cancellations raise their order.
Take representatives $v_1,\ldots,v_a$ of a basis
of this last complex quotient. Successively reduce
any $v\in F_n^0$ modulo $hF_n^0$, subtract and
divide by $h$. The resulting series give coefficients
$r_i\in R$. The difference $v-\sum_i r_i v_i$
belongs to every $h^j F_n^0$ by the finite
truncations, hence is zero. In particular
$\dim_F W_n\le a$ since every element can be
multiplied into this submodule by a power of $h$.

Finally transfer the proper ideal to the original
coefficient field. By PBW and the polynomial basis
theorem, enveloping algebras here are Noetherian.
Indeed generators of a graded ideal lift to
generators by descent on the filtration. Choose
finite generating lists of $\mathcal J$ and $I$,
including the latter list also among the former
generators. Use a finitely generated subfield
$k_0$ of $\mathbf C$ containing the structure
constants in a fixed Lie basis and the coefficients
of the latter list. Over $k_0$ adjoin the finitely
many Laurent series entries in the former list
as **field elements** to get $k\subset F$. The
ideal generated over $k$ extends to $\mathcal J$
over $F$. It is proper and its filtered quotient
dimensions are exactly $\dim_F W_n$, since a
field extension preserves the image and kernel
of the map of the word space to the quotient.

There is an embedding $k\hookrightarrow\mathbf C$
fixing $k_0$. Send a finite transcendence basis
to algebraically independent complex numbers over
the countable field $k_0$, then extend through the
finite algebraic extension by algebraic closedness.
Extend scalars along this embedding. This gives
a proper ideal $J$ containing the original $I$,
with the same polynomial growth bound in every
degree. For the filtered quotient the growth
exponent equals the dimension of the support of
its graded module by [O7](../joseph/orbits.md#o7-dimension-of-a-good-symbol-and-growth).
This proves (P1).

## P8. The half-neutral application

Suppose a given nonzero unitary action has the
invariant central character of a classical
half-neutral list and its annihilator variety
is contained in the specified complex orbit
closure of dimension $2D$, allowing a union
of the two special components of that dimension
for a full even orthogonal action. Every proper
ideal containing the annihilator has variety of
dimension at least $2D$ by
[the half-neutral dimension bound](../parabolic/trace.md).
For an orbit open in $\Sigma$, (P1) gives $d\ge D$.
By (T7) and L1 also $d\le D$, with equality
possible only on the indicated shape and in an
allowed component. Thus
$$
       \Sigma=\bigcup_{S\subset\Sigma,\ \dim S=2D}\overline S .
                                                                  \tag{P11}
$$
Indeed a finite set of locally closed orbits with
strict dimension drop at boundaries is covered by
the closures of its maximal members. Those members
are open in the set since the other closures miss
them. This includes zero dimension. In particular
for the unitary groups in C-7.5 and the actual
positive pairs with the stated ideal bound it
suffices to calculate the leading character
distribution on the real orbits of the prescribed
complex shape. No lower-dimensional wavefront
component can be missed by this calculation.
