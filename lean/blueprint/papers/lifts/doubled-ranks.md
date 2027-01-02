# The coefficient of a single doubled induction

[JAMS Theorem 2.1](../THEOREM21.md) · [Chapter 32](../../src/chapters/written_paintedcycle.tex) · [#689](https://github.com/jiajunma/unipotentrepn/issues/689) · [#793](https://github.com/jiajunma/unipotentrepn/issues/793) · [#707](https://github.com/jiajunma/unipotentrepn/issues/707)

Use (DC3a)–(DC3j) for one of the specified $Y_j$.
The source of (DC3b) already includes its common twist.
We need the coefficient on the **whole** module at the specified
parameter, including at reducibility. The argument below starts
with (RB11) and ends at the right side of (DC3). It uses the
insertion convention of [A06](../../../../papers/BMSZ_JAMS_correction.tex).
The identity with the result of the two lifts is a later comparison.

## I160. Which sections receive the integral

Take the full compact $K_0$, the compact Levi $H_0$, their
complexifications $K,H$ and the splitting of [N1](../parabolic/sections.md).
Use the given admissible Levi pair $X$ including its character.
Write $D_P$ for the positive square root of the real determinant
in absolute value on the radical. On a product cover require the
two actions to agree on the common deck element, so their product
is one on the diagonal kernel. Then the normalized compact sections
of the pair are
$$
  \mathcal I(X)=(\mathbf C[K]\otimes X)^H,\qquad
  F(kh)=h^{-1}F(k).
$$
Indeed evaluation at one on each finite compact type $V$ has
inverse $a\mapsto(v\mapsto(k\mapsto a(k^{-1}v)))$ for
$a\in\operatorname{Hom}_H(V,X)$. The right side has finite
dimension by restriction to the finitely many types of $V|_H$.
This works for every component and the specified kernel action.
One can impose the central sector before the evaluation.

For any smooth action already given on the inducing space with
this compact-finite pair, use $F(gp)=D_P(p)^{-1}\sigma(p)^{-1}F(g)$.
A compact-finite section restricts to the indicated matrix
coefficients by the evaluation formula. Its values at one on a
compact span are $H_0$-finite by covariance. They are vectors of
the given $X$. Conversely extend the finite sum by this rule.
The ambiguity in $k p$ lies in $H_0$, where $D_P=1$.
Local product charts prove smoothness because the finitely many
coefficient vectors have smooth orbits. This uses no construction
of a smooth representation of an abstract pair.

Write $\operatorname{Ad}(k^{-1})Y=Z+U$ in the compact and
parabolic algebras. Differentiating at zero the factorization
of $\exp(-uY)k$ gives
$$
      -dF_k(kZ)+(d\sigma(U)+d\log D_P(U))F(k).
$$
Only this formula and compact covariance are required to land in
the pair. In particular a weak integral with the finite type bound
of (RB8), taking values after truncation and passage to the limit
in a fixed finite sum of types, is tested by its scalar pairings
there. When the changed integrals differentiate against the transported
dual vector, the derivative of $\sigma^\vee(\exp(-uU))\ell$
is $-d\sigma^\vee(U)\ell=\ell\circ d\sigma(U)$. This is exactly
the $d\sigma(U)$ term above.
The normalized character must be differentiated too. The compact
pairing with the reciprocal sections is the integral of the fibre
pairing. It is nondegenerate on dual types when the fibre is paired
with its conjugate by a positive form and the scalar on $H_0$ has
modulus one. For a nonzero compact section its conjugate gives
positive squared norm on an open set. This proves the required
test also for a nonunitary twist trivial in absolute value on
$H_0$. In the affine family the extra logarithmic derivative is
$z\operatorname{tr}(AU)$ as in (DC3d). The section space stays fixed.

## I161. An additive integer on the containing shape

Let $B$ be the coordinate ring of the target slice, $Z$ the
power-rank bound for $x''$ and $J$ its reduced ideal. Take a
signed representative $T$ of exact shape $x''$. At each power
through the nilpotence index choose on each grading summand
a minor of its rank at $T$ nonzero there. Use $1$ for rank zero
and multiply these minors to get $b_T$. At a point of $Z$ where
$b_T$ is nonzero, the two lower bounds for each power add to the
upper bound. The images of the two grading summands belong to
different summands, so both ranks are exact. The signed kernel
array of [D1](../ac/signed.md) therefore gives the orbit of $T$.
This is the polynomial open test even for a disconnected orbit.

For a finite equivariant $B$-module $F$ supported in $Z$ choose a
minimal prime $\mathfrak p$ of $J$ under the point of $T$. For
any $a$ with $J^a F=0$ one has
$$
 \ell_{B_{\mathfrak p}} F_{\mathfrak p}
   =\sum_{i<a}\dim_{\mathbf C}
       \big((J^iF/J^{i+1}F)\otimes_B\mathbf C_T\big).          \tag{I161}
$$
Such an $a$ exists by finite generation and the radical test.
Each layer is a finite module over the reduced bound. On the open
orbit it is locally free by the constant-fibre proof of
[B4](../ac/cycles.md). A trivialization at $T$ contains the generic
point in question, where $(B/J)_{\mathfrak p}$ is a field.
This proves the formula by adding lengths. In particular use
one prime, with no factor for the number of components. If the
orbit misses the support both sides vanish.

Restriction of scalars from the joint operator algebra along the
actual coordinate map, followed by localization, is exact.
Length is additive here since the modules localized at this prime
have finite length. Thus (I161) depends only on the class in
the category supported on $Z$. It is independent of the killing
exponent, of extending the coordinates to all matrix entries
(the additional linear relations act by zero), and of the choice
of either cover action on the same coordinate module. Passing to
fibres on the original thickened module would only give the first
summand. If a comparison of classes first takes place on the
nilpotent cone, descend to $Z$ by [S1](../ac/specialization.md)
**before** applying this length. At a nonmaximal shape the length
need not be finite on the bigger category.

## I162. Computing one layer on its own path

In (DC3b) fix one layer $N_i$ killed by $J'$. Use the parameter
$s$, the localized module $M$ and the embedded lattice $P$ from
(DC3e). Its reduction $P/sP$ is supported on $Z$ by the three
power-rank tests of [Y1](../ac/minors.md), since the punctured
action factors through the reduced family for the full bound.
Write $r$ for the number of source columns strictly greater than
$\kappa$. Use the insertion correction
$$
 e=[\epsilon=(-1)^r\ \text{and}\ \kappa-c'_{r+1}\text{ odd}]
$$
of [I1](../ac/insertion.md), with $\epsilon$ for the doubled
space. At a fitted $T$ with $e=1$ require the two bottom signs
at length $r+1$ to be opposite. If this fails the coefficient
is zero by Y4. Otherwise write $v(T)$ for the inverse signed
diagram of I1. In positive length $r$ add the counts at lengths
$r,r+2$ and $(e,e)$, shorten every longer source match from
length $j+2$ to $j$ for $j>r$, and retain shorter lengths.
Omit length zero. Then
$$
      \ell_{B_{\mathfrak p}} (P/sP)_{\mathfrak p}
          =(1+e)\dim_{\mathbf C}(N_i)_{v(T)}.                 \tag{I162}
$$

Here is the evaluation step. For $e=1$ use the finite enlargement
$P^+=P+s^{-1}\mathfrak d P$ of Y6. For $e=0$ take $P^+=P$.
Their reductions have equal classes by the power-torsion
calculation of S2. More explicitly the quotient $P^+/P$ is
killed by $s$, so it enters on both sides of the exact sequence
after reduction. Y2–Y5 impose the reduced orbit equations on
the entire enlarged central fibre near $T$. Its algebra over
the orbit is either the orbit ring or the monic quadratic with
unit discriminant. At the closed point it is the product of
$1+e$ copies of $\mathbf C$. Thus the length in I161 is the sum
of the fibre dimensions at these roots.

At **each** root the localized enlarged module is free before
reduction by Y6. Use the path to that root in Y4. It gives a
map of local rings to $\mathbf C[s]_{(s)}$ (or the local
parameter ring of the path). Every inverted element has nonzero
constant term. Base change of a free basis shows that the
closed dimension equals the rank over the fraction field along
this particular path. Inverting $s$ identifies the module with
$M$. Over an algebraic closure of the path field, pair the
opposite $s,-s$ eigenspaces by the form and transport the
grading by matching their induced forms. On the zero-primary
space use the graded primitive chains of D1. Their signs and
lengths from Y4 give an isometry with a **constant** complex
representative $y$ of $v(T)$. These changes combine into a
compact-complex matrix and lift over that field. The point is
now a conjugate of $sA+\widetilde y$.

For [N5](../parabolic/sections.md) evaluate the full group at
this transporter and the middle group at one. The parameter
is the nonzero path parameter. In the punctured ring the three
projectors are polynomials in the total matrix over this field
by interpolation modulo $X^m,X-s,X+s$ for $m$ at least the
middle nilpotence order. Thus imposing this total matrix fixes
the grading. After translation to $A$, setting the grading
equal to $A$ cuts out exactly $H$. Evaluation at one on the
covariants there has inverse $u\mapsto(h\mapsto h^{-1}u)$.
The remaining matrix equations set the middle entries equal
to $y$. Taking invariants commutes with this quotient by
averaging the coefficients of the invariant equations and
with extension of scalars by the coaction kernel. This gives
exactly the base change of $N_i/\mathfrak m_yN_i$. The scalar
character changes covariance, leaving this dimension unchanged.
This proves (I162) even if the module vanishes on that path.
A strict lower support contributes zero. The quadratic case
cannot occur at a fitted starred top by the column parity test.

## I163. The two reductions with their operators

Keep the entire $M'$ in (DC3i). With $p=t,\ q=s$ let $L$ be
the one finite graded lattice of the affine construction there.
To see why one may use it on both axes, take the quotient of
a finite block of the ambient module by the block of $L$. It
is Noetherian over $\mathbf C[t,s]$. After inverting $s$ the
chosen columns generate modulo $t$, so $t$ is surjective on
that quotient. If $t c=0$, write $c=t^m c'$ where the kernels
of $t^m$ and $t^{m+1}$ have stabilized. Then $c=0$. Reduction
of the inclusion of lattices is consequently an isomorphism.
After inverting $t$, interchange the roles, using the columns
adjoined at $(1,0)$. Every vector lies in a finite block.

Use $F(a,b)$ for reducing by $b$, removing $a$-power torsion
and reducing by $a$. Thus in [the two-axis comparison](../../../CombUnipotent/AC/ReesWeakComparison.lean)
$$
 W=F(p,q)=Q_*/tQ_*,\qquad Y=F(q,p)=P_*/sP_* .
$$
These letters name the reductions, and $Y_j$ still denotes
the **induced pair**. On the axis $s=0$ the map to Laurent
coefficients of $Y_j$ has kernel the $t$-power torsion by
localization. It gives the exhaustive good filtration of S4.
On $t=0$ restrict the operators of (DC3d) to the covariants
with values in $M'$. Their restriction along the coordinate
ring is multiplication by the total entries. Indeed the
linear coordinate in direction $l$ acts by the class of
$t\pi_{s/t}(\operatorname{dir}l)$ by the trace pairing. This
holds before reduction by $J'$ and still holds on the quotient
by $s$-torsion. At the last reduction $s$ acts by zero, so a
polynomial with coefficients in $B$ now acts by its value at
zero. These are the symbol and parameter maps in the two
comparisons. Agreement on all linear functions suffices by
polynomial generation.

Intersect $P_*$ with the successive localized covariants of
$(J')^i M'$. The successive localized quotients are precisely
the covariants of $N_i$ by compact averaging. The intersection
quotients embed there, and each localizes onto its target by
clearing a power of $s$. They are finite because $P_*$ is finite
over $B[s]$. Their $s$-regularity gives exactness modulo $s$,
since a lift whose image is divisible by $s$ can be adjusted
by $s$ times a lift of the quotient vector. Their specializations
have the same classes as those of the individual (DC3e)
lattices by comparison in their sum, using S2. All these
reductions are supported in $Z$ by the rank bound used in I162.
This proves the bound for $Y$ and gives its length at $T$ as
the sum of (I162) over $i$.

The compact finite multiplicities in (DC3i) allow S3 on $L$.
The correction term $(tL\cap sL)/stL$ is the same kernel in both
orders. Hence $[W]=[Y]$ on the nilpotent cone. The support test
and closed inclusion of S1 give the bound for $W$ and equality
on $Z$. Apply I161 and independence of the good filtration in
S4. This computes every weak reading of $Y_j$. In the notation
of [the rank theorem](../../../CombUnipotent/LeviExtension/PencilRankFormula.lean)
the numbers $d_u$ for (DC3g) are the ordinary dimensions of the
$J$-layers at $T$ of a single specialized lattice, since completion
is exact on its finite modules and preserves the closed fibre.
Thus the sum in (DC3h) is the integer just computed for **one**
$i$. The reading (DC3b) and linearity of signed insertion add
these answers to $(1+e)m(v(T))$ at a surviving target and zero
at a failed split. A larger common exponent only appends zero
layers. Off the fitted indices both readings vanish by the
signature and column test of (DC3a) and I1. This proves the
comparison for the zero module and for an empty signed top as
well. Repeat for each prescribed scalar extension. The factor
counting the $Y_j$ occurs only here, independently of the
number of roots above $T$.
