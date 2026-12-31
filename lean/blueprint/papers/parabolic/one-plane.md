# Induction through one isotropic plane

[JAMS pp. 67–69](https://doi.org/10.1090/jams/1082) · [column lengths after (9.35) and the last line of (9.37)](../../../../papers/BMSZ_JAMS_review.tex#L510) · [#689](https://github.com/jiajunma/unipotentrepn/issues/689) · [#415](https://github.com/jiajunma/unipotentrepn/issues/415) · [#347](https://github.com/jiajunma/unipotentrepn/issues/347)

Use [N1–N7](sections.md) for the normalized action and its two
localized reductions. Use the full complex orbit of the smaller
skew algebra as a bound, including both orientations when necessary.
First compute the bound using the word ideal. Then compute one fibre
per signed orbit by [divided minors](../ac/minors.md). All orbit
counts use the bottom convention of [D1](../ac/signed.md).

## U1. The signed inverse before specializing

Take $\kappa>0$, even for a quaternionic group, and allow arbitrary
depth. Write $c'_i$ for the source columns with zero padding,
$q=\#\{i:c'_i>\kappa\}$, $b=\kappa-c'_{q+1}$ and
$e=[\epsilon=(-1)^q\ \text{and}\ b\text{ odd}]$. Insert
$\kappa+e,\kappa-e$ after column $q$ and discard terminal zeros.
These heights are ordered. The only nontrivial inequalities when
$e=1$ are $c'_q\ge\kappa+1$ if $q>0$ and
$\kappa-1\ge c'_{q+1}$. Rows longer than $q$ gain two positions.
There are $b-e$ rows of length $q+2$, $2e$ of length $q+1$,
and $c'_q-\kappa-e$ of length $q$ if positive lengths are
being counted. Shorter lengths are unchanged. When length $q+2$
is restricted by the form we have $\epsilon=(-1)^q$ and $b-e$
is even. The remaining length-$q$ count then has the same parity
as $c'_q-c'_{q+1}$ if $q>0$. If length $q+1$ is restricted,
its count is zero. This proves admissibility of the complex shape
also when the source has no signed point.

At a signed target let $A_j$ be its bottom pair in length $j$.
If $e=1$ require $A_{q+1}=(1,1)$. To invert, leave all shorter
lengths than $q$ alone, put
$$
 A'_q=A_q+A_{q+2}+(e,e) \quad(q>0),\qquad
 A'_j=A_{j+2}\quad(j>q,\ j\ge1).
$$
Ignore length zero. In quaternionic type, existence of a signed
target forces $e=0$ since otherwise the inserted heights are odd.
For $e=0$ these sums preserve both equal counts and even coordinates
where required. For $e=1$ in the remaining types the length-$q$
constraint, when present, requires equal counts. The extra pair
has this property. The reconstructed total at length $q$ is
$c'_q-c'_{q+1}$. Each of $\kappa-e$ two-position shortenings
removes one sign of each kind. With the two one-position shortenings
of a split pair the combined loss is again one of each. Thus the
signature is the source signature, including for $q=0$ when
length-zero chains disappear. This proves uniqueness and shows
that an empty signed source top permits no surviving target.

Conversely, starting with $A'$, use any $W$ of total $b-e$ for
$A_{q+2}$ and set $A_{q+1}=(e,e)$,
$A_q=A'_q-W-(e,e)$ if $q>0$, retaining exactly the nonnegative
assignments satisfying D1. The other entries are forced by the
inverse. In a paired length the allocation uses equal counts,
and if $e=1$ it first reserves a split pair at positive length
$q$. The total available is $c'_q-c'_{q+1}\ge b+1$ there.
In a free length distribute the required total inside the two
capacities, in units of two for even-coordinate types. In those
types $b$ is even **when a signed source top exists**, since all
source columns are then even. For $q=0$ there is no capacity
constraint. Each different choice changes $A_{q+2}$ and hence
gives a distinct orbit. We still have to prove the split test
and the multiplicity in the special module.

## U2. Evaluating the full ideal on compact sections

Suppose the nonzero joint pair for a flag is bounded on the
annihilator side by an invariant closed Levi bound. Let
$I_\tau$ annihilate its infinitesimal Levi action with the scalar
normalization in N1. Translation by that scalar character is
a filtered automorphism with identity associated graded.
The full intersection $I^\circ$ of the complex matrix Levi
translates of $I_\tau$ is a finite intersection and still satisfies
the bound by [PJD1](../ac/induction-bound.md). The proof there
uses the chart of the identity in each factor and the product
of the nonzero leading symbols. It applies to any number of
blocks. Take $J=S(I^\circ)$ for the antipode $S$ on words.

Use [PJ1–PJ2](../ac/parabolic-core.md), writing $\mathfrak q$
for the parabolic so that $\mathfrak p$ still denotes the slice.
Let $\mathfrak a$ be the inverse image of $J$ under the quotient
$U(\mathfrak q)\to U(\mathfrak l)$, $Q$ the intersection of all
full complex translates of the left ideal $U(\mathfrak g)\mathfrak a$.
The word support of $U(\mathfrak g)/Q$ lies in the closure of the
full conjugates of upper block matrices with Levi symbol in the bound
embedded by $\iota$. In particular all free radical entries are allowed.

Evaluation at one satisfies $\operatorname{ev}_1D_Y=
\tau(Y)\operatorname{ev}_1$ for $Y\in\mathfrak q$, by choosing
zero compact component at one in N1. Iterate on parabolic words.
Since $S(\mathfrak a)$ maps into $I^\circ$, evaluation kills the
actions of the **right** ideal $S(\mathfrak a)U(\mathfrak g)$.
For $v\in S(Q)$ and $k\in K$, covariance gives
$$
 (D_v F)(k)=
 \operatorname{ev}_1 D_{\operatorname{Ad}(k^{-1})v}(k^{-1}F)=0.
$$
Indeed the transported word is in the same right ideal by full
stability, and the compact action uses the actual lift of $k$.
Thus $S(Q)$ annihilates the pair. On a homogeneous symbol the
antipode gives just the sign of its degree. This yields the
claimed bound for the **annihilator**, already on compact sections.

In 9.5 the bound needed on the Levi is
$\{0\}\times\overline{\mathcal O'}$. The smaller annihilator
acts by zero. The linear enveloping image is finite dimensional
by N3, so the graded ideal of its kernel contains every homogeneous
polynomial of sufficiently high degree in those letters.
This proves the joint bound by the two separate ideals. Apply
[I2](../ac/insertion.md) to each upper block. Its power ranks
are bounded by the shape of U1, so (NR5) gives the required
closed full orbit bound. For zero input the induced pair is zero
and the annihilator is the unit ideal. By B2 the same bound
also contains every symbol support.

## U3. Local lengths and weak coefficients

Keep the full compact Levi $H$ in each source class. Use the
homogeneous radical ideal of the smaller orbit bound on its
slice. The ideal is homogeneous since multiplying a nilpotent
by a nonzero scalar preserves its full Jordan type. Its powers
give a finite filtration by B2 and the radical test. On each
successive quotient $N$ the bound ideal acts by zero. The
punctured covariants of $N$ are a module over the reduced
coordinate ring $A[s^{-1}]$ in Y1. Indeed the effective algebra
for the prescribed bound, before quotienting by the additional
annihilator of $N$, is
$\mathbf C[K]\otimes\mathbf C[Y'][s,s^{-1}]$. It is reduced
by the matrix charts or by expanding in independent functions
on the two factors. A polynomial vanishing on every image
vanishes in this algebra. This proves the module assertion even
if the annihilator of a smaller support in the bound has nilpotent
layers. Take any finite equivariant lattice in these covariants.

Use Y1–Y5 at a target point $x$ of the induced full shape.
For $e=0$ the special algebra at an allowed point is the orbit
ring. For $e=1$ the opposite Schur complements supply the divided
coordinate $u$ after adjoining the missing minors divided by $s$.
The central algebra is quadratic with discriminant a unit, and
both roots occur at a split point. At a nonsplit point the chart
is empty. The ring argument in Y2 is necessary after the numerical
rank drop of Y1. The numerical drop alone imposes no equations
on nilpotent coefficients.

The enlargement $P^+=P+s^{-1}\mathfrak dP$ in Y6 is finite
over the original algebra and has the same class at zero by
S2. It equals the module generated over the enlarged algebra
in the chosen chart. Hence its **whole** central restriction
there is killed by the target reduced ideal. In particular there
is no further target layer to add for this particular lattice.
By Y6 it is locally free over the enlarged algebra before setting
$s=0$ near each point above $x$. Each root summand in its fibre
can therefore be evaluated along its own lifted path. One must
prove this freeness before comparing generic and special dimensions.

For (9.38) take only fibre dimensions. This calculation omits the
representation-ring comparison in U5. On each reduced source
layer $N$ use the same enlarged lattice of Y6. The top fibre
at $x$ has one summand for each root in Y5, since the quadratic
algebra splits with two distinct roots over the residue field.
Its dimension is already the sum of all the layer ranks there,
because after restriction the reduced orbit ideal acts by zero.
An empty chart gives the zero module there.

For a given root the path through it induces a local ring map to
$\mathbf C[s]_{(s)}$ by Y4. Base change of the free module of
Y6 is free of that same rank. After passing to $\mathbf C(s)$
the enlarged lattice and the old punctured module agree. Over
a finite field extension choose bases for the three primary spaces
as in N5. The opposite spaces are in perfect duality and the zero
space has the signed type read in Y4. G1 and the two primitive
forms in D1 give an isometry on this middle space, by successively
using unit pivots and adjoining square roots when necessary.
The matrix on it can therefore be put equal to a **fixed complex**
representative $y$ of the inverse diagram. All these changes
preserve the grading and extend to an element of $K$ after
lifting its sheet. In these coordinates the total matrix is
$sa+y$ on the indicated summands. The punctured fibre calculation
N5 shows that its dimension is $\dim N/\mathfrak m_yN$.
Dimensions do not change on field extension. This proves exactly
one copy of the source layer dimension per root, even when that
dimension is zero.

The covariant functor on the punctured family is exact by
compact averaging. Specialization of classes is additive by S2.
After adding the finitely many source layers, N6 and S1 identify
the result with the weak ranks of every good filtration of the
actual induction. Thus the number multiplying the source
coefficient is $1+e$ for an allowed inverse and zero if the
inverse fails. Every strict source support contributes zero on
target tops. The calculation uses neither characters of the
stabilizers nor any wavefront comparison.

## U4. The six rows of (9.38)

In JAMS 9.5 put $u=c'_1$, $\delta=\kappa-u$ and assume
$\kappa\ge c'_2$. Use $e_j=(j,j)$ in this paragraph and write
$[P,Q\mid R]_{A'}=(P,Q,A'_1-R,A'_2,\ldots)$.
Drop any negative-coordinate term. U2 gives the orbit bound
required to read the left hand side. Use the actual compact-finite
comparison in N6, then U3 and the following case division.

* If $\delta\ge0$, $q=0$ and $b=\delta$. Then $P=(e,e)$,
  $Q=W$, $R=0$. For $B,D,C^*$ the two-chain counts are equal.
  With even $\delta$ this gives $Q=e_{\delta/2},P=0$ once.
  Odd $\delta$ here requires $B,D$ on a signed input and gives
  $Q=e_{(\delta-1)/2},P=e_1$ twice. For $C,M,D^*$ the output
  has $P=0$ and any $Q$ of total $\delta$, once each, with both
  entries even for $D^*$.
* If $\delta<0$, then $q=1$ and $b=\kappa-c'_2$. The total
  in $A'_1$ is $b-\delta$. We have
  $P=A'_1-W-(e,e)$ of total $-\delta-e$, $Q=(e,e)$ and
  $R=P+(e,e)$. For $B,D,C^*$ use any $P\le A'_1$ of total
  $-\delta$, both entries even for $C^*$, with $Q=0$ and $R=P$,
  once each. For $C,M,D^*$ the pair $A'_1$ is split equally,
  so $b$ and $\delta$ have the same parity. Even $\delta$ gives
  $P=R=e_{-\delta/2},Q=0$ once. Odd $\delta$ here requires $C,M$,
  and $t=(1-\delta)/2$ gives $P=e_{t-1},Q=e_1,R=e_t$ twice.
  Indeed $b$ is then odd and positive, so $b-\delta\ge2t$.
  The split pair of two-chains has already used one of each
  sign when reconstructing the input.

These cases exhaust the allowed diagrams by U1. There is no
restriction on a splitting into two coordinates beyond D1 and
the nonnegativity tests. The exceptional degrees are those of
the quadratic algebra in U3. The complex insertion uses
$\epsilon$, so $D^*$ is on the orthogonal side and $C^*$ on the
symplectic side of (9.35), including bounds without signed points.
The signed lists retain their indicated types. Both metaplectic
summands of N3 give the same rule, since the central involution
acts on sections by the inducing involution and acts trivially
on all matrices. Thus (9.38) is an equality of integral weak
cycles and extends by linearity over $\mathbf C$.


## U5. The full stabilizer action

To see equivariance on these paths at every depth, put
$\lambda(z)T^i v=z^{d-1-2i}T^iv$ on length $d$. It is an isometry
centralizing the diagonal group $R$ of R1 and commuting with $L$.
The uncorrected chain step has weight $-2$. An ordinary last
arrow lowers the index by one with coefficient $s^2$. The paired
last arrow in I4 preserves index with coefficient $\pm s$.
Every term lowering the index by $l$ in the form correction
has coefficient proportional to $s^l$, by reducing the corresponding
monomial in D3 or I4. The same is true of the finite binomial
square root. Consequently for $s=z^2$ the corrected path is
$$
 x_i(s)=s\,\operatorname{Ad}(\lambda(z))x_i(1).
$$
A square root on the cover can be taken after one more field
extension. The sheet commutes with all lifts of the centralizing
matrices. Scaling the two primitive isotropic generators reciprocally
does not change any formula. Thus the root stabilizer $R_i$ fixes
the path and exchanging the two lines transports one path to the
other. This includes the empty pivots and $q=0$.

Write $x_i(1)=\operatorname{Ad}(k_i)(a+y_i)$ using its semisimple
and zero-primary spaces. By the path construction $y_i$ has exactly
the inverse diagram in U1. N5 after scalar extension identifies the
generic fibre along this path with the fibre at $s y_i$, acted
on through $h_i(r)=k_i^{-1} r k_i\in H_{y_i}$. Multiplication by
$s^{-j}$ on degree $j$ carries the fibre at $y_i$ to this fibre.
For a linear coordinate $f$ the relation
$(f-f(y_i))v_j$ maps to $s^{-j-1}(f-sf(y_i))v_j$, so this
is an equivariant isomorphism with inverse given by the reverse
scalings. A free module over $\mathbf C[s]_{(s)}$ has the same
rank in both fibres. For each $r\in R_i$ its trace has this
constant value of the generic character in the fraction field
and hence at zero. The compact character test of R2 identifies
the class on $R_i$.

For a two-point orbit of roots the sum of the transported spaces
is induction from one point. Send a vector in a coset copy to its
translate in the corresponding summand. The stabilizer relation
makes this map independent of representatives and it is invertible
by projection to the two summands. In the one-point case the
stabilizer is $R$ itself. Inflating along the diagonal projection
$\pi_x:K_x\to R$ recovers the full class by R2. Exact compact
averaging, S2 and N6 now sum the answer over every source layer.
For $\mathcal B_x$ the resulting set of roots we obtain
$$
  C_x^K(I)=\pi_x^*\sum_{i\in R\backslash\mathcal B_x}
        \operatorname{Ind}_{R_i}^{R}h_i^* C_{y_i}^{H}(X).        \tag{U5}
$$
Different transporters give isomorphic pullbacks, since they
differ by transport of the original equivariant module. In
particular no compact character of the linear group has been
discarded. Taking dimension gives $1+e$ times the unique inverse
coefficient, or zero when there is no inverse. If the support
misses a source top point then all its layer fibres there are
zero. This proves the assertion for a strict source bound and an
empty signed top as well.
