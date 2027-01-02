# From the compact column bound to a common family of tests

[The input](theorem21-input.md) · [One coefficient](one-coordinate.md) ·
[The finite image](fixed-operator.md) · [The local tests](one-frequency.md) ·
[#809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[#810](https://github.com/jiajunma/unipotentrepn/issues/810) ·
[#707](https://github.com/jiajunma/unipotentrepn/issues/707)

The observation in I146 has rank one. Its range need
not be invariant. We verify two different applications
of finite dimensionality and the constants in the
passage from the compact subgroup to the Lie group.
The compact subgroup always includes the components
and the kernel.

## F14. Finite types on the entire completion

The formal input
[FiniteTypes](../../../CombUnipotent/Analysis/ThetaCompactTypes.lean)
quantifies over **all** finite-dimensional abstract tests.
Two elementary facts supply it.

First let $K$ act unitarily on a Hilbert space $V$, with
all finite-dimensional simple subrepresentations having
finite multiplicity. If only continuous types are specified,
assume the action strongly continuous. For any abstract
finite-dimensional test module $Z$ there are finitely
many maps $A_i:Z\to V$ intertwining the actions whose
common kernel equals the intersection $N$ of the kernels
of all such maps. Start with the whole space. When the
current intersection strictly contains $N$, choose a
vector in the difference and a map not killing it.
The dimension drops. The quotient $Z/N$ embeds by
the selected maps in a finite orthogonal sum of copies
of $V$. Thus it has an invariant positive form and,
when relevant, a continuous action in that norm.
It is a finite sum of simple unitary modules by
orthogonal complements. Each has a finite-dimensional
space of maps into $V$. Indeed any nonzero map from a
simple module has simple image, and its values lie in
the finite multiplicity space tensored with that
simple module, equivalently in the sum of all its
copies. One may see this last assertion by successively
taking mutually orthogonal copies and projecting to
their orthogonal complement, which stops at the
multiplicity bound. Every map from $Z$ factors through
this same quotient. The images of a finite basis of
maps span the required common finite subspace. If
$N=Z$ take the zero subspace.

The argument of the first paragraph applies verbatim
with target a locally finite pre-Hilbert subspace
of smooth compact vectors and continuous finite spans.
Indeed the test embeds after quotienting into a
finite-dimensional sum of the finitely many images
of the chosen maps. All subsequent decompositions
take place on the quotient, and the Hom spaces are
finite by admissibility of the target.

Second, suppose a dense invariant complex subspace
$S\subset V$ is locally finite under $K$ and satisfies
FiniteTypes. Fix any abstract test $Z$ and a finite
subspace $S_Z\subset S$ containing all images into
$S$. For each finite invariant $E\subset S$ orthogonal
projection $P_E$ commutes with $K$, since each unitary
operator preserves $E$ and its perpendicular. If
$A:Z\to V$ intertwines, $P_E A$ therefore has image
in $S_Z$. Given $u\in Z$ and $\varepsilon>0$, choose
$w\in S$ within $\varepsilon$ of $Au$ and take
$E=\operatorname{span}K w$. Then
$\|P_E Au-Au\|\le\|w-Au\|<\varepsilon$. The subspace
$S_Z$ is closed in $V$ by finite dimension, so $Au$
belongs to it. This proves FiniteTypes on the completion
with exactly the same finite subspaces. Taking $Z$ equal
to any finite invariant subspace of $V$ and $A$ its
inclusion also proves $V_{K\text{-finite}}=S$. The
argument needs no compact integral and no orbit topology
on the abstract test.

## F15. The right index of the column action

Let $I$ be finite and $Z=\mathbf C^I$ with unitary
matrix action $\tau(k)=T(k)$. Let $r$ be the given
unitary action of $K$ on the complete space $V$.
Use the inner product conjugate-linear in the first
variable for the column calculation here. For a
complex Hilbert target $E$ with unitary action $R$ take
$X_E=\bigoplus_{i\in I}^{2} E$ with squared norm
$\sum_i\|x_i\|^2$. This is complete, since each
coordinate of a Cauchy sequence converges and the sum
is finite. On this space define
$$
 \begin{split}
   A_x u &=\sum_i u_i x_i,\\
   (\rho_E(k)x)_j&=\sum_i T(k^{-1})_{ij}\,R(k)x_i .           \tag{FC1}
 \end{split}
$$
For the scalar target $\mathbf C$ use the trivial action,
and for $V$ take $r$. The map $x\mapsto A_x$ is a
linear bijection to the space of linear maps from $Z$
to $E$. Its inverse is evaluation at the coordinate
columns. In particular
$$
          A_{\rho_E(k)x}u=R(k) A_x(\tau(k^{-1})u).             \tag{FC2}
$$
Indeed interchange the finite sums over $i,j$ in
(FC1). Thus $\rho_E$ is a linear group action, including
the order $T(h^{-1})T(g^{-1})$ at $gh$. Its fixed
space consists **exactly** of the $x$ for which
$A_x\tau(k)=R(k)A_x$ for all $k$, by (FC2) at
$\tau(k)u$ and then by the converse substitution.

Writing $M=T(k^{-1})$ we have for two columns
$$
 \langle\rho_E(k)x,\rho_E(k)y\rangle
       =\sum_{i,l}\left(\sum_j\overline{M_{ij}}M_{lj}\right)
                            \langle x_i,y_l\rangle
       =\sum_i\langle x_i,y_i\rangle.                         \tag{FC3}
$$
The inner sum is $(MM^*)_{li}$. In particular no
conjugate is placed on the entry of $M$ in (FC1)
itself. The inverse group element supplies surjectivity.
These formulas give the action by real linear isometries
after restricting scalars. Evaluation at any fixed
$u$ is continuous complex linear, since its norm is
bounded by $\|u\|_2\|x\|$ by the finite Cauchy–Schwarz
inequality. The proof uses the sum of squared column
norms, so a supremum norm on the space of functions
$I\to E$ must first be replaced by the Hilbert sum norm
when applying (FC3).

## F16. A pair of projected columns

Let $\Pi_E$ be orthogonal projection in the real
Hilbert space underlying $X_E$ to the fixed vectors
of (FC1). This is a closed subspace by intersection
of kernels of continuous differences. The projection
is complex linear. In fact multiplication by the
imaginary unit and its inverse preserve the fixed
space and its real orthogonal complement, so commute
with the projection. This suffices together with real
linearity. Also $\Pi_E\rho_E(k)=\Pi_E$ by orthogonality
against every fixed vector.

Fix $a,v\in\mathbf C^I$, where $a$ is read as a row
with **linear** evaluation, and write
$$
 \begin{split}
        x(w)_i &= a_i w,&
        t(k)&=a T(k^{-1})v,\\
        c_{\mathbf C}&=A_{\Pi_{\mathbf C}a}v,&
        L w&= A_{\Pi_V x(w)}v .                              \tag{FC4}
 \end{split}
$$
In the first scalar column $a$ denotes the array
$(a_i)$. The map $w\mapsto x(w)$ has norm bounded
by $\|a\|_2$ since the squared norms factor, so $L$
is complex linear and bounded by $\|v\|_2\|a\|_2$.
The choices $a,v$ are independent of $w$. By F15
the map $A_{\Pi_V x(w)}$ intertwines $\tau,r$ for
every $w$. For all $k,h$ the evaluations of the
unprojected orbit are
$$
 \begin{split}
  A_{\rho_{\mathbf C}(k)a}(\tau(h)v)&=t(h^{-1}k),\\
  A_{\rho_V(k)x(w)}v&=t(k)\,r(k)w .                           \tag{FC5}
 \end{split}
$$
Indeed $k^{-1}h=(h^{-1}k)^{-1}$ and
$A_{x(w)}u=(\sum_i a_i u_i)w$ in (FC2). The projected
scalar column takes the constant value $c_{\mathbf C}$
on every $\tau(h)v$, by the fixed-space criterion.
The empty index set gives zero for every evaluation.
In particular it cannot represent a peak of value one.

## I168. Two matrix representations with different roles

Here is a direct check for the rows of
[JAMS.by_family](../../../CombUnipotent/Theory/JAMSUnitarity.lean).
Start with a simple admissible pair $S$ and a
strongly continuous unitary action with compact-finite
part $S$ dense and smooth and differentiated action
the one on $S$. Assume the unitary action irreducible.
These are the outputs of [I5](polar.md) for a positive
simple pair. The same matrix check applies to a summand
of [I153](one-coordinate.md).

* On $\mathrm{GL}_n(\mathbf R)$ real matrices are
  closed under Hermitian adjoint. For the quaternionic
  linear group in [M6](trace-finiteness.md), matrices
  commute with the antiunitary
  $(x,y)\mapsto(-\bar y,\bar x)$. Conjugation by an
  antiunitary preserves the adjoint, so this commutant
  is also adjoint-stable on the full complex frame
  of size $2n$. In each case the real Lie algebra
  is the entire real matrix algebra in question.
* For $\mathrm U(p,q)$ write $I$ for the signed
  diagonal matrix. The defining relation gives
  $g^\dagger=I g^{-1}I$ and $X^\dagger=-IXI$.
  This preserves the group and its Lie algebra,
  since $I$ itself preserves the form. On the
  determinant cover the underlying relations are
  identical and the matrix projection is locally
  an isomorphism.
* For the odd and even orthogonal, real symplectic,
  metaplectic, quaternionic orthogonal and quaternionic
  symplectic rows use the data $(B,J,L)$ of
  [C1](../ac/compact.md). The positive frame comes
  from $B(Lu,Jv)$, here linear in $u$. The other
  convention gives the same adjoint. For any real
  group matrix $g$, both $L$ and $g$ preserve $B$
  and commute with $J$. Hence
  $$
    B(Lgu,Jv)=B(Lu,(LgL^{-1})^{-1}Jv)
             =B(Lu,J Lg^{-1}L^{-1}v).
  $$
  Thus $g^\dagger=Lg^{-1}L^{-1}$ and
  $X^\dagger=-LXL^{-1}$. This uses $L^{-1}$ also
  when $L^2=-1$. The same formulas apply on the
  matrix projection of the metaplectic group by
  the local covering property. There is no restriction
  to the identity component of an orthogonal group.

In all cases the compact subgroup is exactly the
preimage of the unitary matrices. Its Lie algebra is
the skew-adjoint part, by differentiation and the
exponentials of skew-adjoint matrices. The Hermitian
part is the other summand, obtained by taking the
half sum with the adjoint. The real trace form pairs
them to zero and is respectively minus and plus the
real Hilbert–Schmidt product on them. It is invariant
under **all** components by cyclicity. P4a therefore
constructs all the required scalar words from simplicity
and admissibility of $S$. In particular, a central
direction in type A has not been deleted. At matrix
size zero there are no words to test and the real Lie
algebra is zero.

For the compact approximation the linear rows can use the matrix inclusion
of the compact subgroup, adding a trivial line if
needed. In the determinant cover adjoin the unit
scalar whose square is the product of the two compact
determinants. In the metaplectic case adjoin the
unit scalar whose square is the determinant on the
positive grading space as in [M7](trace-finiteness.md).
In either case the scalar is multiplicative by the
compact cover law and separates the two lifts, even
over the trivial matrix group. Thus these give the
faithful compact matrix models used in F2. The
columns are continuous in the lifted compact topology.
For the test use the original matrix height of I146, unchanged by
the lift. Submultiplicativity follows by the two
Hilbert–Schmidt product inequalities and the positive
constant term one. For right compact invariance use the
unitary action on the right of $g$ and on the left
of $g^{-1}$. No nonzero Lie letter comes from the
extra line. Even if a trivial line was needed for
a nonempty compact basis, the number of trace
identities is the size of the original frame.

## I169. The data at every radius

Use the actual irreducible unitary action $U$ on $V$
in [I147](one-coordinate.md), in the frames of I168.
Let $W$ be **all** its smooth vectors with the inherited
norm. Put $D_i=dU(Y_i)$ for a real Lie basis,
$L(w)=\max_i\|D_iw\|$ and $j:W\to V$ the inclusion.
Use zero for an empty maximum. With $P$ a nonzero
complex linear contraction and $\alpha\ge0$ keep
$p(w)=\sup_g H(g)^{-\alpha}\|PU(g)w\|$ on $V$.
The supremum is finite by contractivity. By I168,
$H(gk)=H(g)$ for $k\in K$. Hence $p(U(k)w)=p(w)$.
Its kernel is closed, invariant and proper, so zero.

In [column_common_test_alternative](../../../CombUnipotent/Unitary/UFCommonAlternative.lean)
use $j$ over the real numbers, $i:K\to G$ the inclusion
and $r(k)$ the complex linear endomorphism underlying
$U(i(k))$ on **all** of $V$. By F14, $r$ has the required
finite image property, including for a test without a
specified topology. Use any orthonormal basis of the
nonzero faithful compact model in I168. The only local
hypothesis is a single open neighborhood at each radius.
For $R\ge1$, intersect $K$ with the exponential chart
image of a small open ball in
$\sum_i |z_i|<1/(4R)$ around zero, using the identity
sheet at a cover. For $k$ there and $L(w)\le R\|w\|$,
integration on the unit time interval gives
$$
 \|U(i(k))j w-j w\|\le\sum_i |z_i| L(w)\le\|w\|/4 .
$$
The speed is constant in norm by unitarity. The set
contains just the identity locally if the dimension is
zero. The remaining conditions are the nonnegativity of
$L$, its homogeneity under positive real scalars and
closed invariant subspace irreducibility of $U$.

To see why these data suffice, take the scalar peak
$t=b^m$ of [F2](fixed-operator.md) for this neighborhood
and write it as in (FC4) using the matrix of the
finite test of F2. Apply the minimum norm argument
of F1 there to the **one pair** $(a,x(w))$ of F16
on the real Hilbert sum. The fixed space splits as
the sum of the two fixed spaces by the diagonal action,
so the projection equals the pair of individual
projections. Evaluating by (FC5) gives a single limit
of real convex combinations of
$(t(k),t(k)r(k)w)$ equal to $(c,L_0w)$, where $c=c_{\mathbf C}$
and $L_0w$ denotes the second projected evaluation in
(FC4). In particular $c$ is real. With peak thresholds
$a_0<r_0$ and $d$ centers in F2, sum the translated first
evaluations in (FC5) at those centers. This gives
$d c\ge r_0^m>0$ since at least one translate is that
large at each orbit point. Hence $8a_0^m\le c$.

Set $B=c^{-1}L_0$. Compact invariance and continuity of
$p$ give $p(Bw)\le p(w)$ by taking the same combinations.
For $w$ with the displacement bound, the contribution
of the neighborhood to the error before division by
$c$ is at most the total weighted mass times $\|w\|/4$.
Outside use $2a_0^m\|w\|$. Passing to the limit gives
$\|Bw-w\|\le\|w\|/2$. By F15–16 every projected column
intertwines the finite test with $r$, so F14 bounds
**all** outputs in one finite-dimensional space.
On its unit sphere $p$ has positive minimum, giving
the fixed-radius estimate of F4. If the space is zero
the displacement bound forces $w=0$. Restricting the
space to real scalars gives the same witness for
[compactApproxAt](../../../CombUnipotent/Unitary/UFFixedModel.lean).
No derivative of $B$ is needed. The dyadic argument
[P2a](projection.md) now applies to $p\circ j,L$ on
$W$. In dimension zero the estimate at one suffices.

## I170. All tests before choosing the subsequence

Take the bad alternative of I169 in positive dimension.
For its dyadic indices $n_l$ and least exponents $c_n$
put $h_l=2^{-n_l}$ and $C_l=2^{c_{n_l}}$. The units
$w_l\in W$ satisfy $h_lL(w_l)\le2$ and $C_lp(jw_l)\to0$.
For every $l$ and **every** $y\in W$,
$$
                 \|y\|\le C_l p(jy)+h_l L(y).
$$
From here use the complex isometric inclusion $J$ with
the same values as $j$. The norm on the finite tuple of
derivatives in this inequality is the maximum norm.
The smooth space is invariant by translation and by all
letters. Give it the action $U(g)|_W$. Differentiating
the translation identity gives the transport of $D_i$
by $\operatorname{Ad}(g^{-1})Y_i$ and skewness follows by
differentiating the inner product.

For [frequency_sample_exclude](../../../CombUnipotent/Unitary/UFSampleExclude.lean)
in the six native rows use the Lie basis above and any
complex basis of the original defining space. Use
[the chart of S3](one-frequency.md) for the even bump
$\kappa$ of S4 and choose $N$ once so that the scaled
support is in the chart for $l\ge N$. Define a family
of complex linear endomorphisms of $W$ indexed by
the Lie letters and one extra index $\ast$ by
$$
 A_{\ast,l}=A_{h_l}(\kappa),\qquad
 A_{i,l}=\mathrm i A_{h_l}(\partial_i\kappa)
                  \quad(l\ge N).
$$
Set all of them to zero for $l<N$. Use the following
bounds, uniform in the vector and the tail index.

* Take $M$ to be the maximum of one and the $L^1$ norms
  of the bump and its first partials. The operator norm
  on $W$ is at most $M$. Take $K_1=M\max H^\alpha$
  on the compact chart image used in S3. Translation
  bounds $p(U(g)v)\le H(g)^\alpha p(v)$ follow by
  $H(xg)\le H(x)H(g)$, hence
  $H(x)^{-\alpha}\le H(g)^\alpha H(xg)^{-\alpha}$. Thus
  $C_lp(JA_{i,l}y)\le K_1 C_lp(Jy)$, including at $\ast$.
* The adjoint formula of S3 gives symmetry. By (S6)
  choose constants $B_0,B_1\ge0$ bounding all commutators
  by $\delta_l=B_0h_l$ in operator norm and all differences
  $h_lD_i A_{\ast,l}-\mathrm i A_{i,l}$ by $r_l=B_1h_l$.
  These are maxima over finite lists. Both tend to zero.
  The sign follows from
  $\mathrm i^2 A_{h_l}(\partial_i\kappa)=-A_{h_l}(\partial_i\kappa)$.
  By (S7) the first real expectation on $w_l$ is at least
  $3/4$ on that same tail.
* For **each** word shorter than the matrix size use its
  own constant in (S5) for the scaled word on $A_{\ast,l}y$.
  The bound is that constant times $\|y\|$, including
  for the empty word. This follows by (S4) on the fixed
  compact support with the original $N$ at every order.
  For the unscaled trace equations on every $y$ use
  [I31](frequency-application.md) and [P4a](projection.md).
  The coefficient uses the trace-dual matrices of I168
  in the tuple order. Only the **operator letters** are
  permuted, averaging over all labelled permutations.

This supplies the common family before choosing a
single vector of the subsequence. In particular the
input to [I148](one-coordinate.md) follows by S1–2
on the underlying real space with seminorms $C_l pJ$.
Choose the index on each selection at least $N$.
The simultaneous limits give real scalars with the
first at least $3/4$. Evaluate the derivative bounds
and the word bounds on those same smooth units.
The displayed all-vector inequality remains valid
on the selected indices. No bound for the derivatives
of the selected units is needed. The same construction
of the family applies to the four type A rows, with
the direct matrix argument of I148 for the contradiction.

## F7. Transport of the test under two heights

Let $G$ be a group, $C$ a subgroup, and $H:G\to[1,\infty)$
symmetric under inversion, submultiplicative and invariant
under right multiplication by $C$. By inversion it is
left invariant under $C$ as well. Put $b=H(1)$, and
$$
          H_0(g)=
          \begin{cases}1&g\in C,\\ H(g)&g\notin C.\end{cases}
$$
Then $H_0$ is symmetric and submultiplicative, is one on
$C$ and satisfies $H_0\le H\le b H_0$. Indeed a product
in $C$ has new height one. If a product is outside $C$
and one factor is inside, use invariance for that factor.
Otherwise use submultiplicativity of $H$. This construction
is for estimates needing only local upper bounds. No
continuity of $H_0$ at $C$ is claimed.

For a unitary action $U$, a contraction $P$ and $a\ge0$
use the actual [test](../../../CombUnipotent/Unitary/UFTestModel.lean)
$p_H(w)=\sup_g H(g)^{-a}\|PU(g)w\|$. One has
$$
           p_H(w)\le p_{H_0}(w)\le b^a p_H(w),\qquad
                 p_H(U(k)w)=p_H(w)\quad(k\in C).              \tag{F8}
$$
All terms in a supremum are between zero and $\|w\|$.
Compare each pair of terms using monotonicity of the
nonnegative power and take suprema. For invariance use
the bijection $g\mapsto gk$ and the original right
invariance. Both tests are continuous since each is
subadditive by the triangle inequality before taking
suprema, even and bounded by the norm. Consequently
a polynomial estimate with $p_{H_0}$ transfers to the
original test by multiplying the **constant** by $b^a$,
keeping the exponent in the radius unchanged. Right invariance
of $H_0$ holds on each right coset, so its test is compact
invariant as well. The comparison of the tests works with
any normalized height satisfying the two inequalities.

## F8. The matrix height and a continuous alternative

In the positive compact frame of I168 use
$C=i(K)$, including all sheets. The matrix homomorphism
$g\mapsto M_g$ can forget a finite kernel. For
$n=\dim_{\mathbf C}M$ put
$$
 H(g)=1+\|M_g\|_{\rm HS}^2+\|M_{g^{-1}}\|_{\rm HS}^2 .
$$
Use the real matrix convention with its real dimension
if the height was defined in that frame. The height is
symmetric. By Cauchy–Schwarz in each matrix entry and
summing, $\|AB\|_{\rm HS}\le\|A\|_{\rm HS}\|B\|_{\rm HS}$.
The product of the two heights therefore dominates all
three terms of the height of the product. The compact
matrices are unitary, so multiplying on either side
preserves the squared norm by orthogonality of rows
or columns. Thus F7 applies with $b=1+2n$, also for
$n=0$ and on the cover.

If continuity of the new height is desired take
$$
   H_1(g)=\max(1,\|M_g\|_{\rm op}^2,\|M_{g^{-1}}\|_{\rm op}^2).
$$
The same conclusions hold as for $H_0$. Indeed the
operator norm is submultiplicative by composition
and at most the Hilbert–Schmidt norm by Cauchy–Schwarz.
The reverse squared comparison costs $n$ by summing
the bounds for the images of an orthonormal basis.
These prove $H_1\le H\le(1+2n)H_1$ and continuity,
including the zero space. On unitary matrices both operator
norms are one for a nonzero space, and the constant term
ensures $H_1=1$ also in dimension zero. Dividing the original height
by $b$ is unnecessary and would require a fresh proof
of submultiplicativity.

## I171. The path bound on the given unitary model

For the native groups there is a shorter application
of the same proof. Use [frequency_path_bound](../../../CombUnipotent/Unitary/UFCompactPathBound.lean).
It takes one family indexed by **all** natural numbers
and demands height exactly one on the compact subgroup.
The original $H$ has value $1+2n$ there. To verify both
requirements proceed as follows.

1. Use $H_1$ of F8 with the **same** exponent $\alpha$
   and observation $P$. The test satisfies
   $p_H\le p_{H_1}\le(1+2n)^\alpha p_H$ by F7. Work on
   the smooth subspace of I169, with its complex norm
   and isometric inclusion $J$. By I168–169 the group
   homomorphism from $K$, the endomorphism action $r$,
   the finite image condition, the faithful compact model
   and the nonzero contraction on the irreducible
   completion satisfy all the corresponding hypotheses.
2. Take for $B_0$ an open ball at zero inside an
   exponential chart in the real basis coordinates.
   For all $z$ and $t\in\mathbf R$ put
   $F(z,t)=\exp(t\sum_i z_iY_i)$ in the actual group.
   Thus $F(z,0)=1$. The derivative of $U(F(z,t))Jx$
   at every real $t$ is
   $U(F(z,t))J(\sum_i z_iD_i x)$ by the one-parameter
   group law and smoothness of $x$. This gives the
   two-sided derivatives at both endpoints. For each
   $\varepsilon>0$ take the preimage in $K$ of the
   exponential image of the intersection of $B_0$
   with $\sum_i |z_i|<\varepsilon$. This is open at
   the identity by the chart, and every $k$ there
   has a preimage $z$ with $F(z,1)=i(k)$. On a cover
   take the chart upstairs. No logarithm is needed
   on another sheet or component. In Lie dimension
   zero use the singleton chart.
3. In positive dimension use the formula of I170 with
   $h_l=2^{-l}$ before passing to any subsequence,
   independently of any alternative. Choose the
   chart index $N$ for this whole sequence. The proof
   of (S7) gives the lower bound $3/4$ for **every**
   smooth unit $y$ with $h_l L(y)\le2$ when $l\ge N$.
   The seminorm estimate holds without $C_l$ by
   integration of the translate bound with $H_1$,
   using $K_1=M\max H_1^\alpha$ on the compact chart.
   The symmetry, commutator, derivative and word bounds
   depend only on the bump, the chart and the scale.
   Thus the whole family satisfies them with
   $\delta_l=B_0'2^{-l}$ and $r_l=B_1'2^{-l}$ for fixed
   constants. The adjoint transport, skewness and
   unscaled trace equations of I170 are independent
   of the scale. In dimension zero I169 suffices
   directly. One can also use the identity as the
   extra test, all errors zero and $M=K_1=1$.
   Every positive degree tuple sum is empty, with
   scalar zero, and only the empty word occurs.

The written deduction is short. The paths give the
displacement in I169 with $\varepsilon=1/(4R)$,
hence the common approximation at every radius for
$p_{H_1}$. In the bad alternative restrict the family
to $l=n_j$ with $n_j\ge j$. For $j\ge N$ all tail
estimates persist. Multiply the test bound by
$C_j=2^{c_{n_j}}$ and apply the expectation bound to
the corresponding bad units. This gives exactly I170,
so S1–2 and I148 exclude that alternative. Equivalently
these are the hypotheses of
[frequency_polynomial_bound](../../../CombUnipotent/Unitary/UFPolynomialBound.lean).
The resulting polynomial estimate transfers to $p_H$
by F7. Thus the original continuous seminorm of I146
and the exponent in the radius remain unchanged.
