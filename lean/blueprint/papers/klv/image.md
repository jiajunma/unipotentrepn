# The three direct image calculations

[Counting v4, C-6.14](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=48) · [#758](https://github.com/jiajunma/unipotentrepn/issues/758) · [Operator conventions](operators.md)

We give the details for a closed embedding, a projective
projection and the composition with an open inclusion. This
allows the smooth domination in G4 to be used on the
operator side. In particular no choice of a topological
splitting is lifted to an operator module.

## F1. Transfer

Let $f:S\to T$ be an algebraic map between smooth complex
quasi-projective spaces of dimensions $n,m$. Use right
modules as in O1. Write
$$
 P_f=\mathcal O_S\otimes_{f^{-1}\mathcal O_T} f^{-1}D_T,\qquad
 f_+N=Rf_*(N\otimes^L_{D_S}P_f).                                 \tag{K32}
$$
The right action on $P_f$ is multiplication. The left
$D_S$-action differentiates a coefficient and also
takes the differential of the map. In coordinates $t_i$
on $T$, a vector field $v$ on $S$ adds the terms
$v(f^*t_i)\otimes \partial_{t_i}P$ on $1\otimes P$.
The chain rule gives independence of coordinates
and the operator relations. In (K32) one may use
alternating affine chart complexes as in D4.
For a complex of operators the terms after transfer
are quasi-coherent over functions locally on induced
resolutions, with the arrows linear over the pulled
back ring of target operators. Affine intersections
are acyclic for the underlying terms.

These direct images compose. If the next map is
$g:T\to V$, the tensor of $P_f$ with $f^{-1}P_g$
over $f^{-1}D_T$ is $P_{gf}$ by substitution and
the chain rule. There are no higher terms here,
since as right module the first is induced from
functions and the second is locally free, possibly
of infinite rank, over $\mathcal O_T$. Explicitly
resolve the first coefficient over $f^{-1}\mathcal O_T$
and induce, using its flat extension to operators.
For the projection formula moving this tensor
through $Rf_*$ one can use, on an affine chart
of $T$, the left Spencer resolution of $P_g$.
The proof in O2 works with a locally free
coefficient of arbitrary rank, using left actions
instead of right. In target coordinates it is
a finite complex of sums of copies of $D_T$
as left modules, after also choosing tangent
bases. On an affine preimage cover the formula
holds term by term for free modules. Direct sums
commute with the finite chart calculation and with
the filtered resolutions by induced terms, or with
a direct sum of copies of the chart complex before
taking cohomology. This proves the projection
formula for this tensor. All its maps are the
natural maps and so preserve the last right action.
Taking the iterated chart complexes proves the
composition assertion, including restriction to opens.

For a projective $f$, (K32) takes bounded coherent
complexes to bounded coherent complexes. On a term
$I_SE$ it gives
$$
                         (Rf_* E)\otimes D_T,                     \tag{K33}
$$
the tensor over target functions. This follows from
(K32) and the chart calculation with the free
order basis. The cohomology of $Rf_*E$ is coherent
by factoring through projective space and using
D4 over the affine base ring, and $D_T$ is flat
over functions. Resolve as in O1 and use the
spectral sequence by resolution degree. The
vertical chart length is bounded on each chart
of the target, so in each total degree only
finitely many terms enter. Boundedness below
for (K32) follows from the uniform local bound
in O1 and left exactness of push. This also
justifies using bounded above induced resolutions
by truncation.

## F2. A closed embedding

For a smooth closed subspace $i:S\hookrightarrow T$
of codimension $c$, $P_i$ is the quotient of $D_T$
by the right ideal $I D_T$ along $S$, where $I$
is the equation ideal. In coordinates $u,z$ along
and normal to the subspace it is free over the left
$D_S$ on the normal derivatives on the right. This
is normal ordering and (K32). Thus $i_+$ is exact
and is the extension by normal derivative strings,
inverse to taking the kernel of the equations on
modules supported there, as in O3. This does not
require an equivariant action. The calculation on
sections is unchanged for bounded complexes with
supported cohomologies by truncation. In particular
a closed embedding followed by restriction to a
smaller open in the target gives the corresponding
normal derivative calculation on that open.

There is a natural identification
$$
                     \mathcal D_T i_+ N=i_+\mathcal D_S N           \tag{K34}
$$
for bounded coherent complexes. Here and below an
identification of complexes is in the derived category.
Resolve $P_i$ as a right target module by the Koszul
complex of left multiplication by the $z_j$. It
resolves by the order basis over functions. The
dual complex has only degree $c$ with left module
$D_T/D_T I$ and with the top dual wedge of the
equations. As left target and right source module
the result is
$$
 R\mathcal Hom_{D_T^{\rm op}}(P_i,D_T)
        \simeq(\omega_S\otimes P_i\otimes
                    \omega_T^{-1})[-c].                          \tag{K35}
$$
The exterior line is $\det N_{S/T}=\omega_S\otimes
\omega_T^{-1}|_S$. The two tensor factors use the
respective side changes of O1. To check the
operator actions in local volume, a function on
$S$ acts by a lift on the right and a coordinate
derivative acts by right multiplication by its
tangent lift commuting with the $z_j$. This follows
by lifting the left action on the Koszul complex.
It agrees with the two transpositions on the right
of (K35). The generator is the class of $1$ times
the dual wedge. Replacing $z$ by $A z$ changes the
dual wedge by $\det(A|_S)^{-1}$, exactly the ratio
of the two volume changes. For a varying matrix
the derivative of this factor is also forced by
the right commutator. In a tangent lift changed to
hold $Az$ fixed the additional normal field has
linear matrix $-A^{-1}\partial A$ and hence gives
$\operatorname{tr}(A^{-1}\partial A)$ modulo
$D_T I$ by commuting the equations to the right.
Thus the chart identifications glue with the
stated actions. Apply tensor–Hom adjunction in
(K32), verified first on local finite free
source terms of O1. Substituting (K35) and
using $m-c=n$ gives (K34).

For later use there is also a natural residue
identification
$$
                i_+\omega_S\simeq R\Gamma_S(\omega_T)[c] .        \tag{K36}
$$
Here $R\Gamma_S$ denotes the **sheaf** complex of
sections supported in $S$. The alternating
localization complex in $z$ has cohomology only
in degree $c$. It is the direct limit of the
cochain Koszul complexes of $z_j^a$ with the
transition on each exterior coordinate given
by multiplication by its $z_j$. Exactness below
the top follows by regularity of these powers.
The joint kernel in top degree is given by
$$
              \frac{\eta\wedge dz_1\wedge\cdots\wedge dz_c}
                        {z_1\cdots z_c},
$$
with $\eta$ a lifted form of top degree on $S$.
Indeed in the quotients by $(z_j^a)$ the kernel
is the product $\prod z_j^{a-1}$ times the
coefficient modulo the $z_j$, by successive
division. The transition is injective there and
on the quotients by the same regular sequence
calculation. Under a change of equations the
Koszul map at the first power introduces the
inverse determinant in the fraction, canceling
the normal wedge. To see this independently of
the powers, the degree-$c$ map from
$\mathcal Ext^c_{\mathcal O_T}(\mathcal O_S,\omega_T)$
to the supported cohomology is induced by inclusion
of sections killed by $I$ into sections killed by
some power. The powers $(z_j^a)$ are cofinal with
the powers of $I$, so this is just the first
Koszul map above. The tangential action is that of
$\omega_S$ by (K30). The supported module is
therefore the claimed normal extension by the
kernel calculation.

## F3. Projective duality with operators

Let $p:T\times\mathbf P^k\to T$ and abbreviate the
two operator sheaves by $D$ on the product and $D_T$
on $T$. Denote by $W$ the right product module
$D_T\boxtimes\omega_{\mathbf P^k}$, with its commuting
left $D_T$-action. After removing $\omega_T[m]$
the desired identification $\mathcal D_T p_+=
p_+\mathcal D_{T\times\mathbf P^k}$ is the map
$$
 Rp_* R\mathcal Hom_{D^{\rm op}}(N,W)[k]\ \longrightarrow\
             R\mathcal Hom_{D_T^{\rm op}}(p_+N,D_T).              \tag{K37}
$$
For the source formula, $P_p$ in (K32) is $D_T$
with the function module in the projective
variables. Converting the product Hom of (K31)
to a right module and tensoring with $P_p$ keeps
the volume conversion in the $T$ variables and
tensors the left projective action with the
right top forms in the projective variables.
In product coordinates this is
$\omega_{\mathbf P^k}\otimes^L_{D_{\mathbf P^k}}$
on the left projective action, with the $D_T$
operators carried along. One can verify it by
the coordinate Spencer complex, whose derivatives
in these variables transpose with minus signs
under (K30). Move this derived tensor inside Hom
by O1 on its finite free terms. The product operator
ring in the second argument becomes exactly $W$.
This proves the source formula with its remaining
shift $[k]$.

There is a trace $p_+ W[k]\to D_T$. Indeed the
relative complex here is the algebraic de Rham
complex on projective space shifted by $2k$,
with coefficient $D_T$. In degree zero after push
use the coefficient of the top Laurent class on
the projective chart cover. In the affine coordinates
$z_i$ this is the coefficient of
$\prod z_i^{-1}\, dz_1\wedge\cdots\wedge dz_k$.
It vanishes on derivatives, since a derivative
cannot produce exponent $-1$ in its differentiated
variable. It vanishes on chart boundaries by the
top monomial computation of D4. There is no
higher degree and this gives a bimodule trace.
Apply the push functor to evaluation of maps into
$W$ and follow by this trace to define (K37).
Equivalently use relative derived Hom into $W$,
the evaluation pairing after tensor with $P_p$
and cup product of the chart resolutions over
$T$. This construction is natural also for maps
of induced modules involving differentiation.
The pairing uses the differential on $P_p$, so
one is not treating such a map as an
$\mathcal O$-linear map of its generators.

For $N=I_{T\times\mathbf P^k} E$ the comparison is
the ordinary pairing of $Rp_*E$ with
$Rp_*(E^\vee\otimes\omega_{\mathbf P^k})[k]$
followed by the coefficient trace, extended to
operators on $T$. In fact a right-linear map on
$N$ is evaluated on $E\otimes 1$. Its image in the
relative complex for $W$ is the top-form term with
that coefficient, by the last augmentation of
the Spencer resolution. This gives exactly
multiplication and the trace above. This pairing is
perfect. It suffices first to take $E=\mathcal O(j)$.
The chart calculation of D4 leaves the nonnegative
monomials and the all-negative Laurent monomials.
A surviving exponent vector $a$ on one side pairs
only with $(-1-a_i)_i$ on the other and the entry
is one. The corresponding degrees sum to $k$.
The contracting chart homotopies work over the
affine coordinate ring on $T$, proving the derived
duality on a base chart. For a general bundle take
a resolution by sums of line twists over this
chart by clearing denominators. The kernels are
locally free as the preceding surjections are
locally split. Truncating sufficiently far proves
the isomorphism in each fixed degree. In detail
the last kernel moved arbitrarily far to the
left has push in an interval of width at most $k$
moved to the left, and its dual on the smooth base
moves arbitrarily far to the right since the
base has finite local homological dimension by
the diagonal calculation of O1. The same holds
for the pushed dual on the other side. This proves
the pairing claim for induced terms.

Finally use a resolution by these induced terms
for any coherent $N$. The same truncation argument
applies, since the amplitude bounds in O1 and F1
are uniform on the relevant base chart, including
for the last coherent kernel. Cones and truncations
give (K37) on bounded coherent complexes. By
factoring a projective map as a closed embedding
and this projection, F1–F2 give
$$
                        \mathcal D_T f_+\simeq f_+\mathcal D_S.   \tag{K38}
$$
Fix one such factorization when using the comparison.
All constructions restrict to smaller opens in $T$.

## F4. The analytic test under a projective map

For a projective $f$ as in F1 there is a natural
isomorphism
$$
            \mathrm{DR}_T(f_+ N)\ \longrightarrow\
                        R f^{\rm an}_*\mathrm{DR}_S N .           \tag{K39}
$$
Here are details of the comparison, including the
passage from algebraic to analytic sections. There
is a natural map in this direction using restriction
from algebraic opens, the projection formula **map**
pulling the last tensor in (K31) inside the image,
and
$$
 a^{-1}P_f\otimes^L_{(f^{\rm an})^{-1}a^{-1}D_T}
             (f^{\rm an})^{-1}\mathcal O_{T^{\rm an}}
            \longrightarrow \mathcal O_{S^{\rm an}}.
$$
On functions the last map is multiplication after
pullback and on operators it first applies the
operator to the function. The left operator
compatibility is the chain rule. These maps can
be taken on free resolutions followed by the
adjunction to the derived image, so are natural
on complexes of operator modules. On $I_SE$,
(K33) reduces (K39) to
$$
       (Rf_*E)^{\rm an,L}\ \longrightarrow\
                               R f^{\rm an}_* E^{\rm an},         \tag{K40}
$$
where the superscript on the left denotes derived
extension of algebraic functions to analytic ones
after inverse image. It is enough to prove (K40)
for vector bundles. As in F3, use the uniform local
bounds of O1, the upper bound on the algebraic
image by charts, and a finite upper bound on analytic
direct image. For the last bound, the fibres
are compact subsets of a finite-dimensional smooth
manifold. Sheaf cohomology on these spaces is
bounded by the dimension using arbitrarily fine
locally finite covers of bounded order and the
cover resolution argument of T1. For example on
a compact subset restrict open stars of successive
subdivisions in coordinate cubes and combine a
finite chart cover, yielding a uniform finite order
on the chosen relatively compact region. Proper
base change for sheaves gives the same bound
locally for the image. This justifies passage from
induced terms to bounded coherent complexes in (K39).

We prove (K40). For a smooth closed embedding
use coordinate Koszul resolutions as in F2.
The independent equations are still coordinates
analytically by the inverse function theorem.
Their Koszul complex resolves the analytic
extension with no higher terms. The same is true
for the push of a bundle by local trivialization.
We can thus work on $T\times\mathbf P^k$ and resolve
the pushed coherent sheaf by sums of line twists
on an affine chart of $T$. To compute derived
analytic extension, these are locally free
resolutions. No flatness of analytic functions is
needed. Both analytification and push here have
finite amplitude on bounded coherent complexes or
on their analytically extended resolutions. For
the boundedness of derived extension use the
commutative diagonal argument of O1 for the smooth
base and product. Thus it suffices to check the
twists.

Over a small polydisc in $T^{\rm an}$, intersections
of standard projective charts are products of discs,
affine lines and punctured affine lines, with the
twist trivial there. The holomorphic functions on
these products are acyclic. We include the analytic
argument. Resolve by smooth $(0,j)$-forms, which
are fine by partitions of unity. On a smaller disc
one solves $\partial_{\bar z} u=g$ by applying the
Cauchy kernel $1/(\pi z)$ to a cutoff of $g$.
The identity follows by integration by parts off
a circle and taking its limit. It holds smoothly
in the other parameters by differentiating the
translated data under the locally integrable
kernel. For the entire one-coordinate domain
exhaust it by closed concentric discs or annuli
increasing into their successors. Take cutoff
solutions valid on each compact set. Modify the
next solution by subtracting a Taylor or Laurent
polynomial approximating its difference from
the already chosen one on the preceding, slightly
smaller compact set. The difference is holomorphic
in this variable where both solve the equation,
so Cauchy estimates on intermediate circles give
the approximation uniformly with derivatives
of order up to the stage number on an increasing
compact exhaustion in the parameters. Use error
$2^{-j}$ at stage $j$, keeping one compact set
of margin. The modified solutions converge smoothly
on compacts to a solution, preserving holomorphic
dependence in any earlier variables. For a closed
positive-degree form eliminate a chosen $d\bar z$
by this solution on its coefficients and subtract
the full differential of the primitive. The remaining
form has no such factor and is holomorphic in this
variable by closedness. Repeat. The same argument
on small products proves local exactness of the
resolution used above. This gives the acyclicity.

Consequently the analytic image on each such disc
is computed by the same projective chart complex,
now with convergent Laurent series and holomorphic
base coefficients. Split the terms by which of
the homogeneous exponents are negative, counting
the twist in their fixed total. Each subseries is
normally convergent on compact subannuli by the
multiple Cauchy formula. It extends across each
newly allowed zero with nonnegative exponent.
This follows by taking a larger circle for that
variable in the same formula. Thus the contracting
insertion of a nonnegative index in D4 also works
on these subseries, including on changing the
affine chart used to read the homogeneous powers.
Only the finite monomial spaces of F3 remain.
Their coefficients are precisely analytic extension
of the algebraic free base modules. This proves
(K40) on stalks, hence (K39). In particular the
comparison is compatible with the map to an open
restriction, a property we will use to identify
ordinary direct extensions.

## F5. The generically finite summand

Suppose $g:W\to V$ is projective dominant and
generically finite between smooth irreducible spaces
of the same dimension. Then $\omega_V$ is a direct
summand of $g_+\omega_W$ **as an operator complex**.
Embed $W$ over $V$ in $V\times\mathbf P^k$. Its
codimension is $k$. Apply (K36), forget support,
and follow with the top trace of F3, with $\omega_V$
in the base variables. This gives a map
$g_+\omega_W\to\omega_V$.

On a dense open $g$ is finite étale. Indeed make the
separable field generators finite with invertible
discriminant by clearing denominators, and discard
the images of the remaining lower-dimensional
closed subsets by properness. There (K32) is just
the finite push of the canonical right bundle,
since the lifted coordinate derivatives identify
the two tangent bases. The trace just constructed
is nonzero there. After étale splitting, a sheet
is a section in the relative projective space.
On a projective affine chart with coordinates
$z_i$ it has equations $z_i-c_i$. The top-form
fraction of F2 maps to the class of
$\prod_i dz_i/(z_i-c_i)$ in the projective top
cohomology, times the base volume. To see this
use the chart at the section and the $k$ opens
$Z_i-c_i Z_0\ne0$ covering its complement. The
supported Čech fraction maps to just that fraction
on the full intersection, up to the ordering sign.
The coordinates $Z_0,Z_i-c_i Z_0$ form another
homogeneous basis. The top Laurent class is
nonzero in this basis by F3. The trace is an
isomorphism there in top degree and terms
involving $dc_i$ vanish against the base volume.
The calculation may also be done after taking
the residue on a fibre. Étale base change here
commutes with the chart and Spencer calculations
by flatness and the unique lifts of derivatives.

Dualization using (K38) and O2 gives a nonzero map
in the other direction over this open, extending
over $V$ as a map into the complex. Their composite
is nonzero. In fact on the finite étale open the
push, in left convention, is a finite permutation
connection. Trivialize it on a connected finite
étale refinement by ordering the sheets and taking
one connected component. This component is a
torsor for the permutations preserving it, since
the full permutation group is simply transitive
on each ordering fibre and components are disjoint.
The permutations act transitively on the original
sheets by connectedness of the inverse image of
the open in $W$. Maps of the trivial connections
have constant entries, so the only maps to and
from the trivial summand are multiples of summation
and diagonal inclusion by descent. Their nonzero
multiples compose nontrivially in characteristic
zero. Finally the endomorphisms of $\omega_V$ in
degree zero are constant scalars by (K30) and
connectedness. Dividing by the composite gives
the claimed retract on all of $V$. This argument
does not require a choice of sign for the trace.

## F6. A crossing divisor

On a smooth $S$ take a reduced divisor $D$ which
in smooth local coordinates has equation
$z_1\cdots z_b=0$, and put $u:S\setminus D\to S$.
Then $u_+\omega_{S\setminus D}=\omega_S(*D)$
is coherent over operators and
$$
 \begin{split}
 \mathrm{DR}_S\big(\omega_S(*D)\big)
                 &=Ru_*\mathbf C[\dim S],\\
 \mathrm{DR}_S\big(\mathcal D_S(\omega_S(*D))\big)
                 &=u_!\mathbf C[\dim S].                         \tag{K41}
 \end{split}
$$
On the right use the analytic open inclusion.
The equalities are the natural restriction and
extension identifications on the open, with zero
additional boundary data. The same check applies
in étale coordinates since the local resolutions
and their analytifications pull to those charts.

Indeed (K32) for the open is ordinary localization
as the complement is locally principal. In left
convention the generator in one crossing coordinate
is $z^{-1}$, with relation $(z\partial+1)z^{-1}=0$.
The quotient by this relation has independent
terms given by function multiples of the generator
and positive derivatives with coefficients on
$z=0$. Reduce a factor $z$ on a derivative by the
commutator and check independence by highest pole.
For all $b$ variables perform this division
successively, using the ordinary derivative relation
in the remaining variables. Equivalently apply the
one-variable localization and relation successively
on functions already localized in the earlier
variables, where the next coordinate stays regular.
This gives the module with these commuting
relations. More explicitly its filtered free
resolution is the Koszul complex of the relations
acting on the right of free left operators.
Their symbols $z_i\xi_i$ for $i\le b$ and
$\xi_i$ for $i>b$ are a regular sequence, by
division in disjoint variables in the local
coordinates and separation as in D1. In the
localized-function filtration by total extra pole
order the same symbol presentation follows by
taking successive principal parts in each coordinate.
It can be checked degree by degree after completion
by grouping the Laurent monomials according to
their negative exponents. Each degree piece is
finite over functions and a zero quotient after
completion is zero by Nakayama. This verifies
the presentation and resolution. The dual has
the transposed relations $z_i\partial_i$ and the
remaining ordinary derivatives, up to units and
signs, again in degree zero.

For the de Rham test, convert these resolutions
by (K30) and tensor with analytic functions.
In each crossing variable the first complex has
differential $z\partial$ on convergent series,
up to sign, in degrees $-1,0$. Its kernel and
cokernel are the constant term in this variable.
On the open the corresponding de Rham classes
are the horizontal section $1$ and the logarithmic
form $dz/z$. In detail the generator $z^{-1}$
times $dz$ gives the latter in degree zero.
In the relation slot the comparison with the
ordinary resolution on the punctured disc uses
$z\partial+1=\partial z$, giving the former.
Integration round a circle gives $2\pi i$ on
the logarithmic class. Hence restriction to the
punctured disc cochains is an isomorphism.
For the dual complex the differential is
$z\partial+1$, invertible on such germs by
division of the degree-$j$ coefficient by $j+1$.
In noncrossing variables ordinary differentiation
contracts to the constants in degree $-1$.
All divisions and primitives converge on smaller
polydiscs and commute in distinct variables.
This proves the first identification by restriction
to products of punctured discs, and the second
by zero stalks on the divisor and adjunction
for the open inclusion. The case $b=0$ is O2.
