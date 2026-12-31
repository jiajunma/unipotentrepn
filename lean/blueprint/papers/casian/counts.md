# Actual closed cutoffs and weighted counts

[Counting v4, §§2.2 and 5](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=38) · [Corrections C01 and C02](../../../../papers/BMSZ_JEMS_correction.tex#L88) · [#801](https://github.com/jiajunma/unipotentrepn/issues/801) · [Pair cells](tensor.md) · [Closed cutoffs](../joseph/cutoff.md) · [Maximal cell](../joseph/maximal.md)

The inputs to the upper bound and to equality are given
separately. The fixed-degree comparison (6) gives equality
for the specified pair data. It does not follow just by
counting the simples over one primitive ideal.

## N1. Which classes occur

Use $V,H$ of V1 for the full coherent space and the
integral reflection group. For a closed invariant subset
$\mathcal S$ of the nilpotent cone set $V_{\mathcal S}$
equal to the coherent space with all values supported in
the sense of Z1. Thus the complex variety in §4 is
$Z(X)=\mathcal V(\operatorname{gr}\operatorname{Ann}X)$.
By Z1 the class space is the span of the simple classes
with this property. The compact group, components and
any covering kernel remain part of their isomorphism test.

For a basal $b$ let $C$ be its real cell, $D$ the double
cell of C-4.12 and $\sigma_b=\sigma_C=\sigma_D$. Take
$\mathcal O_b$ to be the orbit for the polynomial
Springer type $j_H^W\sigma_D$ of X5. This is the
univalent truncation with the normalization of C-3.26.
At every dominant point $\nu$ where $b(\nu)$ survives,
R2 matches the actual annihilator with that of its
live left cell and X4 identifies the primitive label
as $\sigma_D$. By X5 we have
$$
                     Z(b(\nu))=\overline{\mathcal O_b}.
$$
In particular the same closed set works for all
regular dominant evaluations.

Take one regular dominant point. Evaluation on
$V_{\mathcal S}$ surjects onto the selected block by
Z2 and C-4.1. Since evaluation on $V$ is injective
there, the inverse image of the selected block is
exactly $V_{\mathcal S}$. The basis of simple classes
therefore gives the basis
$$
                 \{b:\mathcal O_b\subseteq\mathcal S\}
                         \quad\text{of }V_{\mathcal S}.        \tag{1}
$$
In particular this controls all other values, including
the nondominant ones. This description selects whole
real cells and is closed under successors, by the
stability of the subspace under continuation. With
$\mathcal S=\overline{\mathcal O_b}$ it proves the
support assertion preceding C-5.1.

## N2. Evaluation with the correct stabilizer

For any $\nu\in\Lambda$ put $P=W_\nu\subseteq H$ by
W1 and $d_E=\dim E^P$. This is the point stabilizer
in the ambient Weyl group. In particular neither the
whole coset stabilizer nor a subgroup fixing a chosen
Cartan datum is to be substituted. Let $e_P$ be its
ordinary average. Apply C-4.1 and Z2 at $\nu$ to
$V_{\mathcal S}$. The map is onto the selected block
and the kernel is $\ker e_P$. This kernel consists
exactly of the span of the differences $x-gx$ with
$g\in P$, since subtracting the average expresses
$x-e_Px$ as an average of these differences. Thus
evaluation gives the claimed isomorphism on
coinvariants. Averaging identifies the coinvariants
with the invariants. Every block in question has
finite simple basis by the pair finiteness calculation.
Taking dimensions proves C-5.1, in particular
$$
  \#\operatorname{Irr}_{\nu,\mathcal S}
       =\sum_{E\in\operatorname{Irr}H}d_E[E:V_{\mathcal S}].
                                                               \tag{2}
$$
For a dominant point V5 identifies the individual
surviving basis elements. The dimension calculation
itself works at the original point. Conjugation to
a dominant representative in $H$ preserves all $d_E$.

## N3. The inequality independent of the family comparison

Let $\mathcal T$ be the set in C-3.31. Thus we take
all the families whose special member has associated
orbit contained in $\mathcal S$. For each double cell
$D$ selected in this way consider the real cutoff of
C-4.10. This cutoff is contained in $V_{\mathcal S}$.
Indeed the highest weight two-sided span of $D$ lies
in the selected highest weight subspace by Z2–Z3,
and R2 matches each corresponding real basis vector
at the regular dominant point. Conversely each basis
element of (1) is in the real cutoff for its own $D$.
Therefore $V_{\mathcal S}$ is the sum of these
finitely many real cutoffs.

By C-4.10 each such cutoff embeds in copies of the
corresponding highest weight two-sided span. By C-3.32
the entire selected highest weight space has only the
right types in $\mathcal T$. The same is true for each
submodule and their sum, the latter being a quotient
of the direct sum. This proves C-5.2 using Casian
without (6). Substituting into (2) gives (5.1) of the
paper. Since $V_{\mathcal S}$ is a subrepresentation
and every $d_E$ is nonnegative, we obtain
$$
       \#\operatorname{Irr}_{\nu,\mathcal S}
                  \le\sum_{E\in\mathcal T} d_E[E:V] .         \tag{3}
$$
This proves the unconditional bound of C-5.3.

## N4. Why no multiplicity is lost

Order the real cells with the selected cells first
and successors before their sources. This is possible
by (1) and finiteness. Indeed collapsing the mutual
reachability classes leaves an acyclic graph, and
no edge goes from a selected to an unselected cell.
The successive initial spans form a filtration by
subrepresentations. The new quotient at $C$ is
$V(C)$. To see this map the reachable span for $C$
onto the quotient. It contains every new coordinate,
and the intersection with the preceding span has
basis the strictly reached coordinates.

Assume first the family assertion of C-4.14. All types
of $V(C)$ lie in the family of $\sigma_C$. Since distinct
families are disjoint by X3, none of the successive
quotients **after** $V_{\mathcal S}$ has a constituent
in $\mathcal T$. Finite group representations over
$\mathbf C$ split by averaging. Consequently
$$
             [E:V_{\mathcal S}]=[E:V]\qquad(E\in\mathcal T).
$$
This proves the asserted implication to equality in
C-5.3. For our pairs the needed family assertion is
V4, proved with (C1)–(C5) independently of any count.
It applies also to cells outside the selected subset.
In particular the implication holds for every linear
or real metaplectic group with no $F_4,E_6,E_7,E_8$
integral factor by C-4.24.

For C-2.1 take $\iota$ the adjoint map to the connected
complex adjoint group. This is permitted by innerness
of the action and the real form modulo the center.
Its analytic weights are exactly the root lattice.
Indeed on the Cartan torus the simple roots give
coordinates, since their joint kernel acts trivially
on the entire Lie algebra and their differentials are
independent. The homomorphism to the product of copies
of $\mathbf C^\times$ is onto by the open image and
connectedness, and has trivial kernel as just shown.
Holomorphic characters are integral powers on each
coordinate by the periods of the exponential. Thus
the coherent representation in C-2.1 is the one in
(3), including its action and its full multiplicities.
This gives both its bound and equality in the stated
range. The argument also handles an empty cutoff, the
zero orbit, tori and the trivial Weyl group.

## N5. The maximal ideal

Take $\mathcal S=Z(U/I_\nu)$ and let $\mathcal A$
be the selected types in Y5. Move $\nu$ to a dominant
representative by $H$ if necessary. For any simple at
that character its annihilator $I$ is primitive by D7
and is contained in the unique maximal ideal $I_\nu$
by Y2. Thus $Z(U/I_\nu)\subseteq Z(U/I)$, with strict
inclusion if $I\ne I_\nu$ by C-3.29. Conversely a
simple killed by $I_\nu$ has this central character
since the central maximal ideal is in $I_\nu$, and
its annihilator is $I_\nu$. This identifies the
selected simple basis exactly with the classes
annihilated by $I_\nu$. In particular no inequality
of dimensions between real subquotients has been
assumed.

Let $\mathcal L_\nu$ be the support in C-3.34.
By Y3–Y5 it is precisely $\{E\in\mathcal A:d_E>0\}$,
and the multiplicity in the twisted $J$-induction
there is $d_E$. Applying (3) to this set gives
the corrected C-5.4
$$
           \#\operatorname{Irr}_{I_\nu}
              \ \le\ \sum_{E\in\mathcal L_\nu}d_E[E:V].       \tag{4}
$$
The same substitution in N4 proves equality under
the family assertion and hence for the pair data
of V4. For the root-lattice coset use the adjoint
map as in N4. This gives C-2.2 with equality in
particular in the stated linear and real metaplectic
range. Conjugating the point transports the stabilizer
and its sign induction, preserving the support and
each weight. For a classical integral group or at
half a dual neutral element F5 makes all the displayed
weights one. In other cases the support test alone
does not remove the weights.

## N6. Individual evaluation

Now take $\nu$ dominant. Set
$$
     x=j_P^H\operatorname{sgn}_P,\qquad
     t=x\otimes\varepsilon,\qquad
     s=\operatorname{sp}(t).
$$
If $b(\nu)$ represents a simple in the maximal cutoff,
then it is nonzero. By C-4.7 this says
$\tau_b\cap W_\nu=\varnothing$. N5 identifies its
annihilator with $I_\nu$. By R2 and X4 the primitive
label is $\sigma_b$, so C-3.35 gives $\sigma_b=s$.
Conversely the condition on $\tau_b$ makes the value
simple by C-4.7. Its primitive label is $\sigma_b$
by the same comparison. If this is $s$, C-3.35 gives
its annihilator as $I_\nu$ and thus membership in
the required cutoff. This proves both directions
of C-5.5 with C02. The test uses $t$ directly only
when it is special.

## N7. The summand used in (7.2)

Suppose a finite central subgroup of $K$ acts trivially
by the adjoint action and on every finite tensor used
for the chosen lattice. On any pair the character
averages give complementary pair projectors. They are
exact since one lifts a vector and applies the same
projector to its lift. They commute with primary
projections and with the tensor operations. Applying
them value by value projects coherent families and
commutes with continuation. The image at any point
is the corresponding summand of the whole block by
C-4.1 and this commutation. At a regular dominant
point each simple belongs to just one character,
so each summand is a coordinate span and selects
whole real cells. The same statements hold with
the cutoff by (1). Consequently the proof of N4
on the successive quotients applies in each summand,
and the isomorphism of N2 restricts there by
equivariance. This proves (4) with equality in that
summand, replacing **both** the simple set and $V$.

For the ten groups of Counting §2.3 the homomorphisms
in (6.1) use the complex matrix groups
$\operatorname{GL}$, $\operatorname{SO}$ and
$\operatorname{Sp}$. The groups with an extra kernel
are the determinant double cover of the unitary group
and the real metaplectic group. On these the map
factors through the projection and every pulled-back
tensor is trivial on the deck group. Its nontrivial
character gives exactly $K'(G)$ of (7.2). All
other groups there use the entire space. In particular
$\operatorname{SO}(p,q)$ keeps every compact component
of $\mathrm S(\mathrm O(p)\times\mathrm O(q))$.
These matrix real forms have inner complex adjoint
action since each maps into the indicated connected
complex group. Their Lie algebras complexify onto
the corresponding matrix Lie algebras by the defining
real or quaternionic involution. The derived analytic
groups have finite center, since centralizing their
complexified Lie algebra inside its semisimple matrix
group gives a finite center. In the linear cases use
the derived determinant-one group for this check.
The finite covers preserve these properties. The
component groups are finite by real algebraicity
and finite covering. This checks the hypotheses of
the pair argument, also for compact members, torus
factors and zero rank.

## N8. The parameter in (7.2)

In the diagonal Cartans of (6.1), the free diagonal
entries give a product of multiplicative groups,
using inverse pairs and the fixed central entry in
odd orthogonal dimension. Hence $Q_\iota=\mathbf Z^n$
because a holomorphic character lifted under the coordinate
exponential has the form $z\mapsto\exp(\ell(z))$ for a
complex linear $\ell$ by differentiation. It descends
exactly when $\ell(2\pi i e_j)$ belongs to $2\pi i\mathbf Z$
for every coordinate. In the unitary double cover and in
the metaplectic group the map to the complex group uses
the matrix projection, with no extra square root.
On a length $l$ of the dual standard module the
neutral string after division by two is
$$
      (l-1)/2,\ (l-3)/2,\ \ldots,\ (1-l)/2 .
$$
This follows by lowering a highest vector of weight
$l-1$. The metaplectic identification by half the trace
pairs two opposite diagonal entries with a factor
$1/2$, hence gives these same free coordinates.
Thus odd rows give integers and even rows strict
half-integers. In the isometry groups take one from
each opposite pair, omitting the one forced zero in
odd orthogonal dimension. The zero coordinates left
after pairing are integral. Changing a permitted sign
does not affect either residue class.

Order the coordinates as in (6.16), with the bad
part first. In $A^{\mathbf R},A^{\mathbf H},A$ good
lengths have the parity of the **original** rank $n$,
in $\widetilde A$ the opposite parity. In
$C,C^*,D,D^*$ good rows are odd, and in $B,\widetilde C$
they are even. In particular for $\widetilde A$ at
odd $n$ the bad part is integral and the good part
strictly half-integral, as in the correction before
(6.16). This verifies membership in the specified
coset without choosing a new type for a very even
orbit. If an orientation determines a negative
coordinate, keep it.

For clarity let $u,v$ count the integral and strictly
half-integral coordinates respectively, and write
$W_m$ for the signed permutation group and $W'_m$
for its even sign subgroup. A difference or sum
coroot is integral exactly within one residue block.
In $B$ the short root has coroot $2e_i$, integral
on both blocks. In the symplectic rows the long root
has coroot $e_i$, integral only on the first residue
class. In even orthogonal type only the pair roots
occur, and in the linear and unitary rows only
differences occur. Generating by these reflections
gives
$$
 \begin{array}{c|c}
 A^{\mathbf R},A^{\mathbf H},A,\widetilde A
       &\mathfrak S_u\times\mathfrak S_v\\
 B     & W_u\times W_v\\
 C,C^*,\widetilde C & W_u\times W'_v\\
 D,D^* & W'_u\times W'_v .
 \end{array}
$$
Indeed the product of a difference and sum reflection
on the same two indices changes both signs. This
generates all even changes, and one single-coordinate
reflection suffices for arbitrary changes in its
block. Empty factors and $W'_1$ are trivial.
In particular the metaplectic row has
$H=W_{n_b}\times W'_{n_g}$ even though its dual
standard module is symplectic. These are the integral
groups. Using the larger coset stabilizer would change
the sign subgroups in several rows.

All these groups are classical. Apply N5 in the
summand of N7 to $\nu=\lambda_{\check{\mathcal O}}$
and use F5. By the definition of the special unipotent
packet the left side is precisely the number of its
simple pairs. We obtain
$$
   \#\operatorname{Unip}_{\check{\mathcal O}}(G)
       =\sum_{E\in\mathcal L_\nu}
           [E:\operatorname{Coh}_\Lambda(K'(G))].              \tag{7.2}
$$
The multiplicities refer to restriction to the indicated
integral group. This supplies the equality used in
C-8.7 for every parity mixture and both orientations,
including the non-relevant case. Deciding when the sum
is zero and identifying the painting sets also require
the separate Cartan and branching calculations of
C-8.3 and C-8.6.
