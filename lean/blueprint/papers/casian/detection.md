# Recovering a pair class from all flag tests

[Proof map](README.md) · [Operators and finite tests](points.md) · [C-4.11](https://github.com/jiajunma/unipotentrepn/issues/740)

## D1. The first nonzero orbit

Use the full $J$ of [F1](flags.md) and the algebra $\mathcal D$ of
[P1](points.md). Work with the subquotients of finite direct sums of
the $M_i(X)$ in P2, allowing different admissible finitely generated
pairs $X$. Use the $J$-stable good filtrations induced by intersection
and image. Their point tests are finite by P2–P5. The ordinary
support of such a module $M$ is closed. In a chart a finite list of
$\mathcal D$-generators vanishes on a common neighbourhood whenever
its germs vanish, and the action restricts there. The support is
$J$-stable.

Take an orbit $O$ open in that support, and first restrict to the
open complement of the rest of the support. There $O$ is closed.
Use coordinates $u_1,\ldots,u_e,z_1,\ldots,z_c$ along and normal to
$O$ at a point $y$, where $c=d-e$. Choose $c$ functions in the orbit
ideal with independent differentials by smoothness and complete them by
$e$ functions to a basis of differentials, shrinking to an open where
the Jacobian minor is invertible. They generate the respective ideals
of $O$ and of $y$ locally. For example in completed local coordinates
the invertible linear term gives the inverse by solving successively
in degree. The quotient by the $z_i$ is then a series ring of dimension
$e$, and the map to the smooth orbit of dimension $e$ has invertible
linear term. The same equations hold in the local ring by separation
of its finite quotients in the maximal-ideal topology. Indeed the
intersection of all powers on a finite module is a finite submodule.
By the Rees calculation in
[G5](../ac/eigenflags.md#g5-elementary-local-algebra-for-the-projection)
this intersection equals its maximal-ideal multiple, hence vanishes
by the local determinant argument.
The dual derivations commute, since their brackets vanish on a basis
of differentials. Use the chart splitting in P1 to lift them.

Each local section of $M$ is killed locally by a power of the orbit
ideal, since localization away from each defining equation is zero.
Put $P=M[\mathcal I_O]$, the subsheaf killed by the first power.
The calculation in P4 iterated in the normal directions gives locally
$$
                   M=\bigoplus_{b\in\mathbf N^c}\partial_z^b P
                   \tag{D1}
$$
as vector spaces of germs. The summands are independent by applying
normal coordinates to the largest multi-indices. Intersect $P$ with
the finite filtration levels. The intersections and their consecutive
quotients are coherent equivariant modules on $O$, hence vector bundles.
Indeed on a dense open of one component reduce a finite presentation
by a maximal nonzero minor over the function field, clearing the
denominators. Translates of this open cover $O$. Thus passage to
point fibres on this increasing union is exact, including injectivity
of each fibre into the next.

On the Koszul complex of $z_1,\ldots,z_c$ only the top homology
survives, by (D1) and the surjectivity of each normal coordinate on
its derivative strings. This homology is $P$ times the top wedge
of the normal equations. The remaining $u_i-u_i(y)$ give just
ordinary evaluation on $P$, since on each vector bundle the
coordinate sequence on the smooth orbit is regular and directed
unions preserve exactness. Regularity can be checked in the series
coordinates above by successive division and separation of each
quotient. Consequently
$$
          \operatorname{Tor}_j(\mathbf C_y,M_y)=0\ (j\ne c),
  \qquad \operatorname{Tor}_c(\mathbf C_y,M_y)
                =P(y)\otimes\det N^*_{O/Y,y}.                 \tag{D2}
$$
The determinant factor is intrinsic because a change of the first
$c$ equations acts by its determinant on the top wedge. By P4 this
is finite dimensional. Hence the ranks of the intersections defining
$P$ stabilize, so $P$ is itself a vector bundle. Formula (D2) covers
both an open orbit of $Y$ and a point orbit.

## D2. Coefficients and equivariance on the orbit

Use a representative over a real Cartan as in F3–F4. The $T$ action
in (D2) is the action on the fibre times the conormal determinant,
by functoriality of the normal Koszul calculation. The action of
$\mathfrak h$ on the test equals the vertical action of
$\mathfrak h_{\rm abs}$ at this flag, using the identification
$\mathfrak h\simeq\mathfrak b_y/\mathfrak n_y$.
Here is the verification, which also fixes the differential shift.
Write the constant operator $H\in\mathfrak h$ in (P1) as
$$
               \sum_i a_i(x)\partial_i + D(x)
$$
with $D(x)$ vertical. The $a_i$ vanish at the origin. Write
$a_i=\sum_j c_{ij}x_j$. Lift the vector field on the Koszul
resolution by sending the $i$th exterior generator to
$\sum_j c_{ij}\epsilon_j(1)$, with $\epsilon_j$ exterior multiplication
by the $j$th generator. Its action together with the first term on $M$ is the
anticommutator with the homotopy
$\sum_{ij} c_{ij}\epsilon_j\partial_i$ on that complex. This follows from
$[\partial_i,x_l]=\delta_{il}$ and contraction against the
coordinates. The difference $D(x)-D(0)$ also acts by zero on
homology since every $x_i$ acts by zero and the vertical operators
commute with the differential. This proves the assertion. In
particular the vertical action on the right of (D2) is read on
$P(y)$ alone. The conormal determinant for $T$ must still be kept.

On $P(y)$ the action of the connected unipotent subgroup of $J_y$
is trivial. For $Z\in\mathfrak k\cap\mathfrak n_y$ the vertical
value is zero. Its vector field vanishes at $y$ and is tangent to
$O$. On $P(y)$ the tangential terms give zero. Each normal term
$a_j\partial_{z_j}$ contributes
$-\partial_{z_j}a_j(y)$ by commuting the factor in the orbit ideal
past the derivative. The sum is minus the trace of the infinitesimal
action on the normal equations, zero for a unipotent group. The
exponential and F4 give the assertion. Thus the finite fibre with
its stabilizer action and commuting diagonal operators is completely
recorded by $T$ and the vertical action. The latter commutes with
$J$ by P1. Filter into generalized diagonal weights, and then by
powers of the corresponding maximal ideals. On a resulting layer
the diagonal acts by scalars and the compact representation splits.
The class in (D2) determines exactly these multiplicities, since
finite-dimensional representations of $T\times\exp\mathfrak a_0$
split on $T$ and have only generalized weights on the vector group.
Undo the same invertible $T$ determinant on every fibre.

For clarity we justify that fibre subspaces and maps used in this
calculation control the modules on the whole orbit. A stabilizer-stable
subspace of $P(y)$ transports uniquely to an equivariant subbundle.
The assignment is regular. Its graph in the relative Grassmannian
is the orbit of the subspace and projects bijectively to $O$. Over
a dense open on a component the inverse is rational and regular.
Indeed a dominant generically one-to-one morphism in characteristic
zero between these smooth orbits has equal dimensions by the orbit
tangent calculation (the stabilizers coincide). Its finite extension
of function fields has degree one. Otherwise a primitive element has
several distinct roots off its discriminant, giving several points
over an open after clearing the denominators of the affine coordinates
in that element and of the element in the coordinates. Restrict to
a dominant component first if necessary. Translating the regular
inverse covers the orbit. The same argument applied to the graph of
a map gives equivariant bundle isomorphisms. These constructions
retain the commuting diagonal operators.

A transported subbundle stable under those operators is also stable
under the tangential derivatives on $P$. In fact the $\mathfrak k$
fields span the tangent space on $O$. Their actions on $P$ are the
differentials of the equivariant action. Subtract the vertical
operators and the scalar normal terms just computed along $O$,
and solve for the tangential derivatives by a nonzero tangent minor.
The same reasoning shows that transported isomorphisms commute with
those derivatives. Now generate by the normal derivatives in (D1).
Products by functions on a normal derivative are obtained by commuting
the function to the right, terminating after the derivative order.
This proves stability under all functions, and the commuting derivative
basis and diagonal operators prove stability under $\mathcal D$.
It also extends an isomorphism uniquely by applying the same normal
derivatives. On overlaps the construction is intrinsic because it is
generation by $\mathcal D$ and agreement on the generating subbundle.
Hence the multiplicities read by (D2) determine the class on the
open neighbourhood, with no additional choice of a local system.

## D3. Removing an orbit from a virtual sum

Suppose a finite complex linear combination of the modules under
consideration has all tests $e_y$ zero at the representatives of F3.
Choose an open orbit in the union of their supports and let $U$
exclude the remaining closed part. Modules missing this orbit already
have smaller support. On $U$ the other modules have the filtrations
of D2. By (D2) their virtual multiplicities at every fibre label are
zero, since the sign and determinant are common to this orbit.

These filtrations lift by taking inverse images of subsheaves under
restriction. More explicitly, take the kernel of the map from the
original module to the direct image of the quotient on $U$. This
is a quasi-coherent submodule, as the direct image for this open
immersion is computed on an affine chart by the equalizer on a finite
principal cover of its intersection with $U$, and this commutes
with localization. It is a coherent $\mathcal D$-submodule by P1,
equivariant by construction, and has the required restriction.
Any initial kernel and final discrepancy are supported in the
remaining closed part. If two lifted factors are isomorphic on $U$,
lift the graph of that isomorphism in their direct sum by the same
construction. Projection to each factor has kernel and cokernel on
the remaining closed part. Thus their classes differ by classes
supported there. This works with complex coefficients by choosing
one lift per occurring label and collecting coefficients. All new
modules remain subquotients of finite direct sums with their induced
filtrations.

Additivity preserves vanishing of all tests for the remaining sum.
Induct on the finite number of orbits, using F3. With empty support
the modules are zero. This proves that vanishing of all tests implies
vanishing of the virtual class in the Grothendieck group of this
subcategory, with the relations of its short exact sequences.


## D4. Returning to the original pair

For $M$ as above put
$$
                        \chi(M)=\sum_j(-1)^j[H^j(Y,M)] .
$$
We check that this expression takes values in the Grothendieck group
of admissible finitely generated pairs. Take the alternating chart
complex on a finite affine cover with affine intersections. For example
use principal projective charts subordinate to F2. On affine opens
the corresponding complex for a principal cover is exact after
augmentation. For each cocycle clear denominators of its finitely
many entries in the extra first index by a common power of the
corresponding covering function. Increase the power to make the
cocycle equations hold before that localization. Sum the lifted entries
against coefficients expressing one by those powers. The alternating
cocycle equations give a primitive, including gluing in degree zero.
The double complex for two covers, refined on intersections by
principal opens, proves independence of the cover. Short exact
sequences give long exact sequences since sections on each affine
intersection are module sections.

On sections of each intersection the constant Lie letters act and
commute with restriction. To obtain the $J$ action on cohomology,
pull back to $J\times Y$, apply equivariance and change the cover by
$(j,y)\mapsto(j,jy)$. On the product cover the cohomology is
$\mathbf C[J]\otimes H^q(Y,M)$ by exactness over the field. This
gives a coaction satisfying the product identity by the same
construction over $J\times J$. Thus every vector has finite translate
span (only finitely many coefficients occur in its coaction).
Differentiation agrees with $\mathfrak k$ on cohomology, since over
the dual numbers a first-order motion preserves each open and the
chart action differentiates to the given operators. The same reasoning
gives covariance for all components.

Filter by the finite sheaves $F_p M$. Each
$\operatorname{gr} H^j(Y,M)$, filtered by images on cohomology,
is a subquotient over $S(\mathfrak g)$ of
$H^j(Y,\operatorname{gr} M)$. Indeed the image of $H^j(Y,F_pM)$
in $H^j(Y,\operatorname{gr}_p M)$ surjects onto the level-$p$
quotient of the cohomology filtration, by exactness at the middle
of the sequence for $F_{p-1}\subset F_p$. The maps respect the
symbol multiplication as $p$ varies. Every cocycle lies in some
level by the finite cover.

The latter graded cohomology is finite over $S(\mathfrak g)$.
View $\operatorname{gr} M$ as a coherent module on the projective
flag variety over that affine ring by P2. Use
[PS1–PS3](../ac/projective-sections.md), including the local module
presentations of [FL4](../ac/flag-lift.md). In detail, clear homogeneous
denominators to extend each local generator after a twist. A further
common power clears the differences on overlaps. This gives a
surjection from a finite sum of projective shifts, with coherent
kernel, and can be repeated for the kernel. For each free shift the
alternating chart complex splits into Laurent monomials. A proper
nonempty set of negative coordinates contracts by inserting an
index outside that set. Only the all-negative and the all-nonnegative
parts contribute, both finite in the prescribed degree. Descending
in cohomological degree in the presentation sequences gives finite
generation for every coherent module. For each single filtration
level use the same argument over $\mathbf C$ to get finite dimension.
It follows by lifting generators downwards that $H^j(Y,M)$ is
finitely generated over $U(\mathfrak g)$.

Finally the graded cohomology is killed by the $\mathfrak k$
symbols and by powers of the invariant polynomials and central
coordinates of P2. For each compact type $\delta$ take its dual
tensored with the finite compact generating span of the graded
module. By the [compact covariant argument before (FT4)](../../src/chapters/written_detector.tex)
the $K$-invariants of the polynomial algebra on $\mathfrak p$ tensored
with this span are finite over the algebra of the indicated invariant
polynomials. The proof uses restriction to a maximal split space,
integrality of the restricted root coordinates and averaging over
the full compact group. It applies here with the same inner adjoint
action and split central coordinates. Taking invariants surjects
onto the desired graded multiplicity space by averaging lifts.
The powers killing it make this space finite dimensional. Summing
multiplicities over the filtration proves admissibility. Thus $\chi$
is defined and additive, with finite length also following from
(FT3) there.

## D5. The global multiplier

Use the finite chart complex on (P2). Its Euler class can be read
after taking chain homology first, since sections on affine
intersections are exact. It can also be read after taking chart
cohomology first. The latter terms are $H^j(Y,\Omega^i_Y)\otimes X$
by the cotangent identification in F2, with the diagonal action.
These terms are admissible finitely generated pairs by finite
tensor adjunction for compact types and the word rule for moving
a Lie letter off the finite factor. Both readings therefore give
$$
 \sum_i(-1)^i\chi(M_i(X)) =
 \left(\sum_{i,j}(-1)^{i+j}[H^j(Y,\Omega_Y^i)]\right)[X].       \tag{D3}
$$
For the category of the intermediate pages, the calculation of D4
over the group and the dual numbers applies also to the filtered
complex. Hence the finite pages and their subquotients have the
stated pair actions. The two filtrations on total cohomology have
finite length and their associated graded classes agree by
intersection refinement. In particular there is no need to assign
a trace to an infinite-dimensional chain group.

The parenthesis is a virtual finite representation of $L$. Restrict
to the diagonal torus and replace the zero differential between
the forms by contraction with the vector field of a regular diagonal
element. This is torus-equivariant, so preserves the alternating
sum in the torus group. The zeros are precisely the Borels through
that Cartan. Indeed a regular semisimple element in a Borel is
conjugate by its unipotent group into the diagonal by the height
elimination of F2 (its diagonal is regular, by the adjoint spectrum).
Its Cartan centralizer therefore lies in that Borel. The Borels
through a fixed Cartan are the positive systems, a finite nonempty
set of size $|W|$ by F2. At each such point the opposite-root chart
makes the field diagonal linear with all coefficients nonzero on
the coordinate axes. The Koszul complex of contraction therefore
resolves a single reduced point there. Elsewhere a nonzero field
coordinate gives a contraction of the complex. The finite union
of these point sheaves has cohomology just the functions on the
points in degree zero, with trivial torus action. This proves that
the restricted Euler class is $|W|$ trivial copies.

Restriction of finite $L$-classes to this torus is injective. A
simple has a maximal weight, generates from a highest vector and
is the unique simple head of the corresponding Verma module.
A Lie submodule is $L$-stable by connectedness, and a Lie map
intertwines the connected group. Reading a maximal highest weight
therefore separates any finite sum of simple characters. Thus
(D3) equals $|W|[X]$, also with the full $K$ action through the
specified map on the finite factor. For the empty root system this
multiplier is one.

Combining (P3), D3 and (D3) now shows that the alternating nilradical
homologies at the flag representatives of F3 jointly separate
admissible finitely generated pair classes. The coefficient field
in Counting is $\mathbf C$, so the positive integer is invertible.
