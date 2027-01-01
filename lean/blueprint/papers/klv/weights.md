# The weights used in the orbit calculation

[Counting v4, C-6.14](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=48) · [#758](https://github.com/jiajunma/unipotentrepn/issues/758) · [Cohomology tests](sheaves.md)

The weight construction follows Deligne's
[Théorie de Hodge II](https://www.numdam.org/articles/10.1007/BF02684692/)
and [III](https://www.numdam.org/item/10.1007/BF02685881.pdf#page=11).
We use ordinary cohomology, with the weight filtration on compact
cohomology and its dual on locally finite homology. Here are
proofs of the parts of classical Hodge theory and descent needed
for this construction. All forms on smooth varieties in this
section are smooth differential forms in the classical topology.
We write $(r)$ for tensor with a line of type $(-r,-r)$.
Thus the degree-two class of a projective line has twist $(-1)$.
We work over the rationals, complexifying for types and for
finite-group projections.

## H1. Harmonic representatives

On a compact oriented Riemannian manifold the integration map
on top forms sends the compact class in an oriented ball to
its ordinary integral. Indeed the smooth form complex resolves
the constant sheaf by the radial homotopy
$\int_0^1\iota_{\partial_t} H^*(-)\,dt$ for $H(t,x)=tx$,
and its terms are soft by cutoff. Integration of an exact
compact form is zero by a partition of unity and the
one-variable fundamental theorem. Products of interval bumps
of integral one give the oriented generator by T1. This also
identifies wedge product with cup product, by multiplication
of the resolutions extending scalar multiplication.

Use the metric adjoint $d^*$ obtained by integration by parts,
and $\Delta=dd^*+d^*d$. Every cohomology class has a unique
representative in $\ker\Delta$. We give the analytic argument
to specify the regularity and the use of compactness.
Write $H^j$ in this paragraph for the completion in the norms
of derivatives through order $j$ in finitely many relatively
compact charts with cutoffs. Different choices give equivalent
norms by the product rule. The form
$$
 b(u,u)=\|du\|^2+\|d^*u\|^2
$$
satisfies $b(u,u)+C\|u\|^2\ge c\|u\|_{H^1}^2$ for $c>0$.
For a covector $\xi$, exterior multiplication and contraction
anticommute to $|\xi|^2$. The principal part of $\Delta$
is therefore $-g^{ij}\partial_i\partial_j$ times the identity.
Integrate once by parts for compact chart support. The principal
energy dominates the squared first derivatives. The lower
terms are bounded by $\epsilon\|\nabla u\|^2+C_\epsilon\|u\|^2$.
Use cutoffs whose squares sum to one and absorb their derivative
terms. The inclusion $H^1\to L^2$ is compact. Extend each
cutoff term by zero into a periodic box. Its squared Fourier
tail beyond radius $R$ is bounded by $C R^{-2}$ times its
squared $H^1$ norm. Orthogonality gives this estimate and
the product Fejér means approximate continuous periodic
functions uniformly by integrating the positive kernels of
total mass one whose mass outside every fixed neighborhood
tends to zero. This proves completeness of the Fourier test.

The weak kernel in $H^1$ of $b$ is finite dimensional since
its $L^2$ unit ball is relatively compact by the estimate.
On the $L^2$ orthogonal complement of that kernel $b$ alone
is coercive. Otherwise take vectors of $H^1$ norm one with
$b$ tending to zero. Select an $L^2$ convergent subsequence.
Cauchy–Schwarz for $b$ and the estimate give convergence in
$H^1$, with limit in the kernel and its complement. For $f$
orthogonal to the kernel this gives a weak solution of
$\Delta u=f$ by minimizing $b(u,u)-2\operatorname{Re}(f,u)$
on that complement. A minimizing sequence is Cauchy by the
parallelogram identity. Varying the limit gives the weak
equation on the whole space.

For smooth $f$ the weak solution is smooth. Here are details
for the interior estimate. In divergence form the leading
term of the weak equation is
$\int (A^{ij}\partial_j u,\partial_i v)$ with uniformly
positive coefficient on first derivatives, including the
metric density. Integrate lower terms involving derivatives
of $v$ once so that the new right side $F$ is in $L^2$.
For a coordinate difference quotient $D_h$ and an inner
cutoff $\chi$ use $v=-D_{-h}(\chi^2 D_h u)$ for sufficiently
small $h$. This is an allowed $H^1$ test for fixed $h$ by
approximation. Move the outer difference onto the coefficient
and derivative. The term with the translated coefficient
dominates $c\|\chi\nabla D_h u\|^2$. All other leading terms
have either $D_h A$ times $\nabla u$ or a derivative of the
cutoff. Together they are bounded by
$C\|u\|_{H^1}(\|\chi\nabla D_h u\|+\|u\|_{H^1})$ on the
larger chart. The right side has the same bound with first
factor $C\|F\|$, using $\|D_h z\|\le\|\partial z\|$
from the interval integral. Absorb to bound the inner second
derivatives uniformly as difference quotients. Testing against
smooth functions and duality of $L^2$ gives the weak derivatives.
After $u\in H^{m+1}$ one applies this estimate to derivatives
of order $m$, since commuting past the operator leaves at
most $m+1$ derivatives of $u$ with smooth coefficients.
Nested inner charts prove all the local estimates. The
periodic box calculation and Cauchy–Schwarz give uniform
convergence of derivatives of any fixed order once more than
half the real dimension of extra derivatives are available.

This argument applies also to the weak kernel. For a closed
form write it as its kernel projection plus $dd^*u+d^*du$
using the solved equation. The last term is closed and
orthogonal to every closed form, hence zero. An exact form
in the kernel is likewise zero. This proves the assertion.

## H2. The projective signs

On a smooth projective $n$-fold choose the metric of a
projective embedding. Its real form $\omega$ is locally
$(i/2\pi)\partial\bar\partial\log\sum |Z_j|^2$ in a
holomorphic lift. Positivity on the chart follows by strict
Cauchy–Schwarz transverse to the radial line. The changes
of local primitives are the argument differentials of the
line transitions divided by $2\pi$, so the class is the
hyperplane class of T5. Write $L$ for wedge by $\omega$
and $\Lambda$ for its metric adjoint. In a unitary frame
the two act on each real coordinate plane by adjoining its
area form and removing it, respectively, killing the single
letters there. Thus $[\Lambda,L]$ on $k$-forms is $n-k$.

The adjoint identities in these conventions are
$$
 [\Lambda,\partial]=i\bar\partial^*,\qquad
 [\Lambda,\bar\partial]=-i\partial^*.
$$
Indeed at any point choose holomorphic coordinates with
metric the identity to first order. After a linear change
the first derivatives $\partial_j g_{k\bar l}$ are symmetric
in $j,k$ by closedness of $\omega$. A quadratic coordinate
change with those second derivatives cancels them and their
conjugates. In real orthonormal pairs $x,y$ the commutator
of contraction by the area with wedge by $dx+i\,dy$ is
$\iota_y-i\iota_x$. Multiply by
$(\partial_x-i\partial_y)/2$ and take the conjugate for
the second identity. All other planes commute. Hence
$\Delta=2\Delta_\partial=2\Delta_{\bar\partial}$ by
$\partial^2=\bar\partial^2=0$ and anticommutation.
The mixed anticommutators with the opposite adjoint vanish
by the same identities. Closedness gives commutation of
$L$ with both differentials, and the adjoint identities give
$[\Delta,L]=[\Delta,\Lambda]=0$. Harmonic forms therefore
split into types $(p,q)$ with conjugation interchanging the
indices. The decomposition respects holomorphic pullbacks
and products, since projection to harmonic representatives
preserves type. The type filtration $F^a$ is computed by
forms of holomorphic degree at least $a$. Every class of
that type has such a representative, and a closed form in
that filtration has harmonic projection in it. If it is exact
there is a primitive in the same filtration. In fact the
homotopy for $d$ on closed forms of zero harmonic projection
can be taken as $2\bar\partial^*G$, with $G$ inverse to
$\Delta$ off the kernel and zero there. Its anticommutator
with $d$ is the complementary projection by H1 and the
mixed identities.

For primitive harmonic $u$ of degree $k$ with $\Lambda u=0$
one has
$$
 \Lambda L^j u=j(n-k-j+1)L^{j-1}u .
$$
This follows by commuting one letter at a time. By adjointness
these strings stop exactly after $n-k$ applications and
there are no primitives above the middle. Splitting off
the strings, or taking the orthogonal complement of the image
of $L$ in each degree, proves $L^{n-k}:H^k\to H^{2n-k}$
is an isomorphism for $k\le n$ and identifies the primitive
space there with the kernel of $L^{n-k+1}$.

The positive form on the primitive part of type $(p,q)$ is
$$
 (-1)^{k(k-1)/2}i^{p-q}
       \int u\wedge\overline u\wedge\omega^{n-k}.
 \tag{K1}
$$
Here is the exterior calculation. Fix the planes contributing
one letter and its type on each, with $a$ letters of type
$(1,0)$ and $b$ of type $(0,1)$. The remaining $N=n-a-b$
planes contribute a square-free monomial in their area forms
of degree $r=(k-a-b)/2$. Write its coefficient as $c_S$ on
an $r$-subset. Primitivity gives
$\sum_{S\supset T}c_S=0$ for $|T|<r$, by applying powers of
$\Lambda$. For an $(N-r)$-subset $U$, inclusion and exclusion
on its complement gives
$\sum_{S\subset U} c_S=(-1)^r c_{U^c}$. Thus area complement
on this part is $(-1)^r L^{N-2r}/(N-2r)!$.
On single letters star gives $-i$ on $dx+i\,dy$ and $i$ on
its conjugate, with the permutation sign
$(-1)^{(a+b)(a+b-1)/2}$ for all their partners. Combining
these signs in $u\wedge *\overline u$ gives (K1) divided
by $(n-k)!$. The result is a squared norm. In particular
the primitive pairings are nondegenerate on every subspace
defined over the reals and decomposed by types. Taking the
direct sum of the primitive pairings over strings with the
corresponding degree signs gives a polarization on each
whole cohomology group preserved by any transport preserving
cup product, orientation and the ample class.

## H3. Two filtered linear algebra rules

On a finite dimensional rational vector space $V$ use a finite
increasing filtration $W$ and on its complexification a finite
decreasing one $F$. They give a mixed Hodge structure if
$\operatorname{gr}^W_m$ is a direct sum of types $(p,q)$,
$p+q=m$, with $F$ given by the first index and conjugation
exchanging the indices. There is a canonical complex splitting
with summands
$$
 I^{p,q}=F^p\cap W_m\cap
 \left((\overline F^q\cap W_m)
       +\sum_{j\ge1}(\overline F^{q-j}\cap W_{m-j-1})\right),
 \qquad m=p+q .
$$
In fact it lifts the type $(p,q)$ isomorphically. Lift a class
of that type separately in $F^p$ and in $\overline F^q$.
Correct their difference down weight by weight. On weight
$m-k$ for $k\ge1$ the two complementary subspaces are $F^p$
and $\overline F^{q-k+1}$, since the indices sum to one
more than the weight. Lift their pieces within $W_{m-k}$
and continue. For uniqueness take the highest surviving
weight of a difference. In the expression in parentheses
its component at that weight belongs to the second subspace.
Indeed terms available by that level all have at least this
conjugate index and lower terms do not contribute. The
intersection is zero. This also proves the splitting of
both $W$ and $F$ by the indicated indices.

The formula is functorial. It respects tensor products since
on multiplying the parenthesized expressions any deficit
$j>0$ of conjugate index has a weight drop at least $j+1$.
Duality follows by the evaluation pairing, or by taking
annihilators with opposite indices. Maps preserving the
rational structures and both filtrations are therefore strict,
meaning the image of each filtration level is the corresponding
level of the image. Kernels, images and quotients inherit
the structures, by taking the indicated complex summands.
We use in particular the resulting multiplicative weight
splitting over $\mathbf C$. Images of complex idempotents
commuting with this splitting have their weight grading even
when one character is not defined over $\mathbf Q$.

The second rule concerns a first-quadrant double complex in
columns $a$ with a rational model, a complex model identified
after scalar extension in cohomology by columnwise comparison,
and a type filtration on the latter. Suppose column cohomology
in degree $b$ is pure of weight $b$, with filtered cohomology
injecting in the unfiltered one and giving the type filtration.
Assume the horizontal maps are rational on cohomology and
respect the filtration. The column spectral sequence has
$E_1^{a,b}$ these groups and $E_2^{a,b}$ pure of weight $b$
by the first rule. The filtered versions still inject there
and compute induced filtrations by strictness of $d_1$.
For $r\ge2$ the differential has target weight $b-r+1$.
It vanishes since it is rational and preserves $F$, hence
also its conjugate. Indeed the image of a type $(p,q)$
would have both indices at least $p,q$. Injectivity then
gives the same vanishing on every filtered version, proving
the assertion page by page. Thus in total degree $n$ the
filtration $W_m$ by images from columns $a\ge n-m$ and the
filtration by $F$ give a mixed Hodge structure. To see the
induced $F$ on each graded term, the filtered comparison
on the last page is injective. Descending in the finite
column filtration in this degree gives injectivity and
strictness of the filtered cohomology inclusion with
respect to columns. In particular column and filtered
morphisms induce morphisms of these structures.

## H4. Proper descent with projective terms

For a projective variety $Y$ choose a smooth projective
surjection onto it as in G4. At the next level choose one
onto the fibre square and continue by taking at stage $a$
one onto the projective space of all compatible boundaries
of $a$-simplices, with their common value in $Y$. Here
“projective space of boundaries” means the closed subvariety
of a product given by the face equalities. Use just the face
maps, with no degeneracy maps. The construction allows compatible
choices for a map between targets. At each stage of the
source pull back the chosen target cover along the map from
the space of boundaries and dominate that pullback. Two
choices have a common refinement by taking both pullbacks
before dominating. The same rule works on finite diagrams
ordered with all arrows going to earlier terms, using a
single compatible boundary at each stage. For a chain or
a pair of parallel maps out of one object it is enough to
use the construction for its individual outgoing arrows,
letting composites be composites.

We justify that the total cochains of these spaces, with
alternating face pullback, compute ordinary cohomology of
$Y$. First take the diagram of all iterated fibre products
of a single proper surjection. Push the cochains to the base
as derived sheaves. By T1 at a stalk this is the augmented
diagram of powers of a nonempty compact fibre. Inserting
a fixed point contracts its alternating cohomology rows.
This proves descent in this case by the first-quadrant
spectral sequence.

Here are details of the passage to successive covers. Use the
site of projective varieties with single proper surjections as
covers. They compose and are stable by pullback. Work on a
small skeleton and use rational vector sheaves. Sheafification
is exact, as the kernel and the lifting of a cokernel section
are local tests on a common refinement. Concretely take matching
sections modulo equality on a refinement, then repeat once.
The first operation makes equality local, the second gives
gluing by composing the covers. Free sheaves on representables
have Hom into a sheaf given by evaluation. Their augmented
alternating chain complex for our diagram is exact. A finite
cycle over a test variety can locally be represented by
actual simplices and face identities. Cone the finite list
of their faces to a common new vertex over the augmentation,
lifting each new boundary in increasing dimension after a
further cover. Give the same lift to repeated faces and take
a common refinement for the finite list. The alternating
boundary of this cone contracts the cycle. In degree zero
one uses the augmentation, with the same construction.

For clarity, this site has enough injectives. To enlarge a
sheaf, adjoin extensions of every map from a subobject of
a free representable along its inclusion, by the pushout
of the sum of all such inclusions. The original sheaf embeds
because that sum is monic. Iterate through a regular cardinal
larger than the number of all sections and arrows in those
fixed generators on the skeleton, taking colimits at limits.
A map from any of their subobjects into the last union
factors through an earlier stage. Indeed there are fewer
sections and compatibility equations than the cofinality,
and the filtered union at that cofinality is a sheaf by the
matching equalizers. The extension property implies injectivity
by a maximal partial extension. If its domain is proper,
adjoin the image of a free generator mapping outside the
domain, first extending on the inverse image of the domain.
The maps agree on that overlap. At a chain take its union
and sheafify. This proves the assertion.

Take the presheaf complex of topological cochains, for example
the functorial stalk resolution of T1 with its natural pullback
on germs. Sheafify on this site and take a bounded-below
injective resolution. Each injective term satisfies the
alternating descent calculation just proved, by exactness
of Hom into it. The comparison from the original cochains
to evaluated injectives is an objectwise quasi-isomorphism.
Indeed its cone already satisfies descent for the iterated
fibre products of a single cover by the first calculation.
Every class in the cone is locally zero since sheafification
is exact. Induct from the lowest possible degree. When lower
cohomology vanishes everywhere, the edge map in the single
cover calculation injects cohomology in this degree into
that of the first cover. Taking one killing the given class
proves its vanishing. This verifies the comparison and hence
descent for the indicated projective diagrams.

In place of the stalk resolution on smooth terms one may
use forms by H1. Apply the functorial stalk resolution also
to the form complexes to get a comparison in both directions,
by pullback and the two cohomology calculations. Ordinary
cochains over the rationals extend to the complex cohomology
here. On smooth projective manifolds this follows, for
instance, from finite covers by sufficiently small convex
metric balls, whose nonempty intersections contract by
unique short geodesics. Such balls exist uniformly by the
inverse function theorem for the geodesic equation and the
positive Hessian of squared distance near the diagonal.
For all projective targets it now follows by the descent
just proved in each field. Only finitely many levels affect
a given degree and its differentials.

## H5. Weights, supports and products

Apply H3 to the forms of H4, using H1 and H2. This gives
functorial mixed structures on projective cohomology, pure
of weight $n$ in degree $n$ in the smooth case, and of
weights at most $n$ in that degree in general. Independence
follows by a common refinement. The comparison maps preserve
both filtrations and are isomorphisms by descent and H3.

For a closed subset $B\subset X$ of a projective variety
use the cone of restriction shifted by $[-1]$, putting the
columns for $B$ one column **later** than their original
indices. Use a compatible diagram of covers. The same
column proof applies. It gives weights at most $n$ on
$H_c^n(X\setminus B)$ and the restriction, extension by zero
and connecting maps of the pair are morphisms. For the
connecting map, a column of index $a$ is sent to index
$a+1$ in degree one higher. Thus its weight is unchanged.
The other two assertions follow by the projection to $X$
and ordinary restriction. For three nested closed supports
use the three pair complexes. The cone of the map from the
outer pair to the smaller pair on the two boundaries cancels
two identical copies of the innermost complex, giving the
remaining pair with its indicated shift. The projection
and cancellation use only the identity and horizontal
restriction. Equivalently use the short exact sequence
of relative complexes after replacing a restriction by its
mapping cylinder, with the duplicated terms in adjoining
columns. This checks the exact compact sequence for a
closed subset of any quasi-projective open and its complement,
including the map of extension by zero.

For these functoriality statements one may choose the covers
of $B$ with the relative surjection property over the covers
of $X$. A specified boundary and a compatible simplex over
$X$ lift simultaneously, since at every stage one dominates
the product of the source matching space with the target
term over the target matching space. In a square of pairs
choose the two covers over the final ambient space this way.
At the last corner first choose the common ambient simplex,
then lift on both sides over it. This is again a proper
surjective matching problem. The same procedure allows a
common refinement for a pair of such diagrams, and for a
nested triple take successive relative covers. Thus the
cone maps agree with the canonical topological maps by the
augmentations. For different compactifications of one open
use the closure of its graph in the product. For a proper
map of opens use the same graph construction over the
compactified target. There are no extra points above the
target open, by properness of the graph there. This proves
functoriality for proper pullback on compact cohomology.

The exterior product is a morphism of mixed structures.
On projective varieties take the levelwise product of the
two diagrams. Its matching maps are surjective by the
factorwise property. Send columns $a,b$ to column $a+b$ by
pulling to the front $a$-face and the back $b$-face, then
wedging, with the sign from passing the form degree of the
first factor through $b$ horizontal degrees. The two terms
at the shared vertex cancel in the alternating differential,
leaving the product rule. This respects $F$ and the sum
of columns and agrees with ordinary product by augmentation.
For pairs use the same calculation with the two boundary
faces and their intersection in extra columns $1,1,2$.
Their augmented complex computes the union by the exact
sequence of the two closed sets, checked on stalks. To
compare to the single cone model, take a common relative
refinement over a cover of the union. Restriction to its two
pieces and the alternating complex of their intersection
is the same calculation as the nested pair argument. This
proves the assertion, and T1 and H3 give the tensor product
identification.

Write $H_i^{\rm BM}(Z)=H_c^i(Z)^\vee$. It has weights at least
$-i$. Proper push, open restriction and the connecting maps
on these groups are morphisms by duality. For a smooth $n$-fold
use
$$
 H^k(Z)=H_{2n-k}^{\rm BM}(Z)(-n)
 \tag{K2}
$$
by oriented duality. The fundamental class has type
$(-n,-n)$. Indeed on a smooth connected open the top compact
cohomology is an orientation line. For a smooth projective
compactification this follows from the boundary sequence,
since a space of dimension less than $n$ has zero compact
cohomology in degrees $\ge 2n-1$ by the smooth stratum
filtration and T1. In general pull back to the open of a
smooth projective alteration and dualize its proper push
of fundamental classes, which multiplies by the nonzero
degree. The same construction yields the oriented class
of an irreducible variety by restriction to a dense smooth
open. Formula (K2) on smooth projective varieties agrees
with H2 by the product trace pairing. In general the weights
on $H^k$ of a smooth variety are at least $k$.

## H6. Intersection with a smooth diagonal

For a rank $c$ algebraic vector bundle $E$ on $Z$, integration
along the fibres gives
$$
 H_c^j(E)=H_c^{j-2c}(Z)(-c)
$$
with the subscript on cohomology denoting compact supports.
To verify the weights, on $\mathbf P(E\oplus1)$ pull back
compact cohomology of the base and cup with powers through
$c$ of the hyperplane class. These operations give morphisms
with the indicated twists. In fact any line bundle on a
quasi-projective variety is a difference of pullbacks of
hyperplane lines. A sufficiently high twist by the embedding
is generated by finitely many sections, using denominators
on principal patches, after extension of a coherent sheaf
of generators to a projective closure. For this extension
one may take the subsheaf generated in the direct image
by finitely many local generators multiplied by powers
of their patch equations and extended after twisting.
The graph into projective space is proper over the original
space. Pullback along it of the external product with a
hyperplane power is therefore a compact cohomology morphism.
Use additivity from T5. The projective bundle calculation
is an isomorphism by the relative cup map, which on stalks
is the projective space basis in T5. Restriction to
$\mathbf P(E)$ is surjective with the first $c$ summands
mapping isomorphically onto the target. Thus the kernel
identifies by its last coefficient with the required group.
Integration is that coefficient, as on each fibre the last
power has integral one. This proves the formula, including
$c=0$.

For a smooth closed inclusion $A\hookrightarrow M$ of
codimension $c$ between smooth varieties and any algebraic
$Z\to M$, put $Z_A=Z\times_M A$. The map on locally finite
homology given by intersecting with the pulled back relative
Thom class is a morphism
$$
 H_i^{\rm BM}(Z)\longrightarrow H_{i-2c}^{\rm BM}(Z_A)(c).
 \tag{K3}
$$
We include the construction on singular $Z$. On
$M\times\mathbf A^1$ adjoin the functions $I_A/t$, where
$t$ is the last coordinate. This is the open chart of the
blowup in which the pulled back ideal is generated by $t$.
Near $A$ use coordinates normal to $A$. They become $t$
times new coordinates. At zero this gives the normal bundle
with its linear transition functions. Off zero keep the
original product. Pull this whole family back along $Z\to M$,
retaining the full special fibre $N_{A/M}|_{Z_A}$. Apply
the open and closed boundary map to the exterior product of
the given class with the locally finite ray class in
$\mathbf C^\times$ oriented to have boundary $+1$ at zero.
This ray has weight zero and type $(0,0)$, since boundary
identifies $H_1^{\rm BM}(\mathbf C^\times)$ with the point
by the affine-line calculation. The boundary gives a class
in degree $i$ on the pulled back normal bundle. Use the dual
of the vector bundle formula to obtain (K3).

This is the asserted topological operation. Use the Thom class
of $A\times\mathbf A^1$ in the smooth deformation before
base change. It is the relative oriented disc class in the
new normal coordinates, agreeing off zero with the old
one since complex scaling preserves orientation. Pull it
back and cap. The connecting map commutes with this cap
product since it is a closed cochain of even degree with
the specified supports. At zero capping with it is the
inverse vector bundle isomorphism. On the support
$Z_A\times\mathbf A^1$ boundary just removes the ray.
These assertions also follow on compact cochains by the
relative product and the tensor triangle of T1, with the
oriented disc class characterized by integration one.
Thus (K3) holds without transversality. In particular it
applies to the diagonal of a smooth variety, and to graphs
in products with a smooth factor.

## H7. A restriction identity

For a projective $F$ mapped to a smooth $U$, ordinary
restriction $H^k(U)\to H^k(F)$ preserves these structures.
Indeed pair against $H_k^{\rm BM}(F)$. Represent the input
by (K2), take the exterior product and use (K3) for the
diagonal of $U$ with $F\times U\to U\times U$. Push the
result on $F$ to a point. The twists cancel. This is exactly
evaluation on the restricted class by the defining property
of the diagonal Thom class. For example in the relative
product one first integrates in the second smooth variable
against its oriented disc, which is the identity on the
first variable by T1. This proves the assertion by duality.

If $U$ is open in smooth projective $X$, then
$$
 \operatorname{im}(H^k(X)\to H^k(F))
      =\operatorname{im}(H^k(U)\to H^k(F)).
 \tag{K4}
$$
Take $X$ of dimension $n$ componentwise. The complement
sequence on locally finite homology, twisted by $(-n)$,
and (K2) identify $H^k(X)\to H^k(U)$ with restriction.
Its cokernel is a subspace of
$H_{2n-k-1}^{\rm BM}(X\setminus U)(-n)$, of weights at
least $k+1$. The target of restriction to $F$ has weights
at most $k$. Strictness in H3 proves (K4). Moreover any
part of $H^k(F)$ obtained by restriction from $X$ is pure
of weight $k$, and its kernel in $H^k(X)$ is a Hodge
substructure. This last assertion will also be used after
general cuts of the projective source.
