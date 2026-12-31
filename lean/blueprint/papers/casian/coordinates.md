# The number of flag coordinates

[Counting v4, 4.2–4.5](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=29) · [#735](https://github.com/jiajunma/unipotentrepn/issues/735) · [Real flags](flags.md) · [Point tests](points.md) · [Euler classes](detection.md)

We prove the lower bound for Theorem 4.5 on the original pairs.
We only need sections at a regular antidominant weight. We give
the exact localization argument at that weight, with the sign of
the twist fixed by an action on point distributions. This is the
abelian Beilinson–Bernstein method. In particular there is no
assumption about a list of irreducible representations of a real
group.

## L1. The labels at a flag

Keep the conventions of F1–F4. A flag $y$ above a stable real
Cartan specifies the map $\xi$ from the abstract weight space
taking the fixed positive system to the roots of its Borel and
using the canonical map on the center. Two such choices of
$(H,\xi)$ are conjugate by $G$ exactly when the flags are
conjugate by $J$. Indeed a real conjugator can be replaced by
a compact one by F3. For the converse, after transporting the
first Cartan, the two stable Cartans in the same Borel are
related by a unique element of its unipotent radical. This follows
by eliminating the positive coefficients of a regular element
in order of height. They both lie in the intersection with the
transformed Borel. In the root decomposition at one of the Cartans
the elimination uses only the common positive roots, so the
unipotent element belongs to both radicals. Uniqueness then makes
it fixed by $\theta$. It lifts to $J$ by F4. The resulting
conjugator of Cartans can be replaced by its compact part as in
[C1](README.md), preserving the whole map on the Cartan and hence
the Borel. The residual action fixing $H,\xi$ is inner on $H$.

Fix $q\in\Lambda$ and put $t=q+\rho$ in abstract coordinates.
At $y$ use irreducible representations $\sigma$ of $T=H\cap K$
with differential $\xi t|_{\mathfrak t}$. Define a character $p_y$
of **all** of $T$, in additive notation, as follows.

* Add each compact imaginary positive root.
* For each distinct complex pair $\{\beta,\theta\beta\}$ with
  both roots positive add one of their restrictions to $T$.

On $T$ the two restrictions agree, since the adjoint action
commutes with $\theta$. Thus the character is intrinsic. On
$\mathfrak t$ its differential is $\xi\rho-\delta(\xi)$.
Indeed real roots vanish there, complex pairs with mixed signs
cancel in the half sum, and (4.2) gives the contribution from
the imaginary roots. No half character on the components is used.

The class $\Gamma_q$ is recovered by taking $\sigma\otimes(-p_y)$
on $T$ and exponentiating $\xi q+\delta(\xi)$ on the split part.
F4 gives the direct product, so this is a bijection with the
irreducible $H$-types of the prescribed differential. Extend by
$\Gamma_{q+\beta}=\Gamma_q\otimes\xi\beta$ using $\iota$. These
are exactly the parameters over this orbit in (4.3), in both
directions. The set is finite since the identity component has
fixed scalar action and finite index. For instance every such
irreducible embeds in the finite induction of its scalar character
by evaluation adjunction. This description works at any $q$ and
is compatible with every allowed shift, including at singular
parameters.

## L2. The global ring, by one Verma module

Set the central vertical generators in P1 equal to $t$, and
denote the resulting sheaf of rings by $\mathcal D_t$. Write
$U=U(\mathfrak g)$. Then
$$
           U/U\ker\chi_q \ \xrightarrow{\ \sim\ }\
                       \Gamma(Y,\mathcal D_t).                   \tag{16}
$$
Here and below a central kernel on the left generates a two-sided
ideal. The formula also holds for nonregular $q$.

On the opposite unipotent chart take the module freely spanned
by $\partial^b v$, with $x_i v=0$ at the origin and the Weyl
commutation law. A vector field vanishing there acts on $v$ by
minus the trace of its linear action on the coordinate functions.
The coordinates have the positive root weights, so $\mathfrak h$
acts by $\xi(t-2\rho)$. For the positive nilradical the linear
action has trace zero and the vertical value is zero. The
opposite root fields have invertible tangent matrix there, so
their ordered products on $v$ have independent top derivative
monomials after an invertible linear change and span by descending
degree. This is the ordinary Verma module of parameter $q$.
All operators on the chart act faithfully as a ring. In the
derivative variables the actions are multiplication and negative
differentiation, and their normal forms are independent by the
formal exponential argument of P1. A global operator vanishing
on this chart vanishes everywhere by density and local freeness
of each order level.

The action of global operators on this Verma has finite adjoint
spans. Each order level is a coherent sheaf of functions with the
algebraic adjoint group action, by P1 and the invariance of the
vertical identification. Its sections are finite dimensional
by the projective calculation in D4. Differentiating conjugation
gives commutator with the constant Lie letters, also directly
on functions and Lie generators. Apply the [finite endomorphism
calculation](../../../../sheaf/dag/nodes/JosephFiniteEnd.json)
to this very Verma. Every such endomorphism comes from $U$, and
[the annihilator](../joseph/cone.md#d6-central-reduction-and-ordinary-vermas)
is $U\ker\chi_q$. Faithfulness proves (16), including the scalar
action of the center in the sheaf itself.

## L3. Why sections are exact and detect zero

Suppose $q$ is regular antidominant, meaning all integral
positive-coroot values are strictly negative. Such a point
exists in the prescribed coset by subtracting large multiples
of $2\rho$. In this section allow any left $\mathcal D_t$-module
$M$ locally finitely generated over the operators with
quasi-coherent underlying sheaf. Equivariance is unnecessary.

Use the line bundle $\mathcal L(\beta)$ of fibre weight $\beta$
for a root-lattice weight, with Lie action by differentiation on
sections. Then $M(\beta)=M\otimes_{\mathcal O}\mathcal L(\beta)$
has parameter $t+\beta$ by the diagonal action. In the splitting
of P1 the vertical term of the line is $\beta$ and the derivative
is taken once on a product. In particular tensoring back by the
opposite character inverts the operation. The very ample bundle
in F2 has weight $-2\rho$, since the exterior line of the Borel
has weight $2\rho$.

For $\beta=-2N\rho$ with $N$ large, $M(\beta)$ has no higher
cohomology and if $M\ne0$ it has nonzero sections. Here are
the finiteness details. A finite coherent sheaf of generators
inside $M$ is obtained on a finite cover by principal projective
opens. On each choose finitely many operator generators and
extend each after a twist by multiplying by a power of the
defining homogeneous form. On the other charts clear denominators
of those finitely many sections, then clear the differences on
overlaps by one more common power. This works in any quasi-coherent
module by the definition of localization. The sum of the images
of the resulting line bundles is coherent by Noetherianity.
Apply operators of order at most $j$ to get levels $F_j M$,
coherent over functions. Their associated graded is finite over
$\mathcal O_Y\otimes S(\mathfrak g)$, since the constant letters
and functions generate the operators. View this as a coherent
sheaf over the projective flag variety with affine coefficient
ring $S(\mathfrak g)$. Present by sums of line shifts on the
ambient projective space as in D4. A sufficiently large twist
kills higher cohomology of all the finitely many free shifts
through the dimension plus one steps of a resolution, by the
Laurent monomial calculation there. The long sequences and the
finite chart bound give the same vanishing for the graded sheaf.
Taking its separate grades gives one bound for all $j$. Pass
through the finite levels by exact sequences, then to the union
by the finite affine cover. Nonzero sections for large twists
already follow from the coherent generating sheaf, since after
twisting each of its presenting line bundles is generated by
homogeneous polynomials.

Let $E$ have highest weight $-\beta$. The highest line and the
lowest quotient of its dual give respectively
$$
 M\ \longrightarrow E\otimes M(\beta),\qquad
 E^*\otimes M\ \longrightarrow M(\beta).                       \tag{17}
$$
The first map is injective and the second surjective.
Filter each tensor by the homogeneous bundles of a triangular
Borel flag of the finite module. Its graded lines give twists by
the weights with their multiplicities. The filtration is preserved
by the constant Lie letters, since the subbundles are homogeneous.
The maps and filtrations are exact on the underlying sheaves by
local splitting of the vector bundles. In the first tensor the
line of weight $-\beta$ is first, and in the second the line of
weight $\beta$ is last.

Apply cohomology and then project for the **constant** Lie center.
Each graded line has a single character by (16) applied at its
shifted weight. Thus on all the cohomology groups a finite product
of the central ideals kills, by induction in the long sequences.
On these modules projections are exact by the comaximal ideal
calculation, with no finiteness assumption on the vector spaces.
The [isolating weight lemma](../../../../sheaf/dag/nodes/JosephIsolateWeight.json)
in the opposite chamber applies both ways to $q,q+\beta$.
Both are regular there, since the positive integral coordinates
were negative and decrease. Thus only the first line of the first
tensor has character $\chi_q$, and only the last line of the
second has character $\chi_{q+\beta}$. The long sequences give
isomorphisms
$$
 \begin{split}
 H^j(M)&\simeq (E\otimes H^j(M(\beta)))_{\chi_q},\\
 (E^*\otimes\Gamma(M))_{\chi_{q+\beta}}&\simeq\Gamma(M(\beta)).
 \end{split}
$$
In this argument only cohomology is split. It is unnecessary to
make any central projection linear over functions. The first
identity kills higher cohomology and proves exactness. The second
detects every nonzero module by its sections.

## L4. Recovering the operator module from its pair

The arguments also give the following useful injection on
Grothendieck groups. Take $\mathcal D_t$-modules of L3 with the
$J$-action and differential condition of P1. For regular
antidominant $q$, sections are an exact equivalence with
admissible finitely generated pairs **killed** by $\ker\chi_q$.

First the sections are such pairs. In the construction of the
generating sheaf in L3 choose the powers of the very ample bundle
as the twists. The finitely many resulting global sections have
a finite-dimensional $J$-span by the degree-zero argument of D4.
Use that span and the natural $J$-action on the powers to get a
$J$-stable generating sheaf. Then the graded module is killed by
the $\mathfrak k$ symbols since the filtration is $J$-stable,
and by the invariant symbols and central coordinates by (16).
The projective and compact covariant argument of D4 now applies
unchanged. All cohomology has the pair action, is finitely generated
and admissible. The same projective argument without compact
covariants gives finite generation over $U$ in L3 without $J$.

Put $A=U/U\ker\chi_q$. For a finitely generated left $A$-module $X$
form $\mathcal D_t\otimes_A X$ using right multiplication by the
global operators. On a finite free presentation this is a cokernel
of a matrix on finite sums of $\mathcal D_t$, hence is locally
finite over the operators in the sense of L3. By (16) and exactness
of sections on images as well as cokernels, its sections recover
the same presentation of $X$. Here $A$ is Noetherian by PBW.
For a module $M$ of L3 the natural map
$$
       \mathcal D_t\otimes_A\Gamma(M)\longrightarrow M
$$
is therefore an isomorphism on sections and hence an isomorphism
by L3 applied to its kernel and cokernel. For pair $X$ use the
diagonal $J$-action by conjugation on the operators and by F1 on
$X$. Differentiating gives left multiplication since the term
from right multiplication moves through the tensor and cancels.
This is algebraic equivariance, as may be seen on a presentation
starting with a finite compact generating space and using another
such space for its invariant relation module. The two natural maps
respect all components. The inverse also preserves exact sequences
since this can be tested on sections by L3. Finally every simple
in the generalized block is killed by the central ideal, by
nilpotence and simplicity. Inclusion of this exact-character
category in the generalized block preserves and distinguishes the
simple classes. In particular it induces the asserted injection.

## L5. A module with a prescribed leading fibre

For $O=Jy$, take any type $\sigma$ of L1 and extend it by F4
to $J_y$, trivially across the unipotent part. On the orbit take
the homogeneous vector bundle $P$ with fibre
$$
                \sigma\otimes(\det N^*_{O/Y,y})^{-1}.
$$
This algebraic bundle exists even for disconnected stabilizers.
In fact any finite algebraic $J_y$-module embeds in finitely many
copies of the regular functions on $J_y$ by its matrix coefficients.
These functions lift to regular functions on $J$ by closedness.
The lifts span under translations a finite $J$-module, by expansion
of the comultiplication of functions. Taking preimage and kernel
shows the given representation is a subquotient of a restricted
$J$-module. Transport both subspaces in the trivial bundle as
in D2 and take the quotient.

Remove the boundary $\overline O\setminus O$ for now. For the
resulting closed smooth orbit write $I$ for its ideal. We give
the normal derivative construction to ensure the existence
direction of the point test. On $\mathcal D_t/\mathcal D_t I$
one can multiply on the right by functions and operators of
order one whose vector fields preserve $I$, since these preserve
the left ideal under right multiplication. Denote the ring of
these right multipliers, with the original order of products,
by $R$. In the adapted coordinates of D1 and the splitting of P1,
this is just the operator ring in the tangential coordinates on
the orbit. Indeed move equations to the right. For
$A=\sum a_i\partial_i+b$ tangent, the normal coefficients belong
to $I$, and the resulting operator on the right is
$$
    \sum_{i\text{ tangent}} (a_i|_O)\partial_i+
          \left(b-\sum_{i\text{ normal}}\partial_i a_i\right)|_O. \tag{18}
$$
The right side has ordinary derivative commutation laws with
functions on $O$. Independence and spanning follow by placing
normal derivatives first, then tangent derivatives, then
functions. This gives a unique expression modulo the left ideal
with coefficients on $O$ by the order symbols of P1. In
particular the quotient is free locally as a right $R$-module
on the normal derivative monomials.

Here $P$ is naturally a left $R$-module. The constant
$\mathfrak k$ letters in (18) are to act by the differential
of the homogeneous action. Together with functions they span
the order-one operators over functions by transitivity. Check
every relation at a point. A linear combination whose field is
zero there is, with its coefficients evaluated there, an
infinitesimal stabilizer element. Its action on $P$ is precisely
the scalar in (18), since the first factor in the fibre has
differential given by the vertical weight $t$ on the stabilizer
and the second contributes minus the trace on the normal
equations. In computing that trace for a sum with functional
coefficients, derivatives of the coefficients multiply normal
components vanishing along $O$. This proves all linear
relations, also for operators with function terms. Commutators
with functions and between Lie operators hold by the group action.
These suffice since a local choice of tangent derivative basis
reduces all products to the independent normal forms just proved.
Transport by $J$ agrees with this action by construction.

Form the module
$$
         (\mathcal D_t/\mathcal D_t I)\otimes_R P
$$
supported on $O$, using the indicated sheaves along $O$.
The right multiplier construction is intrinsic and commutes with
restriction, so the local descriptions glue and are equivariant.
Differentiation gives the prescribed constant letters, since
the right term of the commutator cancels against their action on
$P$. The normal basis gives (D1), with joint kernel of the
equations precisely $P$. Thus (D2) gives $\sigma$ in degree
$c=\operatorname{codim}O$.

## L6. Extension and independence

Let $j$ be the open embedding used in L5. Its direct image
of the constructed module is quasi-coherent over functions
and has the same operator and equivariance laws. Indeed on
an affine chart use the equalizer of the sections over a finite
principal cover of the open intersection. Localization is exact
on this equalizer and the operators restrict by differentiation
of inverses. The group formula descends by the same equalizer
on product charts, since tensoring by the group coordinate
ring is exact and the open is invariant. We require only a
finitely generated submodule restricting to the original module.

Choose finitely many principal projective opens inside the open
domain covering it, with operator generators on each. Apply the
clearing of denominators in L3 to those generators in the direct
image. Take finite $J$-spans in the twisted global sections,
as in L4, and generate by $\mathcal D_t$ from the resulting
coherent subsheaf. This gives an equivariant module of L4,
zero off $\overline O$, restricting to the L5 module on the
whole open domain. No assertion about finite generation of the
entire direct image is needed.

Do this for each orbit and each label in L1 at the same
regular antidominant $q$. Their classes are linearly independent.
The tests P3–P5 are defined on these modules too, since the
$J$-stable filtrations of L4 give the same conormal support
bound as P2. Alternatively, at a maximal orbit among the
closures in a relation use only its open domain and (D2).
There, its own labels give the independent $T$-types with
the common invertible sign $(-1)^c$. All other summands
vanish there at its points since distinct orbits are open
in their closures. Remove the vanished coefficients and
continue on the finite list. By L4 the images in the block
are independent. Evaluation [C-4.1](../../../../sheaf/dag/nodes/CountingTheorem41.json)
now shows
$$
         \dim\operatorname{Coh}_\Lambda K(G)
                        \ \geq\ |\mathcal P_\Lambda(G)| .         \tag{19}
$$
The construction includes a point flag variety and arbitrary
allowed central differentials. When the type list is empty it
asserts only the lower bound zero.
