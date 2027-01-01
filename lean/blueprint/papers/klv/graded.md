# Graded stalks without a choice of projective projectors

[Counting v4, C-6.14](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=48) · [#758](https://github.com/jiajunma/unipotentrepn/issues/758) · [Weights](weights.md) · [Splitting](splitting.md)

We explain how to retain weights on the few operations needed
for the change of basis. A splitting of a complex of ordinary
sheaves into its cohomology layers does not by itself put weights
on that splitting. In particular the relative raising operator
does not determine an increasing filtration of the kind in P1
on all point tests. The argument here uses the weight bound on
**maps** of projective images. It avoids either of these
inferences and needs no mixed category on the flag variety.

## M1. The degree of a map

For projective $f:X\to Y$, $g:Z\to Y$ from smooth
quasi-projective varieties of pure dimensions $n,m$, put
$$
       A=f_*\mathbf C_X[n],\qquad B=g_*\mathbf C_Z[m].
$$
As in T2, direct image notation is derived. On
$H_c^j(T,h^*A)$, for any algebraic $h:T\to Y$, take the
complex weight splitting of H3 on
$H_c^{j+n}(X\times_Y T)$, giving a vector of weight $w$
the **normalized degree** $w-n$. This degree is at most
$j$ by H5.

Every degree-zero sheaf morphism $A\to B$ takes the sum
of normalized degrees $\ge a$ to the sum of degrees
$\ge a$, for every $a$ and every test. Here is the calculation.
By T1 and T2,
$$
 \operatorname{Hom}(A,B)
    =H_c^{n+m}(X\times_Y Z,\mathbf C)^\vee
    =H^{\rm BM}_{n+m}(X\times_Y Z,\mathbf C).
 \tag{K7}
$$
Indeed $B$ is the topological dual of $B$ by orientation,
and the formula for compact cochains of $A\otimes B$
is proper base change and the projection formula. Use
the trace on $Z$ with the ordinary cohomological orientation
and suppress the Tate line for this identification.

For a class $u$ on the right its action on the dual test
takes a locally finite class of degree $m+j$ on $Z\times_Y T$,
forms the exterior product with $u$, intersects the two
$Z$ coordinates by (K3) and pushes properly to $X\times_Y T$.
The last projection is proper by base change from $g$.
To verify that this is the morphism action, pair with a
compact cochain on $X\times_Y T$. In the adjunction
$\operatorname{Hom}(A,\mathbb D B)$ the input cochain
is pulled to the first coordinate of the fibre product
and evaluation takes place in the second one. Composition
of the two evaluations inserts the identity kernel for
the constant sheaf on the smooth $Z$ with its orientation
shift. This kernel is the diagonal Thom class. Indeed its
restriction over a coordinate box composes with a compact
test by integration over the oriented transverse disc, hence
is the identity by T1. The relative class is uniquely
characterized by these disc classes, since in degree $2m$
cohomology supported on the smooth diagonal is degree zero
on it by the normal disc calculation. Pulling this evaluation
to the two products over $Y$ uses the same relative class
by naturality of tensor and the Cartesian compact-support
formula. Thus contraction is exactly the pulled back cap
product followed by that proper push, also on singular
fibre products. This verifies the description with the
ordinary order of the two inputs. Reversing cochain order
uses the Koszul sign, which has degree zero.

Suppose $u$ has ordinary homological weight $l$. By H5
$l\ge -n-m$. On a dual test of ordinary weight $c$ the
output has ordinary weight $c+l+2m$, since (K3) gives
a morphism into a twist by $m$. Thus on the original
cohomology test the change from input to output in
normalized degree is $l+n+m\ge0$. The arithmetic is
equivalently obtained by pairing input of weight $w$ with
dual output of weight $-w'$ and using
$-w=-w'+l+2m$. This proves the assertion for homogeneous
components and hence for every morphism. The monotone
filtration here uses the splitting of H3 and the direction
$\ge a$. It is distinct from the original increasing
weight filtration.

## M2. Tests of summands and the shift rule

Allow finite sums and arbitrary retracts of the preceding
images. On each test take the induced filtration by
normalized degrees $\ge a$, using the inclusion into
one such sum. The projection induces the same filtration,
because both maps preserve it on the retract realization.
Explicitly the image of the idempotent on a filtration
step is its image intersected with that step. A map of
retracts extends to a map of the sums by composing with
the projections and inclusions, so preserves these filtrations.
In particular the identity between two realizations has
a filtered inverse. Thus the associated graded tests are
intrinsic and additive on direct sums. Use a variable $v$
to record degree one. All tests have finite dimensional
cohomology by T2.

Use also shifts $A[b]$, testing $H_c^{j+b}(T,h^*A)$
with its degrees **decreased by $b$**. Then degree is
still at most $j$. The proof of M1 works for these shifts
with $n+b$ replacing $n$ in the test, but care is needed
in (K7) because a shifted object has oppositely shifted
dual. Explicitly a map $A[b]\to B[c]$ has kernel in
degree $n+m+b-c$ in locally finite homology. The normalized
output minus input degree is $l+n+m+b-c\ge0$.
Indeed the degree on the dual test before intersection
is $m+j+c$ and after it is $n+j+b$. Thus the preceding
retract argument includes all shifts.

For a proper projective image of one of these objects the
same graded test rule holds by taking the fibre product
of $T$ with the domain of the projective map. For smooth
pullback with shift by the relative dimension it holds
by the same base change, since the source stays smooth
and its dimension increases by that amount. In each case
the filtered maps giving the retract are still the maps
on the corresponding tests. On a test partitioned into
finitely many locally closed pieces use the compact support
exact sequences of T1. On the original smooth-source
presentation these sequences split **by degree**, by H3
and H5 with a common normalization. Taking associated
graded maps of the idempotent gives exact sequences on
its summands as well. For finite covers and finite group
symmetries the same rule applies to pullback, trace and
invariants. On a finite étale cover use the pullback
identification with invariants. It is graded by functoriality
for proper maps and averaging, and one can take a finite
Galois refinement by ordering the sheets.

## M3. Finite leading systems

Suppose a local system on a smooth connected orbit $O$
of dimension $d$ is a summand of a finite algebraic
étale covering. Its middle extension to the closure,
pushed into the ambient variety, belongs to M2. Indeed
compactify the finite cover over a projective closure
of $O$ by normalization in its function fields. Apply
G4 and restrict over the given ambient open. This gives
a projective image from a smooth source of dimension $d$.
Over a smaller dense open it is a finite cover through
the chosen one, so its permutation system contains the
given one by the sheet trace. P8 splits this image into
shifted middle extensions. The required summand is
unshifted on that open with the normalization $[d]$,
and T4 identifies it on the closure. Removing the smaller
exceptional set does not change irreducibility by P8.
This argument also applies to a finite disjoint union of
smooth components.

At a point of the leading orbit the normalized degree of
the fibre is $-d$, with ordinary cohomological degree
$-d$. On the finite open this is the weight zero of the
finite set before normalization. At every other point
of that orbit it follows by translating the object and
using M2 for the resulting isomorphism. More generally
on an orbit of dimension $e$ in the boundary, each
nonzero stalk degree $j$ of the middle extension satisfies
$j<-e$ by T4, when its cohomologies are locally constant
there. Every normalized degree there is at most $j$
by M2. These give the strict inequality used below.

## M4. Transporting a fibre

We make explicit the role of equivariance. Let an algebraic
group $J'$ act on the variety, with a finite central subgroup
or finite kernel allowed. A linearization on a local system
is an isomorphism between its pullbacks by action and
projection on $J'\times O$, the identity over the identity
element and satisfying composition. The action map is smooth
since $(h,x)\mapsto(h,hx)$ is an isomorphism. Hence by T4
and T5 the linearization extends uniquely to the middle
extension. Its stalks are representations of the component
group of the stabilizer. The connected part acts trivially
on each cohomology group by local constancy. The same
holds for perverse layers of any equivariant image used
below by functoriality of truncation under smooth pullback.
On a transitive orbit an equivariant local system is exactly
a representation of that finite component group. Pull
back by the orbit map, which has local analytic sections
by the submersion theorem. The constant system on the
group has descent maps given by the action of the stabilizer,
locally constant and thus factoring through the components.
These give the finite algebraic cover by the connected
stabilizer. In the matrix orbits here one can construct
that cover by taking local étale sections of the group
map. Cut transversely at the identity with complementary
linear equations in a smooth affine chart and translate.
Over overlaps the changes of frame give permutations of
the components, so the finite products of the coordinate
algebras glue by these permutations. For the last descent
statement, on an affine chart with a finite jointly
surjective étale family use its faithfully flat direct sum
of rings. The equalizer with the two pullbacks recovers
the module and multiplication. After another such tensor
the equalizer contracts by multiplication on the repeated
ring, so the comparison and finite local freeness descend
by faithful flatness.

On the compact test of a subspace $T$ of the orbit where
one can lift each point to the group algebraically, the
graded cohomology is
$$
 H_c^*(T)\otimes H^*(A_x)
 \tag{K8}
$$
with degrees added, the first factor using ordinary weights.
Indeed apply the action isomorphism to the map to
$J'\times Y$ given by the lift and the fixed point $x$.
By M2 smooth pullback followed by the same shift on both
sides gives a filtered isomorphism on this test. For
projection to the fixed point the formula follows on
the original sources by product and H5, then on retracts.
One can pass first to a finite étale cover admitting
the lift and descend the formula by invariants. On
cohomology the descent is by the stabilizer on the
fibre, with a qualification for a complex. If a change
of lift depends on the point, higher-degree maps between
the separate cohomologies of the constant complex can
also occur. In the Euler calculation use its filtration
by ordinary cohomology degrees. After splitting the
complex on a point the action is triangular, since
negative Ext between sheaves vanishes. Its diagonal
on a connected piece is the constant component action
on each cohomology. The direct sum on the right of
(K8) by those degrees is also a direct sum of weight
gradings by the product calculation. Thus on the graded
test the trace, or equivalently the virtual representation
of the finite group, uses exactly those diagonal terms.
All the arguments apply to a transitive orbit with
permuted components, retaining the finite group.

## M5. The normalized basis

Suppose there are finitely many orbits, including all the
characters of the stabilizer components under consideration.
An orbit of a disconnected group is treated as one label
space with the full stabilizer acting on the chosen fibre.
Fixing a sector is allowed if all the constructions preserve
it. Write $\gamma=(O,L)$ for a simple equivariant system,
$d_\gamma=\dim O$, and use a free
$\mathbf Z[v,v^{-1}]$-module with symbols $E_\gamma$.
For any equivariant object of M2 define its character by
the coefficient at $\delta$ of dimension $e$,
$$
 \sum_{j,a}(-1)^{j+e}v^{a+e}
       [L_\delta:\operatorname{gr}^{a} H^j(A_{x_\delta})].
 \tag{K9}
$$
Here the brackets mean multiplicity for the full stabilizer,
and the associated graded is for the decreasing filtration
of M1. Use M4 for equivariance on it. The shift $[b]$
multiplies (K9) by $(-v)^{-b}$ by M2.
Put $B_\gamma=\operatorname{ch}(\operatorname{IC}(L))$.
Then
$$
 B_\gamma=E_\gamma+
    \sum_{\delta\ \text{on the boundary}}
                    v^{-1}\mathbf Z[v^{-1}] E_\delta
 \tag{K10}
$$
in the sense of a coefficient condition, by M3.
Finite unitriangular elimination therefore makes these
a basis. Define the bar by fixing them and sending
$v$ to $v^{-1}$ on coefficients. Thus it is an involution
and on $E_\gamma$ has leading term $E_\gamma$ with
corrections only on the boundary.

Let the equivariant object have a splitting into shifted
semisimple perverse layers as an ordinary complex.
Then its character is the sum of the characters of
its equivariant perverse layers times $(-v)^i$ for
layer $i$. To see this, a semisimple perverse layer
splits by its supports by T4, grouping the supports
permuted by the acting group. On each group of supports
the restriction to its dense orbits determines the
system and its linearization uniquely. The component
representations split by finite averaging. Use the
resulting ordinary splitting of the complex on the
whole space. By M2 it induces an isomorphism on all
graded tests. A stabilizer action in this splitting
is triangular in the layer indices by orthogonality
in T4, with diagonal given by the action on the
perverse layers. Thus multiplicities on the graded
test are the sums of the multiplicities on the diagonal.
No equivariant splitting in the derived category is needed.

In particular the character of such an object is bar fixed
when it is isomorphic equivariantly to its conjugate
topological dual. Indeed the conjugate dual fixes each
simple perverse object by T4 and the invariant positive
metric of each finite stabilizer module. It exchanges
layers $i$ and $-i$. Their multiplicities therefore
agree, which is the required symmetry of Laurent coefficients.
For this argument complex conjugation is applied only
to the ordinary local system. It does not have to preserve
a chosen splitting of mixed structures.

Finally (K10) and bar invariance determine each vector
without knowledge of the closure order once the bar is
known. Two solutions with the same prescribed leading
term and with all other coefficients strictly negative
in powers of $v$ have difference supported entirely in
$v^{-1}\mathbf Z[v^{-1}]$. A maximal dimension in that
difference has its coefficient fixed by $v\mapsto v^{-1}$
by triangularity. The coefficient is zero. Descend on
the finite set.
