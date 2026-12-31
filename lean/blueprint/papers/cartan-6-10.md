# Relevant Cartans on the bad block

This is the comparison in [Counting v4, Definition 6.10](../../../papers/BMSZ_counting_reduction_v4.pdf#page=46)
for [#753](https://github.com/jiajunma/unipotentrepn/issues/753).
Use the original block $V_b$ in (6.19) and Definition 6.5. Its
replacement in (6.23) need not have the same form or even the same
dimension. Write $k=n_b$ and let $\pi$ be the action of $G_b$ on
$V_b$, including the covering projection when necessary. We can
prove the comparison for every subgroup $H$ of the acting group.
Apply it to the prescribed Cartan $H_b$. No classification of Cartans,
connectedness, choice of a faithful lift or invariant complement enters
this assertion.

The [Lean theorem](../../CombUnipotent/CountingProof/CartanPlaneCriterion.lean)
uses [simultaneous equations](../../CombUnipotent/CountingProof/CartanPlaneTest.lean)
and a [comparison for each plane](../../CombUnipotent/CountingProof/CartanPlaneProjector.lean).
The [split comparison](../../CombUnipotent/CountingProof/CartanPlaneSplit.lean)
and the [covering actions](../../CombUnipotent/CountingProof/CartanPlaneActions.lean)
identify the inputs on the original factors of (6.19).

## An operator test

In the real and quaternionic general linear cases declare every
subgroup relevant. In the two unitary cases use the given Hermitian
form $B$. For the remaining cases use the original complex bilinear
form $B$ and the specified conjugate-linear operator $J=j_{V_b}$.
In the latter cases the bad label is D for C and $D^*$ for $C^*$.
For B retain the extra negative direction. The unitary covering label
of the bad block can change in odd ambient rank, but both unitary
labels use exactly the same test.

In each case requiring a plane ask for a complex linear endomorphism
$P$ of $V_b$ such that
$$
P^2=P,\qquad P\pi(h)P=\pi(h)P\quad(h\in H),\qquad
 B(Px,Py)=0\quad(x,y\in V_b).
$$
In the two unitary cases require $2\operatorname{rank}P=k$.
In the remaining cases require $\operatorname{rank}P=k$ and
$PJP=JP$. This last equality means equality on vectors. In particular
it makes sense even though $J$ is conjugate linear. Using twice the
rank in the unitary test avoids rounding an odd $k$.

For an idempotent $P$, a vector lies in $X=\operatorname{im}P$
exactly when $Px=x$. Thus for any map $T$ on vectors the identity
$PTP=TP$ says precisely $T(X)\subseteq X$. For each $h\in H$,
apply the inclusion also to $h^{-1}$ to get equality. This is
equivalent to containment of the entire image subgroup in the
stabilizer of $X$. The equation with $J$ gives the stipulated
stability. Since every vector of $X$ has the form $Px$, the last
equation on the form is exactly total isotropy. For a Hermitian
form it says $X\subseteq X^\perp$. The rank equation gives the
required dimension.

Conversely, suppose the subgroup stabilizes a plane $X$ as in
Definition 6.10. Choose an arbitrary complex linear complement $Y$
and let $P$ be the projection onto $X$ along $Y$. It is idempotent
with image $X$. Subgroup stability and, in the bilinear case,
$J$-stability give the two operator equations by the fixed-vector
criterion. Isotropy gives the form equation on all vectors and
the dimension gives the rank equation. More precisely, every
admissible plane is the image of one of these projectors. This
keeps each prescribed plane, including the two possible orientations
in even orthogonal type, available separately. It does not assert
conjugacy by a determinant-one element.

## Checking the labels and the split comparison

The test uses only the image of the representation. Restricting
$\pi$ to $H$ has image $H$ mapped by $\pi$. More generally a
surjective change of acting group has the same image, so its
kernel and the sheets of the given cover cannot change the
answer. This also applies when the action is trivial or $H$ is
disconnected. For $k=0$ take the zero plane, stable under every
action and under $J$, with zero form. This includes the B block
of dimension one.

The numerical split test in Definition 6.7 forgets the group.
For a unitary block of dimension $k$ the existence of a plane
after forgetting the action is exactly the existence of a totally
isotropic half-dimensional plane. The split theorem identifies
this with equal inertia indices. When an action is present this
is necessary. It is sufficient for the trivial action. At (6.19)
the two indices are $(k/2,k/2)$ and the actual dimension is their
sum, with $k$ even in the stipulated range.

For a bilinear standard space of type $s_b$ and indices $(p,q)$
the Witt index theorem gives a $J$-stable null plane of dimension
$k$ exactly when $k\leq p$, $k\leq q$, and $k$ is even for a
quaternionic real structure. These conditions are necessary
for any action and suffice for the trivial action. If the space
has dimension $2k$ the plane is a half-plane and existence is
equivalent to the split test by the proved split classification.
Apply this to (6.19) using the indices $(k,k)$ outside B and
$(k,k+1)$ in B. For the good and bad row decomposition of the
given orbit, the bad rank has the required parity in both
quaternionic types, including $C^*$ with bad type $D^*$.
In B the indices are unequal, so the split test on $V_b$ is false
although the Witt bound allows the stated plane. Only after removing
a line does the dimension become $2k$. We therefore impose the
actual rank $k$ and the simultaneous operator equations throughout.

The resulting theorem identifies the relevant Cartans at the input
to Lemma 6.11. It provides the plane with the action before the
replacement. The [marked Cartan chapter](../src/chapters/written_cartans.tex) constructs the replacement, explains why oriented uniqueness fails in B and proves independence of the ambient matching. See [#755](https://github.com/jiajunma/unipotentrepn/issues/755) for the revised scope and [#754](https://github.com/jiajunma/unipotentrepn/issues/754) for the passage from allowed parameters to flags.
