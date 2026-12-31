# Real Cartans on the complex flag variety

[Counting v4, pp. 28–34](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=28) · [C-4.11](https://github.com/jiajunma/unipotentrepn/issues/740) · [Proof map](README.md)

## F1. The two complex groups

Let $G$ be in Harish-Chandra's class as in Counting §4. Write $K$
for the specified maximal compact subgroup, $\mathfrak g$ for the
complexified Lie algebra and $\mathfrak s=[\mathfrak g,\mathfrak g]$.
Use the commuting compact and real conjugations $\tau,\sigma$ on
$\mathfrak s$ and $\theta=\sigma\tau$ from
[compact conjugation](../../src/chapters/written_compactform.tex)
and [polar decomposition (PG1)](../../src/chapters/written_polar.tex).
On the centre use $+1$ on the compact and $-1$ on the split directions
for $\theta$. Let $L$ be the connected complex adjoint group of
$\mathfrak s$. It acts on $\mathfrak g$ trivially on the centre.
The adjoint image of every component of $G$ lies in $L$.

We use a complex algebraic group $J$ with compact form **all** of $K$,
and the action on flags through $J\to L$. We give the construction,
since passing to the image of this map in a coefficient calculation
would lose compact types. Choose a faithful finite unitary matrix
representation of $K$. To see existence, (PG4) and the approximation
following it separate points by finite representations. Intersect
finitely many differential kernels to get zero, since an element
in all these kernels would exponentiate into the common group kernel.
The remaining compact discrete kernel is finite and finitely many
additional types separate its elements. Include the adjoint action on
$\mathfrak s$ with its compact norm.

Take the Zariski closure in the general linear group. It is a group
by continuity of multiplication in each variable and of inversion.
Its unitary points are exactly $K$. Indeed on the unitary group a
continuous left $K$-invariant function separates two different compact
cosets, for instance the distance to one coset in matrix norm. It is
uniformly approximated by polynomials in entries and conjugates.
For this last fact one can use the distance on a whole real box and
the multivariate Bernstein polynomials on the rescaled box. The average
over independent binomial coordinates of mesh $1/m$ has variance at
most $1/(4m)$ in each coordinate, so uniform continuity gives uniform
convergence. Average the polynomial on the left over $K$. It is still
a polynomial, constant on $K$, and it still separates the two chosen
values for a sufficiently good approximation. Replace conjugates by
entries of the transposed inverse to get a regular function.

The closure is closed under adjoint by conjugating the defining
relations. If $P$ is positive in it then $P^t$ belongs to it for every
real $t$. Diagonalize $P$ and restrict each relation to its powers.
The resulting sum of exponentials with distinct positive bases
vanishes at nonnegative integers, so all coefficients vanish by the
Vandermonde determinant. Thus $\log P$ is tangent to the group. The
Lie algebra is complex and closed under adjoint. Its skew part is
$\mathfrak k_0=\operatorname{Lie}(K)$ by the unitary point test, so the
Lie algebra is $\mathfrak k=\mathbf C\otimes\mathfrak k_0$ and polar
decomposition gives $J=K\exp(i\mathfrak k_0)$. The adjoint map extends
by the chosen matrix block, and its image centralizes $\theta$.
Indeed the compact image commutes with $\sigma$ and preserves the
compact metric, hence commutes with $\tau$ by invariance of the
Killing form.

Every finite compact representation extends regularly to $J$. The
coefficients of matrix tensor powers and duals in the chosen embedding
are dense by the same approximation argument (extend a continuous
function on the compact set by first uniformly approximating it by
Lipschitz functions using finite distance cones). Orthogonality in
(PG4) forces each irreducible type to occur. The projections and
intertwiners on such tensors extend by Zariski density. This gives
a compatible action on the union of all finite compact spans of a
pair module. In particular the compact differential condition extends
to $\mathfrak k$, and any finite subgroup acting trivially on flags
still acts on the coefficients.

## F2. Flag charts

Here and below use the root decomposition, one-dimensional root spaces,
root strings and simple-root generators of
[Roots and strings](../../src/chapters/written_compactform.tex).
We record details of the geometry used in the computation. The group
$L$ is the identity component of the closed automorphism group of
$\mathfrak s$ by innerness of derivations. For a Cartan
$\mathfrak d\subset\mathfrak s$ let $D$ be the torus of inner
exponentials of $\mathfrak d$. In simple-root coordinates this is the
whole product of multiplicative groups, by taking logarithms. Every
automorphism fixing $\mathfrak d$ pointwise belongs to $D$, since it
scales the simple root lines and the opposite scalings are reciprocal.
The normalizer modulo $D$ permutes the roots faithfully, so is finite.

Write $\mathfrak b=\mathfrak z(\mathfrak g)+\mathfrak d+\mathfrak n$
using a positive system, $N=\exp(\mathfrak n)$ in the adjoint group
and $\bar N$ for the opposite group. These exponentials and their
logarithms are finite polynomials in the triangular matrices. Products
in any fixed order of the individual root groups give affine coordinates,
by solving for terms of successively larger height in the logarithm.
The same argument applies to subsets closed under root addition.
Let $B=DN$. For clarity, the elementary double-coset argument is as
follows. A simple reflection has a representative in its root
$\mathrm{SL}_2$ image by exponentiating the simple strings. It
permutes the positive roots other than the simple root $\alpha$
among themselves. Thus
$B\dot s B=\bigcup_t x_\alpha(t)\dot s B$,
where $x_\alpha$ is the root subgroup. In
$B\dot w B\dot sB$ the factor $x_{w\alpha}(t)$ moves to the left
if $w\alpha>0$. If $w\alpha<0$, the term $t=0$ gives $B\dot w\dot sB$
and for $t\ne0$ factor the negative root matrix into positive,
torus, reflection and positive factors by the two by two pivot.
The last positive root $-w\alpha$ goes through $\dot w\dot s$ to
$\alpha$, leaving $B\dot wB$. The simple root groups and $D$ generate
$L$, since their iterated brackets span the Lie algebra and the
connected group is generated by a neighbourhood of one. Equivalently
the span of the conjugates of the generating directions is stable
under their brackets, and a product with a basis of those directions
has open image. Thus $L=\bigcup_w B\dot w B$ with $w$ a product of
simple reflections.

No nonidentity element of the reflection group preserves the chamber.
For a shortest word the sequence of chambers visited crosses no wall
twice. A repeated wall gives equal conjugate reflections from the two
prefixes, and cancellation deletes the two corresponding letters.
Each step crosses just its own wall, since the simple reflection
permutes the other positive roots. A return would cross each wall an
even number of times. The same gallery argument, using a perturbed
straight segment, joins any two chambers. It follows from the double
cosets that the stabilizer of $\mathfrak b$ is $B$. Two Borels in
this orbit contain a common Cartan, by conjugating the first to
$\mathfrak b$ and writing the other as $b\dot w\mathfrak b$.
In their intersection the Cartans are conjugate simply transitively
by the intersection of the two unipotent radicals. In the common
root coordinates projection onto $\mathfrak d$ is an isomorphism on
the semisimple-algebra part of any such Cartan, since its kernel
consists of nilpotents. Lift a regular diagonal element and conjugate
away its higher terms one height at a time using the nonzero root
values. Its centralizer gives the claim and proves uniqueness.

For any two maximal toral subalgebras the maps conjugating their regular
elements have surjective differential at such elements by the root
decomposition. Their images meet since each contains a nonempty
Zariski open in $\mathfrak s$. This proves conjugacy by taking
centralizers. Here we use the elementary image argument for a dominant
map of irreducible affine varieties. Over the fraction field of the
base, take a closed point in the nonzero generic algebra. Its coordinates
are algebraic over the field (a field finite as an algebra is algebraic,
by clearing denominators over a transcendence basis). Invert one base
element to make them integral. The resulting finite integral extension
maps onto the open, as follows by localization and the determinant
argument for a finite nonzero module over a local ring. This also proves
constructibility of the images used below by induction on closed
subsets of the base. A surjective differential at a smooth point gives
dominance here by the open mapping theorem in coordinates.

The flag variety $Y$ is the orbit of $\mathfrak b$ in the Grassmannian.
We show that this orbit is
closed in the projective space of exterior lines. By the image
argument just given the orbit contains an open of its closure and
hence is open there by translations. If the boundary is nonempty
it is projective and $B$-stable. A connected solvable triangular
group acting on a nonempty stable projective closed set has a fixed
point there. Indeed choose the first subspace of an invariant full
flag whose projectivization meets the set. The intersection misses
the preceding hyperplane, so is finite. To check this, the homogeneous
ideal together with the hyperplane coordinate contains all monomials
in sufficiently high degree by [FA3](../ac/elementary-steps.md).
Putting that coordinate equal to one reduces every high degree to
lower degrees. The affine coordinate algebra is finite dimensional,
so it has only finitely many points. Connectedness fixes them.
Triangularization applies here by F1 and the Lie algebra calculation
in the compact conjugation chapter.

Every plane in the closure is a solvable subalgebra of the same
dimension as $\mathfrak b$, by the closed equations on brackets and
a uniform derived length bound. A $B$-fixed such plane is a sum of
its diagonal part and root lines. If it contained a negative root
line, stability under the opposite positive root would give first
the coroot and then the positive line, contradicting solvability.
Thus it lies in $\mathfrak b$ and is equal to it by dimension.
This contradicts membership in the boundary. The same fixed point
argument on $Y$ for the connected group generated by any solvable
Lie subalgebra shows that it lies in a flag stabilizer, since its
adjoint action triangularizes. In particular this orbit accounts
for all Borels.

The opposite group $\bar N$ maps to an affine open of $Y$ by
$v\mapsto v\mathfrak b$. For the chart test, projection onto
$\mathfrak b$ parallel to $\bar{\mathfrak n}$ must be invertible.
Use the preceding double-coset calculation with the opposite Borel
on the left (conjugate by the element taking the chamber to its
negative). In the resulting $\bar B\dot wB$ only $w=1$ passes the
test, since $\bar B$ preserves $\bar{\mathfrak n}$ and every other
$w$ sends some positive root to a negative one. From the graph
coefficients read the lift of a fixed regular diagonal element,
then solve in increasing negative height for the unique $\bar N$
taking the diagonal element to that lift. This gives a polynomial
inverse in graph coordinates. Translates of these charts cover $Y$,
have regular sections to $L$, and have dimension
$d=\#\Delta^+$. The Killing form identifies the cotangent fibre at
$y$ with $\mathfrak n_y$, the nilradical in the derived algebra.
For the centre alone the flag variety is a point.


## F3. A representative for every compact complex orbit

For each Borel $\mathfrak b_y$ choose a common Cartan with
$\theta\mathfrak b_y$ as in F2. It can be chosen $\theta$-stable.
Indeed $\theta$ acts on the torsor of common Cartans through the
involution of the common unipotent group. For a starting point $p$
write $\theta p=up$. Then $\theta u=u^{-1}$ by simple transitivity
and $u^{1/2}p$ is fixed, using the polynomial logarithm.

We give the two conjugacy arguments needed for this assertion to
index the **actual** Cartans. Ignore the centre temporarily. A
$\theta$-stable Cartan has an ordered basis $x_i$ of $\theta$-eigenvectors.
Its orbit as a tuple under $J^0$ is closed in the ordinary topology.
Here is a local proof. In any limit $(y_i)$ the brackets are zero,
the Killing Gram matrix is the same nonsingular matrix and the
matrices $\operatorname{ad}y_i$ are semisimple, since the same
square-free polynomials annihilate them. One fixed linear combination
$y$ remains regular semisimple by the same test and the characteristic
polynomial. Hence the span $\mathfrak d'$ is its Cartan centralizer.
For a nearby tuple in the orbit write the corresponding combination
uniquely as
$$
                 \exp(\operatorname{ad} Z)(y+D'),
 \qquad Z\in[\mathfrak s,y],\quad D'\in\mathfrak d'
$$
with both coordinates small. The derivative is invertible by the root
decomposition. Each root value of $y+D'$ belongs to the fixed finite
spectrum and is close to its old value, so $D'=0$. After this conjugation
the other entries lie in the same Cartan and are fixed by the same
argument. Both summands of the coordinate decomposition are
$\theta$-stable, the first because it is the sum of all nonzero root
spaces for the stable Cartan. Applying $\theta$ to the resulting
tuple identities and using the fixed eigenvector signs gives another
solution with $Z$ replaced by $\theta Z$. Thus $Z=\theta Z$, so this
is a conjugation from $J^0$ and the limit belongs to the orbit.

Minimize $\sum_i\|\operatorname{ad}x_i\|_{\rm HS}^2$ on the closed
orbit using the compact metric. At a minimum put $A_i=\operatorname{ad}x_i$.
The sum $\sum_i[A_i,A_i^*]$ is a self-adjoint inner derivation fixed
by $\theta$, since $A_i^*=-\operatorname{ad}(\tau x_i)$ and $\theta$
commutes with $\tau$. Vary in that very direction. The derivative is
twice the trace of its square, so the sum is zero. Commuting complex
matrices admit a common invariant flag (take a successive common
eigenvector), hence an upper triangular form in an orthonormal basis.
The first diagonal entry of the sum is the sum of squares of the
off-diagonal first rows. They vanish. Repeat on the remaining block.
All the $A_i$ are diagonal together with their adjoints. Therefore
$\tau x_i$ centralizes the Cartan and belongs to it. The Cartan is
now stable under $\sigma=\theta\tau$ as well. It is the complexification
of a real Cartan.

For a real Cartan start instead with a real basis and take the orbit
under $G^0$. A real regular combination exists by avoiding finitely
many proper real subspaces. The same closedness proof uses $\sigma$
in the local uniqueness argument. The self-adjoint variation is real,
so minimization gives $\tau$-stability and then $\theta$-stability.
Lastly, if $g$ carries one $\theta$-stable real Cartan onto another,
write $g=k\exp X$ by (PG1). In the adjoint action,
$\operatorname{Ad}(g)^*\operatorname{Ad}(g)=\exp(2\operatorname{ad}X)$
normalizes the first Cartan, by $\theta$-stability. Its restriction
has finite order by F2 and positive spectrum, so is the identity.
The positive square root fixes that Cartan too. Thus $k$ carries
one onto the other. All statements extend by adjoining the centre.

There are finitely many $J$-orbits on $Y$. One way to see the
finiteness without assuming a Cartan count is to stratify by the
relative position of $y$ and $\theta y$. The diagonal $L$-orbits on
$Y\times Y$ are finite in number by F2 and are stable or disjoint
under $(y,z)\mapsto(\theta z,\theta y)$. On a stable orbit take
its fixed locus. It is smooth with tangent the fixed tangent space,
as is seen by averaging a coordinate chart with its transform by
the linearized involution. The orbit tangent is a quotient of
$\mathfrak s$, so averaging lifts shows the fixed tangent is the
image of $\mathfrak s^\theta$. Therefore $J^0$-orbits in the fixed
locus are open. Here algebraic group orbits are locally closed and
smooth. The image argument in F2 gives an open of the closure and
translations cover the orbit by such opens. Smoothness follows by
translating smooth points, or by the constant-rank orbit charts in
characteristic zero. An orbit of full tangent dimension is Zariski
open in its smooth component by local closedness and dimension.
There are only finitely many components by Noetherianity. Projection
to $y$ proves the assertion.

In particular every orbit has a representative at a Borel over one of
the chosen $\theta$-stable real Cartans. If the original representatives
were not stable, transport the target by conjugating **both** the
Cartan and its Borel. The transport preserves all two-sided ideals,
because an ideal is invariant under the adjoint derivations on each
finite PBW level and the action is inner. The finite tensors are
transported by the given group matrices.

## F4. The stabilizer and the Cartan components

Fix such a Borel and write $\mathfrak h$ for the complexified real
Cartan, $H=Z_G(\mathfrak h)$, $T=H\cap K$ and
$\mathfrak a_0=\mathfrak h\cap\mathfrak p_0$. The same positive
square-root argument in (PG1) gives
$$
                         H=T\times\exp\mathfrak a_0 .
$$
The logarithm in the positive part commutes with $\mathfrak h$,
hence belongs to it after restoring the split central coordinate.
The exponential on this part is injective by (PG1), and $T$ centralizes
it. No commutativity of the component group of $T$ is needed.

At $y$ write $J_y$ for the stabilizer. Its image in $L$ belongs to
$B_y\cap\theta B_y$, where the notation means the intersection
with the transformed Borel subgroup. With the common Cartan chosen
above it factors uniquely as a torus element and a common unipotent
element. Indeed in $DN$ membership in the other Borel forces its
unipotent part to be there, and unipotents project trivially to a
torus. Both factors are fixed by $\theta$ by uniqueness. The logarithm
of the second factor lies in $\mathfrak n_y\cap\mathfrak k$, and
lifts to the exponential of that subalgebra in $J$. This lift is
unipotent. The weights of $\mathfrak h\cap\mathfrak k$ on the
intersection are nonzero, since roots zero there are real and sent
to their negatives by $\theta$. Triangularize the solvable algebra
$(\mathfrak h\cap\mathfrak k)+(\mathfrak n_y\cap\mathfrak k)$
on the faithful space of F1. The second summand is in its commutator
and strictly upper triangular. This also proves injectivity on the
lift by taking logarithms.

The remaining factor centralizes $\mathfrak h$ in $J$. This centralizer
is the complexification of $T$. It is closed under adjoints in the
faithful model, since the adjoint block acts on a $\tau$-stable Cartan
and fixes it pointwise. Its positive part is the exponential of
$i\operatorname{Lie}T$ by polar decomposition and differentiation
of real powers. Regular maps agreeing on $T$ therefore agree there
by continuation along each complex one-parameter group. We have
proved
$$
       J_y=T_{\mathbf C}\ltimes\exp(\mathfrak k\cap\mathfrak n_y).
$$
Consequently finite-dimensional algebraic $J_y$-representations in
which the second factor acts trivially are recovered on restriction
to $T$. Even for an arbitrary finite-dimensional representation its
composition factors kill the connected unipotent radical, by the
common fixed vector argument and normality. This is why the compact
part in a flag fibre must include the full group $T$.
