# The orbital polynomial space and the support orbit

[Two operators](operators.md) · [Orbital numerators](orbits.md) · [#176](https://github.com/jiajunma/unipotentrepn/issues/176) · [#723](https://github.com/jiajunma/unipotentrepn/issues/723) · [Counting v4 §3.7](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=24)

## S9. The contribution over one orbit

Let $O$ have dimension $2d$, $x\in O$, $X_x$ the reduced
fibre of $M$ at $x$ and $A=G_x/G_x^\circ$. Let $V$ be the
complex vector space freely spanned by the irreducible
components of $X_x$ of dimension $N-d$. Such components
exist by O4. Translation acts by permutations through
the finite group $A$. Indeed the image of the connected
stabilizer times a component has irreducible closure
containing that component, hence cannot leave it. The
same argument applies to any connected acting group.
Write $M_O,Z_O$ for the reduced restrictions over $O$.
Their dimensions are $N+d,2N$ respectively by O1 and
O4. We claim their ordinary top cycles identify with
$$
                    V^A,\qquad (V\otimes V)^A,               \tag{F}
$$
where the second invariant space uses the diagonal action.
Under these identifications the simple operators of S6
are the operators on $X_x$ and the corresponding operators
on the separate factors of the product.

Here are details of the base change. The orbit map
$p:G\to O$, $g\mapsto gx$, is surjective and has
surjective differential by O1 and translation. Its
fibres have dimension $h=\dim G_x$. Pullback is exact,
also after fibre product with a variety over $O$. At a
closed point choose regular parameters on $O$ and
complete their pullbacks to local coordinates on $G$
by the differential criterion. The completed map is
the power series inclusion adding $h$ variables by G5.
Exactness on finite modules follows by extending through
completion on the source ring and then coefficientwise
in the additional variables. This tests exactness on
the target by faithful completion for finite modules.
In detail, the completed pullback of a finite presentation
is obtained by the indicated substitutions. The resulting
exactness for inclusions of finite modules over the base
implies flatness. Any finite tensor relation witnessing
failure of injectivity already occurs in a finitely
generated submodule containing all entries of that
relation, together with its intersection with the
given submodule, finite by Noetherianity. Affine-local
exactness is detected at closed points since a nonzero
finite module has a maximal ideal in its support. Flatness
survives a change of base by associativity of tensor.

The pullback of a reduced variety over $O$ is reduced.
On an affine open of that variety choose a nonzerodivisor
whose nonvanishing locus separates its components and
is smooth. This is possible by taking a function zero
on the intersections and singular loci but in none of
the finitely many minimal primes, using O1 and a general
linear combination. Over this open the pulled back space
is smooth. In local series coordinates the equations
identifying the two maps to $O$ eliminate the pulled
back base parameters in $G$ and leave $h$ free variables.
Faithfulness in G5 implies reducedness there. Localization
at that function remains injective after flat pullback,
which proves reducedness everywhere. All these assertions
also hold on affine pieces of locally closed restrictions.
Inverse images of sets of dimension $\le b$ have dimension
at most $b+h$ by O1. By S3 pullback of a top structure
sheaf therefore gives the sum of the top components
of its inverse image with coefficient one.

After pulling back $M_O$ the change $(g,F)\mapsto
(g,g^{-1}F)$ gives $G\times X_x$, and for $Z_O$ it
gives $G\times X_x\times X_x$. We spell out descent
of the components. With $Y=X_x$ or $X_x\times X_x$
take a top component $C$ of $Y$ and the closure $D_C$
in the given space over $O$ of the image of $G\times C$.
Its inverse image is exactly $G\times\bigcup_{a\in A}aC$.
For this, the inverse image of the image itself has
that description, by comparing two elements carrying
$x$ to the same point. This union is closed in the
pullback. A dense constructible subset of an irreducible
set contains a dense open, and its inverse image is
dense in the inverse image of the closure. Indeed a
nonzero equation cutting away the complement on an
affine piece stays a nonzerodivisor by the flatness just
proved. Thus taking the closure introduces no further
components upstairs. It follows by dimension that $D_C$
is a top component. All top components occur, since
components of $Y$ of smaller dimension give smaller
dimensional images by the same argument. Two top
components give the same $D_C$ exactly when in the
same $A$-orbit. Products of components give all product
components by O1. Pullback is now exactly the orbit-sum
map in the indicated bases, proving (F).

S6 commutes with this flat pullback. After the change
by $g^{-1}$ its section, its line bundles and the line
of refinements are the constant family obtained from
$x$, since they are defined by transport of the
nilradical quotient. On a product of two component
structure sheaves the first operator acts on the first
factor alone. The unused factor tensors all local
complexes over the ground field, hence exactly, and
the same holds with factors exchanged. On top cycles
products multiply the coefficients by S3, since a
product of smaller dimension cannot reach the bound.
The operators commute with $G_x$ by transport. This
proves the assertion about actions in (F) without
assuming any Weyl relations on a fibre in advance.

## S10. Separating the invariant parts

Filter the nilpotent cone by adjoining its finitely
many orbits one by one in order of increasing dimension.
Initial segments are closed by O1–O2. In the top cycles
of $Z$ take the successive subspaces supported over
these sets. They are stable by S6. Their successive
quotients are precisely the top cycles of $Z_O$, with
the indicated action. Indeed a top component over the
adjoined orbit has a unique closure of dimension $2N$
in the total space. The closures of distinct components
remain distinct, since intersection with the open
recovers each one. Components of the previous step
supply the kernel. Restriction commutes with (T) by
restricting $x$ away from the previous closed set and
using the closed-support calculation of S6. This also
explains why one cannot discard the components of a
disconnected stabilizer.

Set $U_O=V^A$. It is nonzero since the sum of the
basis is fixed. Its tensor square is a stable subspace
of the second space of (F). The Weyl relations of S7
therefore hold on $U_O$ for the operators of S9. For
example apply the first-factor relation to $v\otimes u$
with $u\ne0$ fixed and compare the first factors. Thus
$U_O\boxtimes U_O$ occurs as a subquotient in the
regular bimodule of S8.

Over $\mathbf C$ finite group representations split by
averaging any linear retraction. The regular bimodule
contains exactly the pairs $E\boxtimes E^\vee$ once
each for irreducibles $E$. In fact restriction to the
first group has multiplicity space
$\operatorname{Hom}_W(E,\mathbf C[W])\cong E^\vee$ by
coefficient at the identity. The inverse sends $\lambda$
to $v\mapsto\sum_g\lambda(g^{-1}v)[g]$, and the second
action on this space is the contragredient. Schur's
lemma follows by taking an eigenvalue of an endomorphism,
and decomposition first for one factor and then on
the multiplicity spaces gives precisely the irreducibles
of the product. If $U_O$ had two different constituents,
fix one on the first side. The second could then be
either of two irreducibles, contrary to this list.
A repeated copy contradicts multiplicity one. Hence
$U_O$ is irreducible and self-dual. The same multiplicity
one in the whole filtration shows that $U_O$ and
$U_{O'}$ cannot be isomorphic when $O\ne O'$. Only the
invariant part of each fibre has been used.

## S11. Equality with the literal coordinate span

The top components of $M_O$ correspond to the orbitals
in the definition of [gamma](../../../CombUnipotent/Annihilator/SpringerSpace.lean).
Indeed $M_O=G\times^B(O\cap\mathfrak n)$, and by O4 the
$d$-dimensional components of the slice have closures
exactly the orbitals $Y$. They are individually preserved
by $B$ since it is connected. Their bundles are irreducible
by the surjection from the product, have the indicated
dimensions by the flag charts and cover the top. In
$M_{\overline O}$ all remaining orbits have inverse image
of dimension strictly less than $N+d$ by O1–O4. Thus
restriction identifies its top cycles with those of
$M_O$, carries the action of S6 and has basis the
classes of $G\times^B Y$.

On this basis send the class to $q_Y$. By S5 this map
is computed on any equivariant lift by taking the
degree $N-d$ moment at $(0,B)$ in $M$. Use the natural
$G$-equivariant lift of the chosen structure sheaf.
Formula (P) sends the value at the first flag to that
at $\dot s B$, which is the reflection of the value
at $B$ by S5. Exponential expansion commutes with the
Cartan action $p(h)\mapsto p(s^{-1}h)$. The output of
(T) has the prescribed support and the lower dimensional
part makes zero contribution by S5. This proves
equivariance of the ordinary top map, including on
linear combinations. Its image is precisely $\Gamma(O)$
by definition, and is nonzero by O8. By S9–S10 the
domain is simple, so this map is an isomorphism.
In particular the individual orbital polynomials are
independent, the subspace is stable and simple, and
even isomorphism of these Weyl modules implies equality
of their orbits. This proves both assertions of
[PolynomialSpringer](../../../CombUnipotent/Annihilator/SpringerSpace.lean).

For the regular orbit $d=N$ by the dense orbit and
dimension of the cone in D2–D3 and O2. Its polynomial
is constant and has trivial action. At zero $Y$ is a
point and the moment is $N!$ times the product of the
positive roots, with the sign action. A central summand
has zero coordinate on the cone and contributes no
function weights or flag directions, so the polynomials
extend by projection off it. For products the slices,
components of maximum dimension and denominators are
products, as follows from O1, O4 and the definition
of the coordinates. The first moments multiply with
the multinomial coefficient of their orders, nonzero
also for zero orders. The argument includes a torus
and the empty root system, when there is a single point
and the polynomial is one.

## S12. The application to a primitive ideal

Fix a coset $\Lambda$, its integral Weyl group $H$,
a dominant $\nu\in\Lambda$ and a primitive ideal $J$
of that character. Let $D$ be the double cell of
its live left cell by C-3.17. Take $S_D$ to be the
intrinsic least-degree type of L10. This determines
an orbit using the polynomial label alone. Namely,
for the connected support orbit $O$ of O6, O9 gives
a common nonzero vector of the two spaces
$$
                  j_H^W S_D,\qquad \Gamma(O)
$$
inside the same functions on the Cartan. The first is
simple by L10, the second by S11. Their intersection
is stable. Hence they are equal as subspaces. This
proves existence for this label and S11 gives uniqueness.
Conversely every $D$ occurs at a regular dominant
member of the coset by the live rule. The same proof
there gives existence for every such $D$, and the orbit
is independent of the chosen regular member, the live
cell and the dominant parameter whenever the latter
cell survives. For any first simple constituent in the
two-sided span, L10 gives the same type and the unique
copy in its first degree. Thus its full Weyl span has
the same label, as required in
[Corresponds](../../../CombUnipotent/Annihilator/OrbitLabel.lean).

Writing $O_D$ for this uniquely determined orbit,
$$
                 \operatorname{AV}(J)=\overline{O_D},
       \qquad \dim O_D=2(N-m_D).
$$
Both inclusions follow from the single-orbit equality
in O6 and the identification just proved. The dimension
formula is O9. This proves the orbit calculation of
C-3.26 with the constituent singled out by (3.19).
Agreement of the name “special” with the independent
Lusztig definition in C-3.22 is a separate comparison.
