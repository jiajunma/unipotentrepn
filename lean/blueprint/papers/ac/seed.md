# The zero-dimensional seed for algebraic pairs

[PG2](good-pairs.md#pg2-the-two-base-tests-on-arbitrary-pairs) ·
[Packet objects](../../../CombUnipotent/AC/PacketObjects.lean) ·
[Classification](https://github.com/jiajunma/unipotentrepn/issues/851) ·
[Exhaustion](https://github.com/jiajunma/unipotentrepn/issues/498)

## Objects and labels

Let $Q$ be a classical space over $\mathbb C$ with underlying space $V=0$.
Take the entire compact cover $s$ of [the matrix model](../../../CombUnipotent/AC/Module.lean),
with group $G$, projection $\pi$ and vacuum character $\omega$.
We do not require the projection to be faithful. Every $\pi(g)$ is
the identity since all endomorphisms of $V$ agree. The matrix Lie
algebra and its compact subalgebra are zero for the same reason.
The action of every Lie element on every pair is therefore zero.

Put $\delta(g)=\omega(g^{-1})$. This is a character, since the
target is commutative. In particular $\delta(g)\omega(g)=1$.
Use the set of characters $\{1,\delta\}$, identifying its two
descriptions when $\omega$ is trivial. For each character $\lambda$
in this set take the line $\mathbb C$ with $g$ acting by multiplication
by $\lambda(g)$ and the Lie algebra acting by zero. The bracket and
covariance identities both reduce to zero. To check rationality on a
vector $x$, write $\omega(g)\lambda(g)x=A+\omega(g)B$ with constant
polynomial expressions. Take $(A,B)=(0,x)$ for $1$ and $(x,0)$ for
$\delta$. In the differential test every compact tangent is zero.
The constant curve at the identity has constant vacuum value, and its
matrix coefficients and the coefficients on the line have derivative
zero. This verifies the required compatibility on the cover itself.

A stable subspace of the line containing $x\ne0$ contains every
$y=(y/x)x$. Hence the line is simple. Every compact multiplicity is
finite since the entire space of linear maps from a finite-dimensional
test object to the line is finite-dimensional. The singleton $\{1\}$
generates by complex scalar multiplication. The full kernel acts by
$\lambda$ since the projection is trivial.

## Exhaustion and distinction

Let $M$ be any nonzero simple algebraic pair. For each $x\in M$,
evaluate its two polynomial expressions at the identity matrix.
Rationality gives
$$
 K(g)x=\delta(g)A+B
$$
with $A,B$ independent of $g$. If all $K(g)$ fix a chosen nonzero
$x$, this is already a vector of character $1$. Otherwise choose $h$
with $K(h)x\ne x$. The vector $y=K(h)x-x$ is nonzero and satisfies
$$
 K(g)y=K(gh)x-K(g)x
      =(\delta(g)\delta(h)-\delta(g))A
      =\delta(g)y .
$$
This argument works even if $G$ is infinite. It uses neither a
positive form nor simultaneous diagonalization.

For either vector $y$ of character $\lambda$, its span is invariant
under $K$ and the zero Lie action. Simplicity makes that span all of
$M$. The map $z\mapsto z y$ is injective since $y\ne0$ and is
surjective by the span equality. It commutes with both actions.
Conversely an isomorphism between two scalar lines sends $1$ to a
nonzero vector on which both characters act by the same scalar. Thus
they agree at every element of the full group. Equality of characters
gives the identity isomorphism. This proves existence and uniqueness
of a label for every simple pair, including admissibility and finite
generation for the arbitrary pair by transport.

## The ideal and the prescribed kernel

The image of each Lie generator in the enveloping algebra is zero.
Since the generators generate the algebra, the range of the scalar
algebra map is the whole enveloping algebra. Any element annihilating
a nonzero module is thus a scalar that kills a nonzero vector. The
scalar is zero, so the annihilator is the zero ideal. In particular
the zero ideal is the augmentation ideal here. For an ideal $I$ and
a prescribed function $\chi:G\to\mathbb C$, the packet is nonempty
precisely when $I=0$ and $\chi$ is one of the two characters above.
Indeed testing the sector on a nonzero vector determines $\chi$ on
all of $G$. The corresponding line gives the converse. Any two
members with this same sector are isomorphic by exhaustion and
distinction. Passing to the actual quotient of pairs therefore gives
at most one class in each sector.

If the vacuum is polynomial in the projected matrix entries, it is
constant and its value at $1$ is $1$. In the genuine case the deck
element $c$ has $\omega(c)=-1$ and $c^2=1$, so $\delta(c)=-1$.
Thus the two lines are distinct, even with no nontrivial matrix
action. For a classical cover the square of the vacuum is polynomial,
hence constant one. The inverse vacuum equals the vacuum on every
element. These conclusions apply to the ordinary compact covers and
to odd powers on the metaplectic cover by the
[existing cover computation](../../../CombUnipotent/AC/ClassicalVacuum.lean).

This proves the base classification on $V=0$. A zero orbit on a
positive-dimensional space requires the component calculation in
PG2. Compact real groups of real rank zero can also have $V\ne0$.
The construction of a positive invariant form and its realization on
the specified real group are separate steps.

## The disjoint union of the actual sectors

At the zero ideal let $\mathcal P$ be the disjoint union over all
functions $\chi:G\to\mathbb C$ of the quotients
$\operatorname{PacketClass}(0,\chi,s)$. Every simple pair belongs to
this union up to isomorphism by the classification and transport of
membership. Distinct indices cannot split a single isomorphism class.
Indeed, transport the first sector condition to the second pair. On a
nonzero vector the two scalars now agree at every $g$, because all of
$G$ lies over the identity.

Send a label to its character and the class of its scalar line. Equality
of two such images implies equality of their first coordinates, hence
of the labels. Given a point of $\mathcal P$, the nonempty criterion
says that its index is a label. At that index the quotient is a
subsingleton, so this label maps back to the given point. This proves
a bijection with the actual quotient in each sector and includes all
simple pairs. For each ideal and each eligible sector, choose the member
given by the nonempty criterion. Every class equals its class by the
same subsingleton argument. All other sectors are empty.

On the linear cover, in every integral power, $\delta=1$. The map from
a one-element type that picks the trivial label is bijective because
both alternatives in the description of a label give $1$. On the
metaplectic cover at an odd power, evaluate at the deck transformation.
Its square is the identity and its vacuum value is $-1$, so $\delta$
is not the trivial character. The two Boolean values pick $1$ and
$\delta$ respectively. This map is injective by the distinction at the
deck transformation and surjective by the definition of a label. Its
composite with the preceding bijection identifies both classes with
their actual sectors. By the square computation the second character
is precisely the vacuum. In particular the genuine sector has exactly
one class at the zero ideal, and none at any other ideal.
