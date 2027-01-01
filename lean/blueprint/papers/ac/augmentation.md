# Augmentation packets and the full compact action

[PG2](good-pairs.md#pg2-the-two-base-tests-on-arbitrary-pairs) ·
[Matrix action](../../../CombUnipotent/AC/Annihilator.lean) ·
[Actual quotient](../../../CombUnipotent/AC/PacketForms.lean) ·
[#852](https://github.com/jiajunma/unipotentrepn/issues/852) ·
[#498](https://github.com/jiajunma/unipotentrepn/issues/498)

## The ideal test on arbitrary pairs

Fix a complex classical space $Q$, its Lie algebra $\mathfrak g$
of skew endomorphisms and a compact cover $s$ with full group $G$.
Let $\epsilon:U(\mathfrak g)\to\mathbb C$ be the algebra map induced
by the zero Lie homomorphism and let $J=\ker\epsilon$. Its value
on every Lie generator is zero, and it takes $1$ to $1$. In particular
$J$ is proper. For an algebra map between two enveloping algebras
that sends each Lie generator to a Lie generator, the second
augmentation composed with the map agrees with the first on every
generator. The universal property gives equality of the maps, hence
the first kernel is the inverse image of the second. This is the
comparison test for the [coordinate calculation](../../../CombUnipotent/Theory/JAMSMatrixAugmentation.lean)
in [#587](https://github.com/jiajunma/unipotentrepn/issues/587).
It still requires an actual identification of the Lie generators for
each coordinate model.

For an algebraic pair $M$ with Lie action $D$ and integrated algebra
action $d$, each generator acts as $D(X)$. Thus $J$ annihilates $M$
only if $D=0$. Conversely, if $D=0$, both $d$ and the scalar action
through $\epsilon$ vanish on the generators. Again they are equal.
Every element of $J$ therefore annihilates $M$. When $M$ is nonzero
evaluate on a nonzero vector. Any element annihilating $M$ has
augmentation zero, proving equality of the annihilator with $J$.

If $D=0$ and a finite list generates the pair under the Lie action,
its complex span is stable under every Lie element because zero is
in the span. Hence that span is the entire carrier. Conversely a
finite-dimensional carrier has a finite spanning family, which
generates under the Lie action. It is admissible because every space
of compact intertwiners from a finite-dimensional test module sits
inside a finite-dimensional space of linear maps. A subspace invariant
under the full compact group is automatically Lie stable. Consequently
packet membership at $J$ means precisely zero Lie action, finite
dimension, nonzero simplicity for the full compact action and the
specified sector on $\ker(s.\mathrm{rep})$. No commutation assumption
has entered this criterion.

## Scalar action and lines

Now suppose the operators of the full compact group commute on a
member. One sufficient test is that each commutator $g h (h g)^{-1}$
lies in the projection kernel and has prescribed value one. It acts as
the identity by membership. Multiplication by the operator at $h g$
then proves commutation. This test applies in particular to an abelian
group, and uses the actual action of the covering kernel.

For each $g$ separately, choose an eigenvalue of $K(g)$ on the
nonzero finite-dimensional complex carrier. Its eigenspace is nonzero.
Every $K(h)$ preserves it by commutation. By compact simplicity it is
the whole carrier, so $K(g)$ acts by a scalar $\lambda(g)$. Testing on
a fixed nonzero vector shows that this scalar is uniquely determined.
The unit and product identities of $K$ give $\lambda(1)=1$ and
$\lambda(g h)=\lambda(g)\lambda(h)$. On the projection kernel this
scalar must be the prescribed one, by the same cancellation. For any
nonzero $x$, its span is stable under all these scalar operators and
is therefore the whole space. Thus $z\mapsto z x$ is a linear
isomorphism and intertwines both actions.

Use as parameters the characters $\lambda:G\to\mathbb C$ that pass the
following tests. Multiplication by $\lambda$ on the line has rational
matrix coefficients with the given two vacuum terms. For every compact
tangent take a curve through the identity with the prescribed matrix
velocity, continuous vacuum there and zero derivative for every
coefficient on the line. Finally require the given value on the
projection kernel. These tests use neither a member of the packet nor
a Hermitian form.

For such a character let the Lie algebra act by zero and let $G$ act
by the stated multiplication. The bracket and covariance laws are zero
identities. Rationality and differential compatibility are exactly the
first two tests. The line is simple, since a subspace containing
$x\ne0$ contains every $y=(y/x)x$. Its dimension, zero action and
kernel values give membership by the criterion above. Conversely, for
the character recovered from a member, transport the rational
expressions through the inverse linear isomorphism constructed above.
Postcomposition by a linear map preserves expressions. Take the
same compact curves as on the original member, with the coefficient
functional on the line composed with the inverse isomorphism.
The vanishing differential gives precisely the second test. Thus every
member with commuting image is obtained from a parameter.

An isomorphism between lines takes $1$ to a nonzero vector on which
both actions give the same scalar for every $g$. Cancellation gives
equality of the characters. The converse is immediate by the identity.
The map from labels to the actual sector quotient is therefore injective.
It is onto when the image commutes on every member. In particular,
the commutator test gives this conclusion without a chosen
representative. No connectedness of $G$ has been assumed. In the
nonabelian case, the geometric task is to kill the connected compact
directions and determine the remaining component characters.
