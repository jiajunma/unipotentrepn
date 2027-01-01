# A positive normalization shared by the projected column tests

[JAMS A-2.1 #809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[Projected evaluation](projected-evaluation.md) ·
[Finite-cover concentration](../../../CombUnipotent/Unitary/UFPowerResult.lean) ·
[The normalized mean](../../../CombUnipotent/Unitary/UFMeanModel.lean)

## Keep the scalar orbit before evaluation

Use isometric real actions $R,S$ of $K$ on real Hilbert spaces $E,F$.
Let $x\in E$. Use continuous real linear maps
$A:E\to\mathbf R$, $B:F\to V$, $C:V\to F$. Write $P,Q$ for
the projections to the two fixed spaces, $z=Px$, $c=Az$ and
$L=BQC$. The vector $z$ itself lies in the closed real convex hull
of $\{R(k)x:k\in K\}$ by the orbit projection theorem. It is fixed
and $x-z$ is orthogonal to the fixed space. With the corresponding
identities for $Q$, the diagonal projection theorem now gives
$$
 (c,Lw)\in\overline{\operatorname{conv}_{\mathbf R}}\{
         (A(R(k)x),B(S(k)Cw)):k\in K\}
$$
for all $w$. The scalar, the vector operator and the projection
witnesses use the same $P,Q$. In particular $Lw$ has the fixed
preimage $Q(Cw)$ under $B$.

## The translated scalar tests

Assume $0\le b(k)\le1$, and that $A(R(k)x)=b(k)^m$. Suppose
$0\le a<r$, $b\le a$ off $O$, a finite set $s$ satisfies
$\forall k\,\exists h\in s,\ r<b(h^{-1}k)$, and
$8|s|a^m\le r^m$. For each $h$ use $F_h=A R(h^{-1})$.
Then $F_h(R(k)x)=b(h^{-1}k)^m$ by the group law, and $F_h(z)=c$
by fixedness. On each orbit vector the sum of the $F_h$ is at
least $r^m$ because at least one term reaches this bound and the
others are nonnegative. The inequality persists on the closed
convex hull by linearity and continuity. Thus $|s|c\ge r^m>0$,
and $c\le1$ by the same convexity argument for any individual $F_h$.
The cover of the identity ensures $s$ is nonempty. Dividing by
$|s|$ gives $8a^m\le c$. Off $O$ we have $b(k)^m\le a^m$ by
monotonicity. This proves the hypotheses and conclusion of the
finite-cover concentration lemma, including $a=0$.

## The normalized vector tests

Let $U$ be the given unitary action on a complex Hilbert space $V$.
Suppose $B(S(k)Cw)=b(k)^m U(k)w$. The map $N=c^{-1}L$ is
continuous real linear. The equality $cNw=Lw$ turns the joint
membership above into the project's normalized mean for
$t(k)=b(k)^m$, $x_w(k)=U(k)w$ and $y=Nw$. Each $Nw$ is the
evaluation of the fixed vector $c^{-1}Q(Cw)$ because fixed vectors
form a real subspace and $B$ is real linear.

Every $U(k)$ preserves norm. On the generating pairs $(t(k),t(k)U(k)w)$
the norm of the second coordinate is at most the first times $\|w\|$.
More generally the same holds with a continuous subadditive positively
homogeneous test $p$ satisfying $p(U(k)w)\le p(w)$. These closed
convex inequalities pass to the normalized pair. Division by $c$
gives $\|Nw\|\le\|w\|$ and $p(Nw)\le p(w)$. If moreover
$\|U(k)w-w\|\le\|w\|/4$ on $O$, the norm of the difference between
the second coordinate and the first times $w$ is bounded there by
$t(k)\|w\|/4$. Elsewhere it is at most $2a^m\|w\|$. The sum
of the two bounds is valid on all pairs and passes to the closed
convex hull. Dividing by $c$ gives $\|Nw-w\|\le\|w\|/2$ by
$8a^m\le c$. This also covers $w=0$.

## Application to the unitary trace peak

For a nonempty orthonormal basis of a faithful finite-dimensional
continuous unitary representation of compact $K$, take $b$ to be
the normalized trace peak. It is nonnegative, at most one, and
strictly less than one away from the identity. For any open identity
neighborhood the established peak cover supplies $a,r,s,m$ as above
with $m>0$. The inverse coefficient realization of $b^m$ supplies
the finite matrix action, row and evaluation column. Take $E$ to be
the scalar column space, $F$ the vector column space, $x=j_a(1)$
where the subscript now denotes the row, $C$ rank-one insertion,
$A$ scalar evaluation followed by real part and $B$ vector evaluation.
Restrict the two unitary column actions to real scalars. The two
translate formulas are exactly the scalar and vector hypotheses
above. The fixed vector witness gives a finite-dimensional orbit
span for every output by the column evaluation identity. A common
finite-dimensional image requires a multiplicity bound on the
specified representation. The estimate on the chosen neighborhood,
the required projection and the preceding integration in
[#808](https://github.com/jiajunma/unipotentrepn/issues/808)
remain separate at the application.

The [common image argument](common-column-image.md) uses the fixed witnesses for all inputs and supplies the finite approximation needed at each radius.
