# The product chart above the real parabolic

[JAMS A-9.5 #689](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[Factorization](levi-diagonal.md) · [The power lift](radical-power.md) ·
[The diagonal action](levi-action.md)

## L5. Two readings on matrix space

Use the three levels $-1,0,1$, with no nonemptiness requirement.
Keep the real structure $C$ and adjoint $s$ from the factorization.
They are real linear, fix the identity and preserve matrix grades.
The former preserves multiplication and the latter reverses it.
Write $B_j$ for extraction of grade $j$ and put
$$
 T(y)=\tfrac12(y-s(y)),\qquad
 F(p)=T(s(B_0(p))p),\qquad
 R(p)=(B_1(F(p)),B_2(F(p))).
$$
Each $B_j$ is real linear by the addition and scalar identities for
block extraction. The map $T$ is also real linear. These linear
maps are continuous in finite dimensions. Thus $F$ is continuous
by continuity of matrix multiplication and $R$ is continuous as
a pair of continuous maps on the full matrix space.

Suppose $p=d\,n(x,z)$, where $d$ is a real diagonal isometry and
$x,z$ belong to the real skew slices of grades one and two. The
[factor reading](levi-diagonal.md) gives $B_0(p)=d$ and $F(p)=x+z$.
Since the two projections are the identity on their own grades
and vanish on the other, $R(p)=(x,z)$. On matrices with $B_0(p)=1$
the formula reduces to the two linear readings of $T(p)$. For
general $p$ these readings of $F(p)$ use also the diagonal. The
grade spaces here keep the entire skew matrices, including both
adjoint entries in grade one.

## L6. The inverse on every sheet

Let $\rho:H\to M$ be a continuous group homomorphism to the
multiplicative matrix monoid. Take subgroups $L,P$ in $H$ whose
memberships are exactly the conditions that the image is a real
diagonal isometry, respectively a real upper isometry. Write $X,Z$
for the full real skew subspaces in grades one and two, $E=X\times Z$.
Suppose $w:E\to H$ is continuous with $\rho(w(a))=n(a)$ in the
matrix chart. Neither the injectivity of $\rho$ nor a choice of
sheet for the group element being factored is required.

For $p\in P$ use the factorization of $\rho(p)$. The two components
of $R(\rho(p))$ belong to $X,Z$ by L5. They therefore define a
point $a(p)\in E$. The map $a$ is continuous by the subspace and
product topologies. The same factorization gives
$\rho(p)=d\rho(w(a(p)))$ with $d$ a real diagonal isometry.
Multiplying on the right by $\rho(w(a(p))^{-1})$ shows that
$p w(a(p))^{-1}\in L$. Conversely for $g\in L$ and $b\in E$,
the matrix product $\rho(g)n(b)$ is a real upper isometry by
the forward factorization. Thus $g w(b)\in P$ and L5 gives
$a(g w(b))=b$, using equality of both subtype coordinates.

The two maps
$$
 (g,b)\longmapsto g w(b),\qquad
 p\longmapsto\big(p w(a(p))^{-1},a(p)\big)
$$
are continuous by multiplication, inversion and the subspace
topologies. They are inverses by the last reading formula and
cancellation inside $H$. Hence the chart is a homeomorphism with
these forward values, without losing a component or covering sign.

## L7. Apply the central power construction

Assume the identity fibre of $\rho$ is central and killed by a
given positive integer $k$. Take pointwise lifts of the chart and
continuous local lifts at every point. Suppose the half bracket of
two elements of $X$ belongs to $Z$. The grade conditions on $X,Z$
follow from their defining slices. Thus the [power construction](radical-power.md)
at exponent $k$ gives the required projection and continuity for
$w$. Apply L6. This does not assume a continuous global choice of
the original lifts. It also covers a zero grade-one subspace or a
zero corner.

To apply the measure computation to the specified groups one must
still realize the subgroups and cover in the chosen frames, verify
the translation formulas and determine the concrete determinants.
No weak associated-cycle multiplicity follows from the existence
of the chart alone.

[The two translations](product-translations.md) use the same chart and distinguish the two shifts.
