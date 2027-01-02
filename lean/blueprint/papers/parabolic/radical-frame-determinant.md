# The real determinant in a specified frame of the radical

[JAMS Proposition 9.5](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[The parabolic measure](product-modulus.md) ·
[The normalized action](power-normalization.md) ·
[The differentiated frame](../../../CombUnipotent/LeviExtension/InducedFrameSection.lean)

## Conjugation by a radical element

Use the actual real subspaces $X,Z$ in the defining complex matrix
space, of grades one and two respectively for levels between $-1$
and $1$. Assume $\tfrac12[x,y]\in Z$ for $x,y\in X$. Write
$E(y,v)=y+v$ and $n(x,u)=1+x+u+\tfrac12x^2$. For fixed $x\in X$
the linear map $T_x:X\to Z$ is twice the given half bracket in its
second variable, hence $T_xy=xy-yx$. On $X\times Z$ put
$$
 R_T(y,v)=(y,Ty-v),\qquad
 U_T=R_T R_0,\qquad U_T(y,v)=(y,v+Ty).
$$
Each $R_T$ is an involution, so the square of its real determinant
is one. Multiplicativity gives $|\det U_T|=1$ including when one or
both spaces have dimension zero.

The corner $u+\tfrac12x^2$ is of grade two. A product of any two
terms in the positive grades reduces to the product of their
grade one terms, since all grades above two vanish. Consequently
$$
 \begin{aligned}
 n(x,u)E(y,v)&=y+v+xy,\\
 E(y,v+T_xy)n(x,u)&=y+(v+xy-yx)+yx=y+v+xy .
 \end{aligned}
$$
This proves the conjugation relation without choosing an inverse
branch for the lifted radical.

## The product of the two actions

Let $d,r$ be matrices with $rd=1$, and suppose the given real
linear equivalence $A$ of $X\times Z$ acts on both coordinates by
$Y\mapsto dYr$. Then $E(Aw)d=dE(w)$ by distributivity and $rd=1$.
Set $F=dn(x,u)$ and take $J$ with $FJ=1$. For every $w$ the
preceding identities give
$$
 F E(w) = d E(U_{T_x}w)n(x,u) = E(AU_{T_x}w)F .
$$
Multiplication on the right by $J$ gives the two-sided action.
Thus the real determinant of the coordinate map has absolute value
$|\det A|$.

Fix a real basis $b$ of $X\times Z$ for which $N_j=E(b_j)$ satisfy
$\operatorname{Re}\operatorname{tr}(N_i^\dagger N_j)=\delta_{ij}$.
The functional $w\mapsto
\operatorname{Re}\operatorname{tr}(N_i^\dagger E(w))$ is real
linear. On each basis vector its value is the $i$th coordinate,
so it is the $i$th coordinate on the whole space. Therefore the
matrix with entries
$\operatorname{Re}\operatorname{tr}(N_i^\dagger F N_j J)$
is the matrix of $AU_{T_x}$ in $b$. Its determinant is the
determinant of that endomorphism, with the same absolute value as
$\det A$. For an empty basis the matrix determinant is one.

## The lifted power chart

Take the projected matrix representation $\rho$ and the chart
$q$ from the product calculation, with the specified lifts and
actions. At $p\in P$ write $(t,a)=q^{-1}p$. Then
$p=t\,\mathrm{radicalPower}(w,k,a)$. The positive integer $k$ and
the projection formula on the actual grade spaces give
$\rho(p)=\rho(t)n(a_1,a_2)$. The adjoint $s(\rho(t))$ is a left
inverse of $\rho(t)$ by the diagonal condition. The two component
formulas for $A(t)$ are exactly the required sandwich action.
Finally $\rho(p)\rho(p^{-1})=1$ by multiplicativity. Apply the
frame computation and the real modulus identity for this
decomposition. This proves
$$
 D.\delta(p)=
 \left|\det\bigl(\operatorname{Re}\operatorname{tr}
 (N_i^\dagger \rho(p) N_j \rho(p^{-1}))\bigr)_{ij}\right|.
$$
Substitution along any parabolic curve gives the required
punctured equality in the section derivative. The argument takes
the frame as given. Choosing such frames for each group, identifying
the specific parabolic derivatives and obtaining the full weak
cycle formula are additional steps.

## Substitution in the compact section derivative

Use the full hypotheses on the power chart and the two Haar
measures of the ambient group and compact subgroup from
[the normalized action](power-normalization.md). Choose its
decomposition $D$ once, together with its chart and action.
Its construction uses no inducing module. In the preceding formula
the grade identities follow by the defining equivalences for $X,Z$,
and the left inverse of the projected diagonal matrix follows
from the defining equivalence for $L$. The action on both coordinates
is the sandwich action by the chart theorem. Applying the formula
at every $p$ gives the frame expression for $D.\delta$
simultaneously, before the choice of section.

Fix any inducing action, ambient action, sections for $D$, Levi law
and $k\in K$. Assume the punctured factorization
$k^{-1}g(t)=p(t)c(t)k^{-1}$ with $p(0)=1$ and the following jets.
The ambient orbit of $y$ has value $y$ and velocity $z$.
For the inverted section value $f$ of $y$, the compact term
$f(kc(t)^{-1})$ has value $f(k)$ and velocity $u$.
The inducing action of the Levi image of $p(t)$ on $f(k)$
has value $f(k)$ and velocity $w$. Require continuity of the
normalized operator on the joint variable at $(0,u)$.
Suppose the entries of $\rho(p(t))$ and $\rho(p(t)^{-1})$
have respective velocities $U,-U$ at zero, with $B-U$
skew Hermitian. Both matrices start at the identity by $p(0)=1$
and multiplicativity. The simultaneous determinant equality
supplies the punctured modulus hypothesis in
[the section frame theorem](../../../CombUnipotent/LeviExtension/InducedFrameSection.lean).
All other inputs there are precisely the data above. It gives
$$
 f_z(k)=u+\left(w+\tfrac12\operatorname{Re}
  \operatorname{tr}\left(B\sum_j(N_jN_j^\dagger-N_j^\dagger N_j)\right)
  f(k)\right).
$$
The same $D$ works for every such section. This step supplies the
modulus identity within the derivative. The stated jet, continuity
and factorization hypotheses still need verification for the
intended concrete sections.

[The two grades](radical-orthonormal.md) give one orthonormal frame for all section jets.
