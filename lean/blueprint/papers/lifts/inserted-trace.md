# The initial ideal from diagonal traces with an inserted word

[A-2.1](../THEOREM21.md) · [#382](https://github.com/jiajunma/unipotentrepn/issues/382) · [#383](https://github.com/jiajunma/unipotentrepn/issues/383) · [#384](https://github.com/jiajunma/unipotentrepn/issues/384) · [#386](https://github.com/jiajunma/unipotentrepn/issues/386)

This gives the leading vector needed in [E3](../parabolic/trace.md)
directly from the diagonal [list identity](../../../CombUnipotent/Howe/WeylListTrace.lean)
and [cyclicity](../../../CombUnipotent/Howe/CentralFunctional.lean).
The alternative [Q1–4](../ac/shift.md) use right vector fields in
a regular conjugation chart. Here all derivatives before passage
to symbols are Cartan derivatives. In the other directions a
commutator lowers the length required for the recursion.

## I186. One formal variable and independent Cartan entries

Take the matrix Lie algebras of Z2 or a finite direct sum, with
Cartan $\mathfrak h$ of dimension $r$. Let $u$ be its generic
element over $K=\mathbf C(u_1,\ldots,u_r)$, with all its chosen
coordinates independent. On
$$
 \mathcal F=\mathbf C(h_1,\ldots,h_r,q_1,\ldots,q_r)
$$
use the derivations $\nabla_i h_j=\delta_{ij}$ and
$\nabla_i q_j=\delta_{ij}q_j/2$. For a diagonal direction $H$
write $\nabla_H=\sum H_i\nabla_i$ and use $\partial_H$ on $K$
for ordinary differentiation of $u$. There is an embedding
$$
 \iota:\mathcal F\longrightarrow K((t)),\qquad
      h_j\longmapsto t u_j,\qquad q_j\longmapsto\exp(tu_j/2).
$$
It carries $\nabla_H$ to $t^{-1}\partial_H$, with differentiation
of coefficients and $t$ fixed. This follows on the generators
and hence by the product and quotient rules.

For injectivity first take Laurent polynomials in $q$ with
polynomial coefficients in $h$. A nonzero coefficient stays
nonzero at $tu$ since its homogeneous terms give separate
powers of $t$. Different exponent vectors $a$ give distinct
frequencies $\beta_a=\sum a_i u_i/2$ in $K$. For any finite
relation over $K[t]$ let $B$ bound its polynomial degrees.
Fix $a$ and apply
$$
   \prod_{c\ne a}(d/dt-\beta_c)^{B+1}
$$
over the remaining frequencies. This kills each of their
terms. After removing $\exp(t\beta_a)$ the operator on the
chosen coefficient is a product of invertible maps on
polynomials of degree at most $B$. Each has a nonzero scalar
part and a nilpotent derivative, with inverse given by a
finite geometric sum. This proves injectivity and permits
passage to fractions. The argument includes an empty
Cartan with both coefficient fields equal to $\mathbf C$.

For $b\in\mathbf C^r$, $\xi\in(\mathbf C^\times)^r$ define
$S(h_i)=h_i+b_i$, $S(q_i)=\xi_i q_i$. This is an automorphism
of $\mathcal F$ commuting with the $\nabla_i$. If
$\xi^{2\alpha}=1$ on all roots, $S$ fixes
$q^{-2\alpha}-1$ for each root. These are nonzero, with
images under $\iota$ of order one and first coefficient
$-\alpha(u)$. This uses the actual roots, including the
individual long roots of the symplectic algebra. No regular
value of a specialized $u$ has to be chosen.

## I187. A recursion using cyclicity

Let $\tau$ be the normalized cyclic functional of Z1 on
$U=U(\mathfrak g)$. Let $J$ be any two-sided ideal killed
by $\tau$. Assume that the diagonal series
$\sum_{n\ge0}t^n\tau(u^n)/n!$ is $\iota(F_1)$ for some
$F_1\in\mathcal F$. This is precisely what [I182–183](confluent-trace.md)
give for a half-integral list, since all exponentials there
are Laurent monomials in $q$ and the denominator is nonzero.

For every $a\in U$ there is a unique $F_a\in\mathcal F$ with
$$
   \iota(F_a)=\sum_{n\ge0}\frac{t^n}{n!}\tau(u^n a).
$$
Extend $\tau$ linearly over $K$ in this formula. The map
$a\mapsto F_a$ is complex linear and zero on $J$. For a
Cartan letter $H$ and a root letter $X$ of root $\alpha$,
its recursions are
$$
 F_{Ha}=\nabla_H F_a,\qquad F_{[H,a]}=0,\qquad
 (q^{-2\alpha}-1)F_{Xa}=F_{[a,X]}.                           \tag{3}
$$

Indeed the first formula follows by differentiating $u^n$
in the commuting Cartan. Cyclicity and $[H,u]=0$ give the
second. For the third, $Xu=(u-\alpha(u))X$, so
$X e^{tu}=e^{-t\alpha(u)}e^{tu}X$ coefficientwise.
Cyclically moving the final $X$ of $e^{tu}aX$ to the front
therefore gives $e^{-t\alpha(u)}\tau(e^{tu}Xa)$ after
applying the trace. Subtract $\tau(e^{tu}Xa)$. This checks
all three equalities first on the defining series.

Induct on the word filtration. To handle $Xa$ with $a$
of filtration at most $j$, $[a,X]$ also has filtration at
most $j$ by the derivation rule on letters. Its series is
already in the image. Divide by the indicated nonzero
element of the field. The Cartan recursion works at the
same step. The letters span, and uniqueness by I186 makes
the result independent of all word expressions, including
sums of words of different lengths. For $a\in J$ every
$u^n a$ lies in the scalar extension of $J$, so the series
vanishes. This argument does not require that $J$ be a
tensor product for a direct sum of Lie algebras.

Consequently $G_a=\iota(SF_a)$ is still linear in $a$ and
zero on $J$. It satisfies (3) with $\nabla_H$ replaced by
$t^{-1}\partial_H$ and $q^{-2\alpha}-1$ by
$e^{-t\alpha(u)}-1$. The same substitution acts on every
word **after** passing to the rational functions. There
is no substitution of a nonzero constant into a general
infinite series.

## I188. The coefficient on each symbol space

Use one such $S$ throughout. Write $-d$ for the actual order
of $G_1$, which exists since $\tau(1)=1$ and both maps are
injective. For $a\in U_j$,
$$
 G_a\in t^{-d-j}K[[t]],\qquad
 L_j(\sigma_j a)=[t^{-d-j}]G_a .
$$
For the order bound induct on $j$ from the unit. The Cartan
recursion differentiates coefficients and divides by $t$.
The root recursion uses a commutator of the preceding length
and a divisor of order one. Thus both cost at most one
order. If $a\in U_{j-1}$ the displayed coefficient vanishes,
so $L_j$ is well defined on $\operatorname{Sym}^j\mathfrak g$
by PBW. Put $L(\sum_j P_j)=\sum_j L_j(P_j)$ for the
finite homogeneous decomposition of each polynomial. In particular
$L(1)\ne0$.

For homogeneous $P$ of degree $j$ and the letters of (3),
$$
 \begin{aligned}
 L(HP)&=\partial_H L(P),&
 L(\operatorname{ad}(H)P)&=0,\\
 \alpha(u)L(XP)&=L(\operatorname{ad}(X)P),&
 \sum_i u_i\partial_{u_i}L(P)&=(-d-j)L(P).
 \end{aligned}                                               \tag{4}
$$
For the root equation the leading divisor is $-\alpha(u)t$,
and the symbol of $[a,X]$ in degree $j$ is
$-\operatorname{ad}(X)P$ by Leibniz on a product of letters.
Both minus signs are needed. The formulas hold even if any
displayed coefficient is zero. For homogeneity every Laurent
coefficient of degree $l$ of any $\iota(F)$ has degree $l$
in $u$. This follows from replacing $u$ by $c u$ and $t$
by $ct$ on the two sides of the substitution, with a new
indeterminate $c$. Differentiate the resulting identity
at $c=1$.

Every homogeneous element of $\operatorname{gr}J$ has a lift
of its degree in $J$, so $L$ kills the whole initial ideal.
In particular
$$
             L(PQ)=0\qquad(P\in\operatorname{Sym}\mathfrak g,
                                \ Q\in\operatorname{gr}J).
                                                               \tag{5}
$$
One can take a product of lifts and use its coefficient at
their summed degree. This also proves (5) for the ideal
generated by the homogeneous symbols. The annihilation
is needed on all multiples.

## I189. The Weyl module on the linear dual

Put $B=\operatorname{Sym}\mathfrak g$ and
$M=\operatorname{Hom}_{\mathbf C}(B,K)$. For a letter
$Y\in\mathfrak g$ and a covector $\ell\in\mathfrak g^*$ let
$\delta_\ell$ be the derivation of $B$ given by
$\delta_\ell(Y)=\ell(Y)$. Regard the generic Cartan element
$u$ as an element of $K\otimes\mathfrak g$. Define operators
on $M$ by
$$
 (D_Y v)(P)=v(YP),\qquad
 (Z_\ell v)(P)=\ell(u)v(P)+v(\delta_\ell P).                   \tag{6}
$$
The $D$ commute by commutativity of $B$. The $Z$ commute
since the contractions commute on generators, hence on $B$,
and the scalar terms commute with precomposition. Moreover
$$
 ([D_Y,Z_\ell]v)(P)
       =v(\delta_\ell(YP))-v(Y\delta_\ell P)=\ell(Y)v(P).
$$
These are the Weyl relations with $Z_\ell$ the coordinate
multiplications. In particular no derivative of the field
$K$ is used to define (6).

Let $Y_i$ be a basis of Cartan and root letters, $\ell_i$
the dual basis. Take the vector $L$ of I188. For any linear
endomorphism $A$ of $\mathfrak g$ let $A_B$ be the derivation
extending $Y\mapsto AY$. Direct substitution gives
$$
 \left(\sum_i Z_{\ell_i} D_{A Y_i}L\right)(P)
    = L((Au)P)+L(A_B P).                                     \tag{7}
$$
Here and only for evaluation with scalar coefficients, extend
$L$ by $K$-linearity to $K\otimes B$. The identity uses
$\sum_i (AY_i)\delta_{\ell_i}=A_B$ on letters. For $A=1$
and $P$ homogeneous of degree $j$ the first term is
$\sum u_i\partial_{u_i}L(P)$ by (4), with only Cartan
entries in this sum. The second is $jL(P)$. Their sum is
$-d L(P)$. For $A=\operatorname{ad}(H)$ both terms vanish.
For $A=\operatorname{ad}(X)$ the first term is
$-\alpha(u)L(XP)$, cancelling the second by (4).
This gives zero for every infinitesimal conjugation by
linearity. Finally $(Q(D)L)(P)=L(QP)=0$ for every
$Q\in\operatorname{gr}J$ by (5). This is a single nonzero
vector for all the constant coefficient equations, including
mixed equations on a product.

## I190. Application to the actual ideal

Let $J$ be a proper ideal over the half-neutral invariant
character, and choose either extension at a split central value.
Use [E1](../parabolic/trace.md) to take its stable core
$J_0$. This preserves the dimension of the PBW zero set.
The trace associated to the chosen extension kills $J_0$.
For an ideal already over the full central character one can
apply Z1 directly to $J$. In either application the initial
zero set is nilpotent by the invariant power traces.

Apply [I182–185](confluent-trace.md) to the diagonal
trace. Fix the resulting single phase and translation.
With $N$ positive roots, the numerator coefficient of
degree $D$ identified there gives $d\ge N-D$ for the
actual order $-d$ of $G_1$. Use [L2–4](../ac/order.md)
to compute $D=N-\dim\mathcal O/2$. By I187–189 the
Weyl vector for $J_0$ meets precisely the hypotheses of
[U4](../ac/euler.md), so
$$
   \dim V(\operatorname{gr}J)
    =\dim V(\operatorname{gr}J_0)\ge 2d\ge\dim\mathcal O .
$$
For a product the diagonal trace on the unit factors by E1
and the multinomial formula. Its orders add in the common
variable $t$, using independent Cartan entries. Equations
(3)–(7) concern the direct sum and the **given** ideal.
The open nilpotent orbit in U1 is a product, its tangent
and normal spaces split, and the element giving dilation
in U2 is the tuple of the individual elements. The last
nonzero layer is taken once for the full ideal. These facts
give the same Euler estimate. For an empty algebra the
unit and its functional give the result with $d=0$.
The dimension estimate alone selects no orbit component.
