# Comparing the two actions on a coordinate ball

[The original action, chapter 30](../../src/chapters/written_givenform.tex) ·
[The positive quotient](forms.md) ·
[Its unitary completion](polar.md) ·
[#810](https://github.com/jiajunma/unipotentrepn/issues/810)

We prove (UF2) locally by the maximum principle applied to
two successive sums of squares. This gives a factorial bound
on the difference of the two scalar coefficients at once.
Only a compact coordinate ball is used. The argument works
before any growth bound on those coefficients, and before
continuity of the quotient map in the original topology.
We use moderate growth later to obtain the global seminorm
in (UF1).

## L1. Right derivatives of a family indexed by a pair

Let a real Lie group have a compact subgroup $K$ and a real
Lie basis $Y=(K_1,\ldots,K_l,P_1,\ldots,P_s)$ as in (UH1).
Thus the compact letters are orthonormal for the negative
of an invariant form and the complementary ones for the
form itself. Put
$$
 Z=\sum_a P_a^2-\sum_b K_b^2,\qquad
 D_X f(g)=\left.\frac d{dt}\right|_0 f(g\exp(tX)),\qquad
 \Delta=\sum_i D_{Y_i}^2 .
$$
Take a complex pair module $M$ on which $Z$ acts by a fixed
scalar $c$. Suppose given a linear family of smooth complex
functions $v\mapsto f_v$ on the group, satisfying
$D_X f_v=f_{Xv}$ for all real letters and all $v\in M$.
No injectivity of this family is needed. Fix a nonzero
finite-dimensional compact-stable subspace $W\subset M$
with basis $w_a$. Such a space contains any given nonzero
vector by compact finiteness. Form the array $U_j$ of
functions
$$
        f_{Y_{i_1}\cdots Y_{i_j}w_a}
          \quad (i_1,\ldots,i_j,a),\qquad
        A_j=|U_j|^2 .
$$
Here the squared norm is the sum of the absolute squares
of **all** entries with repetitions. With the empty word
this gives $U_0=(f_{w_a})_a$. Then
$$
 \sum_i|D_{Y_i}U_j|^2=A_{j+1},\qquad
 \Delta U_j=c U_j+2\sum_b D_{K_b}^2 U_j.                     \tag{L1}
$$
The first equality prepends a letter, and the second uses
the scalar action on the resulting vectors of $M$.

For each compact letter $K_b$, the array $D_{K_b}U_j$
is obtained from $U_j$ by a fixed matrix of norm at most
$C_b(j+1)$, uniformly in the point of the group. Indeed
move $K_b$ to the right across the word. There is one
term acting by its matrix on $W$, and one term in each
position acting by the bracket matrix on the Lie basis.
Each of the $j+1$ matrices changes just one index. Its
norm on the entire array is bounded by the corresponding
fixed matrix norm, by summing the squared estimate with
the other indices held fixed. Transposing a coefficient
matrix has the same bound, or use its finite sum of squared
entries for a bound on the squared norm. Thus
$|D_{K_b}^2 U_j|\le C_b^2(j+1)^2 |U_j|$ by applying that
constant matrix twice. In particular this argument does
not require an estimate in a function-space norm.

## L2. Two differential inequalities for the arrays

Write $\nabla f=(D_{Y_i} f)_i$, just a list of directional
derivatives. On the whole group, for some fixed $C_0$,
$$
  |\nabla A_j|\le 2\sqrt{A_j A_{j+1}},\qquad
  \Delta A_j\ge 2 A_{j+1}-C_0(j+1)^2 A_j .                  \tag{L2}
$$
The first estimate is Cauchy–Schwarz on each derivative
of the sum of squares followed by (L1). For the second,
the product rule gives $2 A_{j+1}$ and twice the real
part of the pairing of $\Delta U_j$ with $U_j$. Apply
(L1) and the constant matrix bounds. One can take
$C_0=2|c|+4\sum_b C_b^2$. No division by $A_j$ occurs.

Work on a closed unit ball in smooth coordinates whose
closure lies in one chart, rescaling and translating the
coordinates as necessary. Put $\rho=1-|x|^2$ there.
It vanishes on the boundary, lies between zero and one
and has bounded $|\nabla\rho|$ and $|\Delta\rho|$ by
compactness. Put $F_j=\rho^{2j}A_j$, with $F_0=A_0$.
At every interior point,
$$
         \rho^2\Delta F_j\ge
                   F_{j+1}-C(j+1)^2 F_j                    \tag{L3}
$$
for a single $C\ge1$. Indeed the contribution of
$\Delta A_j$ is at least $2F_{j+1}-C_0(j+1)^2 F_j$.
For $j>0$ the second derivative of the power contributes
a nonnegative term from $|\nabla\rho|^2$ and a term bounded
below by $-2j|\Delta\rho| F_j$. The absolute cross term
is bounded by
$$
 8j|\nabla\rho|\sqrt{F_j F_{j+1}}
 \le F_{j+1}+16j^2|\nabla\rho|^2 F_j .
$$
This proves (L3), also for $j=0$ directly by (L2).

## L3. One maximum for adjacent orders

Let $M_j=\max F_j$ on the closed ball. For each $j\ge0$
take a point maximizing
$$
            Q=F_{j+1}+(C+1)(j+2)^2 F_j .
$$
At a boundary maximum $F_{j+1}=0$. At an interior
maximum $\Delta Q\le0$ by the second derivative test
along every curve $g\exp(tY_i)$. Applying (L3) twice,
at that point we have
$$
 0\ge F_{j+2}+(j+2)^2 F_{j+1}
          -C(C+1)(j+2)^2(j+1)^2 F_j .
$$
Hence in either case $F_{j+1}$ at the maximizing point
is at most $C(C+1)(j+1)^2 M_j$. Since $M_{j+1}\le\max Q$,
$$
 \begin{split}
   M_{j+1}&\le (C+1)(C+4)(j+1)^2 M_j,\\
   \sqrt{M_j}&\le \sqrt{M_0}\,D^j j!,
       \qquad D=\sqrt{(C+1)(C+4)}.                           \tag{L4}
 \end{split}
$$
The two-order maximum is necessary for this inference.
A maximum of $F_j$ alone would control $F_{j+1}$ only
at that particular point.

For $v=\sum v_a w_a$, write $|v|$ for the Euclidean norm
of these coefficients and $|X|$ for the norm in the
chosen Lie basis. Wherever $\rho\ge\delta>0$ in the ball,
expanding $X^j$ and applying Cauchy–Schwarz to the array
gives
$$
           |D_X^j f_v(g)|
       \le |v|\sqrt{M_0}\,(D|X|/\delta)^j j! .              \tag{L5}
$$
Indeed the sum of squares of the coefficients of the
expansion is $|v|^2 |X|^{2j}$ even though the letters
need not commute. The case $X=0$ follows separately
by constancy.

## L4. Uniqueness from the compact values

Assume also that $f_v(k)=0$ for all $v\in M$ and $k\in K$,
and that every $g$ is of the form $k\exp X$ with $X$ real.
Then $f_v=0$ for every $v$. To see this fix $v\ne0$, its
finite compact span $W$, $k$ and $X$. The function
$t\mapsto f_v(k\exp(tX))$ has $j$-th derivative
$D_X^j f_v(k\exp(tX))$. About any point of this line
one can fit a closed coordinate ball as in L2, and a short
closed interval of the line lies inside $\rho\ge\delta>0$.
By (L5) the Taylor remainder after order $m-1$ is bounded
there by
$$
        |v|\sqrt{M_0}\,(D|X|\,|t-t_0|/\delta)^m .
$$
This follows from the integral remainder, or the scalar
real remainder after applying a real unit functional on
$\mathbf C$ attaining the norm of the error. It tends
to zero on a short enough interval. The set of points
where all derivatives vanish is closed by continuity
and open by this estimate. It contains zero since each
derivative there is $f_{X^j v}(k)=0$. Connectedness of
the line gives equality at $t=1$, as required. Each
component is handled from its own compact elements.
In dimension zero the stated factorization gives $G=K$
and the conclusion is immediate.

## L5. Applying the comparison to the quotient in (2.2)

Let $F$ have the given smooth action $\pi$ in (2.2),
$M=F_K$, and let $r:M\to S$ be the chosen simple quotient
with a positive pair form. Use [M0–8](trace-finiteness.md) and [I21–23](theorem21-input.md)
for the finite multiplicities, scalar action of $Z$ on
$M$ and the identification of the prescribed derivatives.
Use [I5](polar.md) for the unitary action $U$ on the
completion $\mathcal H$ of $S$, with smooth dense $S$
and those same derivatives. The real trace form in the
compact frame is nondegenerate by stability under adjoint.
Its inverse tensor is invariant under all components, so
symmetrization gives exactly the full invariant Casimir
$Z$ used here. The single scalar hypothesis on $M$
suffices even when the compact-finite space is reducible.
It follows from the invariant character of the packet ideal,
including on a determinant-one group or a cover in the
indicated sector. This step does not require a scalar
action of the Pfaffian with a chosen sign.

Fix **any** irreducible compact type $E$. Denote the
corresponding projections on $F$ and $\mathcal H$ by
$e_E^F,e_E^U$. The image of the former is finite
dimensional and lies in $M$. Thus
$$
                      T_E=r e_E^F:F\longrightarrow e_E^U S
$$
is continuous, by continuity of the compact projection
and automatic continuity on its finite-dimensional range.
On $M$ the projections commute with $r$ by compact
equivariance, for instance by the isotypic decomposition
of each finite compact span. For each complex linear
coordinate $\ell$ on $e_E^U S$ and $v\in M$, put
$$
          f_v(g)=\ell\big(T_E\pi(g)v-e_E^U U(g)r(v)\big).
$$
This is smooth on $G$ by the two given orbit maps and
continuity of the displayed operators. The finite compact
space is Lie-stable in the sense that $Xv$ remains compact
finite, since its translates are obtained using the finite
adjoint span of $X$ and the compact span of $v$. Therefore
$dU(X)r(v)=r(d\pi(X)v)$ and differentiation on the right
gives exactly $D_X f_v=f_{Xv}$. No map $r$ is applied to
an arbitrary translate $\pi(g)v$ without first projecting
it to a finite type.

For $k\in K$ both terms agree by full compact equivariance.
The polar factorization used in I5 includes all components
and kernel elements. Apply L4 for all the coordinates to
obtain
$$
                 T_E\pi(g)v=e_E^U U(g)r(v)
                     \quad (g\in G,\ v\in M).                \tag{UF2}
$$
The equality is automatic for a zero target space. This
proves the comparison on precisely the domain needed for
the weighted norm. It has not yet extended $r$ to $F$.
For this last step one coordinate suffices by
[I146–152](one-coordinate.md). The comparison for all
types also gives [the summation proof](compact-sum.md).
