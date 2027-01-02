# Compact induction on the specified real flags

[A-2.1](../THEOREM21.md) · [Geometric model](full-factors.md) · [N1](sections.md) · [#689](https://github.com/jiajunma/unipotentrepn/issues/689) · [#707](https://github.com/jiajunma/unipotentrepn/issues/707)

Use $G_0=P_0K_0$ for the real groups and flags used in
Theorem 2.1, $H_0=P_0\cap K_0$ and $\mathfrak q_0$ for the
parabolic algebra. Include the entire preimage on a cover.
Here $P_0$ stabilizes a linear flag or a totally isotropic
flag as appropriate. Diagonal blocks of size zero may be
omitted. [The metaplectic coordinates](mp-projection.md)
give the lifts explicitly. J5 below concerns the whole
compact group with Haar probability. J55–57 check the positive
half modulus in the differential, also at nonunitary scalar
twists used on the doubled side.

## J52. The upper factor in an arbitrary positive frame

Fix an orthogonal ordered block decomposition of a finite
complex inner product space. Use $\dagger$ for the positive
adjoint. Every invertible $x$ has a unique decomposition
$$
             x=p k,\qquad k^\dagger=k^{-1},                   \tag{J59}
$$
with $p$ block upper triangular and each diagonal block
positive Hermitian. Both factors are smooth in $x$.

Indeed solve $pp^\dagger=H=xx^\dagger$ by removing the
last nonempty block. With the remaining blocks kept together
write
$$
 p=\begin{pmatrix}a&b\\0&d\end{pmatrix},
 \quad d=H_{22}^{1/2},\quad b=H_{12}d^{-1},
 \quad aa^\dagger=H_{11}-H_{12}H_{22}^{-1}H_{21}.
$$
The last matrix is positive definite by evaluating the
form $H$ on $(u,-H_{22}^{-1}H_{21}u)$ for $u\ne0$.
The square root of a positive definite Hermitian matrix
exists and is unique among positive Hermitian matrices
by orthogonal diagonalization. For uniqueness a root
commutes with its square and preserves every eigenspace.
Induction therefore gives $p$ uniquely, including the
empty block list with the empty identity. Then $p^{-1}x$
times its adjoint is one, hence it is unitary.

For smoothness at a positive matrix $D$, choose $\lambda>0$
so that $\|1-D/\lambda\|_{\rm op}<1$. This follows from
positivity of its finitely many eigenvalues. On a smaller
open neighborhood use the series of
$\sqrt\lambda\,(1-z)^{1/2}$ at $z=1-D/\lambda$.
For derivatives of fixed order $j$ in the entries, the
degree $l$ term is bounded on a smaller ball by a constant
times $(1+l)^j r^{l-j}$ with $r<1$, by expanding each
derivative inside the product. The scalar binomial
coefficients are bounded by their recursion. Thus
all the differentiated series converge uniformly
there. Diagonalizing at each point identifies the
series with the positive root. Matrix inversion is
smooth on the invertible set by cofactors. This proves
smoothness through the recurrence.

## J53. Why both factors belong to the real group

Use [C1](../ac/compact.md) and the positive frame with
Hermitian form $B(Lu,Jv)$. Choose the eigenspaces of
the self-adjoint split grading as blocks in decreasing
order, omitting zero spaces. For a flag take distinct
positive entries on the first blocks, zero on the
middle if present, and opposite entries in reverse
order. The grading commutes with $J$. The defining
bilinear form pairs opposite blocks perfectly and
vanishes on all other pairs by skewness of the grading.

In this frame $J$ is antiunitary and $L$ is unitary.
Indeed $B(LJu,J(Jv))=\overline{B(Lu,Jv)}$ by reality
of $B$ and commutation, and $B(L^2u,JLv)=B(Lu,Jv)$
by invariance under $L$. Write $Jv=C\bar v$ and
$B(u,v)=u^{\mathsf t}Fv$. Both $C$ and $F$ are
unitary matrices, since $C$ is unitary and
$L^{\mathsf t} F C=1$. The real isometry matrices
are fixed under both homomorphisms
$$
        x\longmapsto C\bar x C^{-1},\qquad
        x\longmapsto F^{-1}(x^{-1})^{\mathsf t}F.              \tag{J60}
$$
Both preserve the conditions on the two factors of
(J59) separately. The first respects the ordered
blocks. For the second, inverse transpose sends upper
to lower and $F$ exchanges opposite blocks. On the
diagonal the inverse transpose of a positive Hermitian
matrix is again positive Hermitian. Unitary changes
of basis preserve positivity and unitarity. Thus
uniqueness forces $p,k$ to be fixed. The first lies
in the specified parabolic and the second in the
actual compact group. Indeed preserving $B,J$ and
the Hermitian form implies commutation with $L$ by
nondegeneracy. In determinant-one orthogonal induction
$\det p$ is positive by the diagonal conditions and
has square one by isometry. Thus $p$ and $k$ both
satisfy the determinant constraint. The same proof
for a real or quaternionic linear group uses just
the first homomorphism, and the complex linear case
already follows from J52. In unitary type take an
orthonormal adapted Witt frame, with the signature
matrix $S$ exchanging the opposite blocks and acting
by the residual signature matrix in the middle. Such
a frame is obtained by extending the orthonormal
flag basis by its $S$-image, orthogonal to it by
isotropy, and using an eigenbasis on the perpendicular
remainder. Use $x\mapsto S(x^\dagger)^{-1}S$ in place
of the second map. The same triangular and positivity
checks apply. The positive diagonal of the upper
factor forces determinant one there by its unit
absolute value. On the determinant double cover
the lift of this factor starting at one therefore
has root one.

Write $p=nd$ where $d$ is its block diagonal and $n$
is strictly unipotent above the diagonal. Both are
fixed under the required homomorphisms, since taking
the diagonal blocks commutes with these maps on upper
matrices. For a covering group give $p$ its canonical
lift by the path
$$
                s\longmapsto \exp(s\log n)\, d^s,
                      \qquad 0\le s\le1 .                      \tag{J61}
$$
The unipotent powers are finite polynomials in $s$,
fixed by the real and isometry equations since this
holds at every nonnegative integer. The positive
powers obey (J60) by diagonalization and inversion.
Their dependence on $p,s$ is smooth, for example
by the logarithm series with the same rescaling as
J52. Lifting the path from one gives a smooth section.
To check this locally divide the compact path interval
into finitely many subintervals with images in evenly
covered sets. The same sets work near the given
matrix by continuity and compactness. Use the sheet
at each preceding endpoint, starting with the identity.
On that sheet the inverse covering chart is smooth.
The compact factor upstairs is the inverse lifted
upper factor times the original element. All deck
choices in the original element remain there.

Left multiplication by $h$ in the compact Levi
conjugates the upper factor by $h$ and multiplies
the compact factor by $h$, by uniqueness and the
same equivariance of (J61). In fact $H_0$ consists of
the full compact block diagonal preimage, since an
upper unitary matrix preserves the orthogonal splitting
of its flag. Write $q(x),c(x)$ for the factors, using
the specified lift for the first. Thus
$
 x=q(x)c(x),\quad q(hx)=h q(x)h^{-1},\quad
             c(hx)=h c(x) \qquad(h\in H_0).
$
For right multiplication by $k\in K_0$, $q(xk)=q(x)$
and $c(xk)=c(x)k$. The deck elements act on the compact
factor in these identities.

## J5. The Jacobian on the full compact, including the fibres

For $g\in G_0$ define $T_g(k)=c(kg)$.
With
$\delta(p)=|\det_{\mathbf R}
     (\operatorname{Ad}(p)|_{\mathfrak n_0})|$
the exact formula for compact Haar measure is
$$
       \int_{K_0}\delta(q(kg))\, f(T_g(k))\,dk
                 =\int_{K_0} f(k)\,dk                          \tag{J6}
$$
for **every** continuous scalar $f$.
This is the Jacobian field of the
[decomposition](../../../CombUnipotent/Theory/InducedUnitaryParabolic.lean).
Testing only left $H_0$-invariant functions
would give less than this field requires.

First $T_g$ covers right multiplication
by $g$ on $P_0\backslash G_0=H_0\backslash K_0$,
a bijection. By J53 it is equivariant
for left $H_0$. On a fibre it is therefore
a bijection between free transitive
$H_0$-sets, so it is bijective on all of
$K_0$. This proof does not identify its
inverse with a particular selector for
$g^{-1}$.

Use right translation to identify the
tangents to $K_0$ with $\mathfrak k_0$.
On $\mathfrak h_0$ the derivative is identity,
by J53. The fixed isomorphism
$$
        \mathfrak k_0/\mathfrak h_0
                          \simeq\mathfrak g_0/\mathfrak q_0
$$
is induced by inclusion. The kernel is the
intersection. To see surjectivity differentiate the
smooth factorization of J53 at the identity. Write $kg=p l$
as in J53. Differentiate
$\exp(tZ)kg=p(t)l(t)$ at zero for $Z\in\mathfrak k_0$.
Left multiplication by $p^{-1}$ and
right multiplication by $l^{-1}$ give
$$
     \operatorname{Ad}(p^{-1})Z=p^{-1}p'(0)+l'(0)l^{-1}.
$$
The first term belongs to $\mathfrak q_0$.
The derivative modulo $\mathfrak h_0$
is therefore $\operatorname{Ad}(p^{-1})$
on the indicated quotient. By the
invariant real trace pairing, the dual of
$\mathfrak g_0/\mathfrak q_0$ is $\mathfrak n_0$.
Indeed the grading pairs opposite spaces
perfectly, vanishes on all nonopposite
pairs and $\mathfrak q_0$ is its nonnegative
part. Nondegeneracy follows by pairing a
nonzero real matrix with its adjoint in
the positive frame. These statements use
the injective matrix differential even
on a cover. The transpose of the quotient
map just computed is $\operatorname{Ad}(p)$
on $\mathfrak n_0$ by invariance.
Taking absolute determinants on the two
diagonal blocks of the tangent map gives
$\delta(p)$, strictly positive.

Thus $T_g$ is a bijective local diffeomorphism,
hence a diffeomorphism. The right invariant
density on $K_0$ is Haar, also on the
other components by right translation.
Its change of variables gives (J6),
including a zero-dimensional group by
counting. This proves the whole field
without assuming a product action law for
$T_g$. Multiplicativity and positivity of
$\delta$ follow from the determinant, and
$\delta(H_0)=1$ since a compact subgroup
of the positive reals is trivial. Thus
J53, (J6) and this $\delta$ give all data
of Decomposition and TrivialOverlap.

## J54. A direct remainder estimate at one

For a Hermitian matrix $M$ let $P(M)$ have its strict
upper blocks, one half its diagonal blocks and zeros
below. Then $P(M)+P(M)^\dagger=M$ and
$\|P(M)\|_{\rm HS}\le\|M\|_{\rm HS}$. Let
$E=xx^\dagger-1$ and $\rho=\|E\|_{\rm HS}\le1/8$.
The upper factor of (J59) satisfies
$$
      \|p-1\|_{\rm HS}\le 2\rho,\qquad
      \|p-1-P(E)\|_{\rm HS}\le 4\rho^2.                       \tag{J62}
$$
Indeed on the closed ball of radius $2\rho$ in upper
matrices with Hermitian diagonal use
$Z\mapsto P(E-ZZ^\dagger)$. Its norm is bounded by
$\rho+4\rho^2\le2\rho$. Its Lipschitz constant is at
most $4\rho\le1/2$ by expanding the difference of
the two products. Iteration from zero converges
since successive differences decrease geometrically.
At the fixed point $(1+Z)(1+Z)^\dagger=1+E$ and the
diagonal blocks of $1+Z$ are positive, since their
deviations have operator norm at most $1/4$. Thus
$1+Z=p$ by J52. The fixed point equation gives the
second bound. This includes $\rho=0$.

For $x(t)=1+tB+o(|t|)$ put $p(t),c(t)$ equal to the
two factors. We obtain
$$
     p(t)=1+tU+o(|t|),\quad
     c(t)=1+tZ+o(|t|),\quad
     U=P(B+B^\dagger),\quad Z=B-U .                            \tag{J63}
$$
Indeed $E=t(B+B^\dagger)+o(|t|)$ and (J62) gives
the first expansion. Use $p^{-1}-1=-p^{-1}(p-1)$
and continuity at one for the second. This needs
only a first derivative of the input entries at
zero, with no differentiability assumed away from
that point. The projections to compact and parabolic tangents
are fixed by the Hermitian diagonal condition.

## J55. The real coordinates in the determinant

Take the positive grade subalgebra $\mathfrak n_0$ of
the actual real Lie algebra. Choose an orthonormal real
basis $N_i$ for
$\langle X,Y\rangle_+=\operatorname{Re}\operatorname{tr}(X^\dagger Y)$.
The index set may be empty. For $p(t)$ from J53–J54
define real matrices
$$
 \begin{aligned}
 M_{ij}(t)&=\langle N_i,p(t)N_j p(t)^{-1}\rangle_+,\\
 A_{ij}&=\langle N_i,U N_j-N_j U\rangle_+ .
 \end{aligned}                                                \tag{J64}
$$
In a cover use the projected matrices on the right.
The first formula is exactly the matrix of the real
adjoint action on $\mathfrak n_0$. Indeed the upper
factor normalizes the strictly upper algebra by block
multiplication and preserves its real and skew equations
by conjugation. The inverse preserves it too. Coordinates
in the chosen basis are the displayed real inner products.
Thus $M(0)=1$ and $|\det M(t)|=\delta(p(t))$ by the
definition in J5, for every parameter. In particular
the two punctured functions agree. Substituting (J63)
and $p^{-1}=1-tU+o(|t|)$ proves the stated derivative
of **each real entry** with no complexification
multiplicity. For bilinear isometries the first formula may also
use $p^{-1}=F^{-1}p^{\mathsf t}F$, so its entries are
restrictions of real quadratic polynomials in the
entries of $p$.

There is a formula which extracts the trace directly
from the original tangent $B$. Put
$$
        D_{\mathfrak n}=\sum_i [N_i,N_i^\dagger].
$$
This is basis independent by orthogonality of the
real change of basis. Cyclicity gives
$$
       \operatorname{tr} A=
        \operatorname{Re}\operatorname{tr}(U D_{\mathfrak n})
        =\operatorname{Re}\operatorname{tr}(B D_{\mathfrak n}).
                                                                  \tag{J65}
$$
The last equality follows since $D_{\mathfrak n}$ is
Hermitian and $B-U$ is skew-Hermitian, whose product
with any Hermitian matrix has purely imaginary trace.

## J56. The matrix of the trace functional on a whole flag

Let the ordered positive blocks of a bilinear isometry group in C1
have complex dimensions $n_i$, the middle have
dimension $m$ and put
$$
 d_i=m+n_i-\epsilon+2\sum_{j>i}n_j,\qquad
 A_d=\operatorname{diag}(d_1,\ldots,d_l,0,-d_l,\ldots,-d_1)
$$
in scalar block notation. Then
$$
          D_{\mathfrak n}=A_d/2,\qquad
            \tfrac12\operatorname{tr} A
                 =\tfrac14\operatorname{Re}\operatorname{tr}(B A_d).
                                                                  \tag{J66}
$$
Indeed the real Lie algebra is adjoint stable by the
two equations (J60), so $D_{\mathfrak n}$ belongs to it.
The grading spaces are mutually orthogonal for the
positive inner product by their disjoint matrix supports.
Compute the sum with a basis homogeneous in positive
grade. Then $[N_i,N_i^\dagger]$ has grade zero.
Thus $D_{\mathfrak n}$ belongs to the Levi algebra.

For any real block diagonal Levi letter $Y$, the
trace on the real nilradical of $\operatorname{ad}Y$
is $\sum_i d_i\operatorname{Re}\operatorname{tr}Y_{ii}$
on its positive blocks. Compute on the complexification. For each $i$
the blocks to and from the middle contribute $m$
times the trace on that block since the middle letter
has trace zero. The skew relation leaves just one
independent map from the middle. The form block
contributes $n_i-\epsilon$ by the exterior or symmetric
square. Each diagonal coefficient of the acting
letter occurs in $n_i-1$ unordered distinct pairs,
with two further occurrences on its diagonal square
in the symmetric case. Off-diagonal units have trace
zero on both squares in the product basis. For $i<j$ there are two independent
spaces $\operatorname{Hom}(W_j,W_i)$ and
$W_i\otimes W_j$. Their traces add to $2n_j$
times the trace on $W_i$, since the two terms
$\mp n_i\operatorname{tr}Y_{jj}$ cancel. These are
all strictly positive blocks up to the skew relation.
The trace on the complexification of a real space
equals the real trace in a real basis.

On opposite diagonal blocks the traces of $Y$ are
negatives. Thus this functional is
$\operatorname{Re}\operatorname{tr}(Y A_d/2)$.
By the first equality of (J65) with $Y$ as the
acting letter it is also
$\operatorname{Re}\operatorname{tr}(Y D_{\mathfrak n})$.
Both matrices being compared belong to the real
Levi algebra, and the real trace pairing there is
nondegenerate by testing a nonzero matrix against
its positive adjoint. This proves (J66), including
the empty nilradical. For a single block it gives
$(m+\kappa-\epsilon)\operatorname{Re}\operatorname{tr}B_{11}/2$
for the half trace, with the same quaternionic dimension
convention as in C1.

For a linear group let $n_i$ be the complex dimensions of
the defining blocks, using complexification in the real
case and twice quaternionic dimension in the quaternionic
case. Put $a_i=\sum_{j>i}n_j-\sum_{j<i}n_j$. For the trace
of the real adjoint action of $U$ in J55 one obtains
$$
       \operatorname{tr} A=\sum_i a_i\operatorname{Re}
         \operatorname{tr} U_{ii}
$$
in the real and quaternionic cases, and twice this expression
for the complex group as a real group. Indeed a strict upper
letter raises grade and has trace zero. On a block $(i,j)$
the two operations are left multiplication by $U_{ii}$ and
right multiplication by $-U_{jj}$. This gives coefficients
$n_j,-n_i$. The real and quaternionic blocks complexify to a
single full complex matrix block, by splitting into fixed
and imaginary fixed parts for the defining conjugation.
In the complex group a complex-linear map has real trace twice
the real part of its trace.

In unitary type the real algebra complexifies to all complex
matrices, by splitting under $X\mapsto -S X^\dagger S$.
Apply the linear block count once to the full symmetric
block list. The middle coefficient is zero. Opposite
coefficients negate one another and opposite block traces
are negative conjugates. The result on the positive blocks is
$$
 \operatorname{tr} A=
     2\sum_i\left(m+n_i+2\sum_{j>i}n_j\right)
             \operatorname{Re}\operatorname{tr} U_{ii}.
$$
In all cases the real diagonal traces of $U$ may be
replaced by those of the original tangent $B$, by (J63).
These trace formulas include the empty flag.

## J57. The differentiated section in the actual model

Use positive constants for the Haar measures and the factorization
of J53 on the full group, including [J145–147](mp-projection.md)
in type $M$. Use right translation on sections $\varphi$ with
$$
       \varphi(pa)=\delta(p)^{1/2}\sigma(\Pi p)\varphi(a).
$$
Here $\Pi$ is the actual Levi projection with radical kernel
and $\sigma$ is the given inducing action. Extra differentiable
characters are included in $\sigma$. On a product cover the
operators are independent of the representative since the
common diagonal kernel acts trivially. This proves the two
operator identities in [LeviLaw](../../../CombUnipotent/LeviExtension/CompactModelOverlap.lean).
Use $F(k)=\varphi(k^{-1})$ to compare with N1.

We specify the topology for this calculation. For a given
continuous action on a Fréchet space $E$ use its smooth
vectors in the topology of the orbit maps into $C^\infty(L_0,E)$,
where $L_0$ is the real Levi. This includes Hilbert coefficients.
It is a closed subspace. Convergence of orbit maps forces their
limit to be the orbit of its value at one by continuity of each
operator. Right translation of orbit maps gives the action in
this topology. For clarity, seminorms use the suprema on compact
coordinate sets of each finite list of partial derivatives in
a continuous seminorm of $E$. Changes of variables on charts
are continuous for these seminorms by the finite chain rule.
Translations near a fixed element use one larger compact set
and bounded coefficients for each fixed order. The orbit of
each function is smooth in this topology by applying the
fundamental theorem of calculus to each differentiated function
on such compact sets. The remainders tend uniformly to zero in
each seminorm by continuity on compact sets. This proves joint
continuity and the required smoothness here. No topology of
a different representation of a pair is being inferred.

Take the closed subspace of smooth functions on $K_0$ with
values in those smooth coefficient vectors and with the compact
covariance. The formula
$$
 \varphi(a)=\delta(q(a))^{1/2}\sigma(\Pi q(a))\varphi(c(a))
$$
extends such functions precisely to the sections. Indeed any
two factorizations differ on the overlap $H_0$, where $\delta$
is one and the two actions cancel. This extension is smooth
and continuous into the space of smooth functions on $G_0$.
In orbit coordinates the coefficient operation is evaluation
at $(c(a),l\,\Pi q(a))$ on the function of the compact and
Levi variables, with $l$ the argument of the new orbit map.
All mixed derivatives exist and are continuous by the defining
seminorms, and the preceding compact estimates apply. Restriction
is continuous and inverse. Consequently the realization is
faithful and continuous also into continuous functions on the
whole group with the compact-open topology. Right translations
preserve this subspace and give smooth orbits by the same
argument. These are the [section data](../../../CombUnipotent/Theory/InducedUnitaryParabolic.lean)
in this model. In particular these derivatives give the
continuous scalar tests of [SectionJet](../../../CombUnipotent/Theory/SectionJet.lean)
along the invariant curves.

For $g(t)=\exp(tX)$ and fixed $k$ factor
$k^{-1}g(t)k=p(t)c(t)$ by J53. Both factors start at one.
Use $B=\operatorname{Ad}(k^{-1})X$ and $U,Z$ of (J63).
In the evaluation of the translated section at $k^{-1}$,
the argument for $F$ is $k c(t)^{-1}$. The derivative of
this compact term is $u=-dF_k(kZ)$. The derivative at the
fixed value $F(k)$ of the Levi operator is
$w=d\sigma(d\Pi(U))F(k)$. The derivatives exist as
[limits of difference quotients](../../../CombUnipotent/LeviExtension/InducedSectionJet.lean)
by the topology just proved. So does the group derivative
on the whole section space. The normalized operators are
jointly continuous, in particular at $(0,u)$. For the
remaining scalar, the determinant of the matrix in (J64)
is $1+t\operatorname{tr}A+o(|t|)$ by its alternating
expansion. It is positive near zero. Taking its positive
square root gives derivative $\operatorname{tr}A/2$.
Thus [invertedValue_half_trace](../../../CombUnipotent/LeviExtension/InducedTraceFormula.lean)
gives exactly
$$
    F_{d\pi(X)\varphi}(k)=u+w+\tfrac12\operatorname{tr} A\,F(k).
                                                               \tag{J67}
$$
The formula also follows by taking the difference quotient
of the displayed covariance and using joint continuity on
the compact difference quotient. The last term is the
one in N1 by J56. In bilinear isometry type it is
$\tfrac14\operatorname{Re}\operatorname{tr}(B A_d)F(k)$.
Only this real tangent calculation is extended complex linearly.
The derivative of a nonunitary inducing character belongs to $w$.

For the full Hilbert induction use this calculation on the
regular compact sections with smooth coefficient vectors. The
inclusion into $L^2$ is continuous by the compact supremum
bound, so their derivatives here agree with their Hilbert
derivatives. Evaluation at a point of a general $L^2$ class
is never required. For a pair alone the bracket proof of
N1 still defines the section action.
