# A single real covector for the compact projection estimate

[(UF3), chapter 30](../../src/chapters/written_givenform.tex) ·
[Dyadic alternative and trace words](projection.md) ·
[Fixed-radius operators](fixed-operator.md) ·
[#809](https://github.com/jiajunma/unipotentrepn/issues/809)

One fixed real even test and its first derivatives suffice.
We select a joint approximate eigenvector for this finite
list while keeping the weighted projection small. The trace
equations force the resulting covector to be nilpotent.
The maximum of its coordinates cannot decrease below one
under any real conjugation, giving the contradiction.

This proof uses only compactly supported integrals in one
exponential chart. It avoids a spectral measure, a weak
limit of the given unit vectors and a Fourier localization
argument. The following selection step works in an inner
product space without completeness. Use the convention
that the second argument of its inner product is linear.
Equivalently in S1–S2 use the real inner product obtained
by taking the real part.

## S1. Extend a finite list of approximate eigenvalues

Let $V$ be a real or complex inner product space. For
each natural $i$ let $b_i$ be a nonnegative seminorm on
$V$. Take a finite ordered family of symmetric operators
$T_{j,i}:V\to V$, uniformly bounded for the given norm
and with
$$
  b_i(T_{j,i}v)\le K b_i(v),\qquad
  \|[T_{j,i},T_{k,i}]v\|\le e_i\|v\|,\qquad e_i\to0 .
                                                               \tag{S1}
$$
No norm comparison for $b_i$ uniform in $i$ is required.
All bounds may hold just on a tail. Call a real list
$\lambda_0,\ldots,\lambda_{l-1}$ attainable if, for
arbitrarily large indices, the following errors can be made
simultaneously arbitrarily small on a unit vector. We use
the errors
$$
          b_i(v),\qquad
          \|(T_{j,i}-\lambda_j)v\|\quad(0\le j<l).
$$
Precisely, for each $m\ge1$ require some $i\ge m$ and
unit $v$ with all these errors at most $1/m$.
Assume the current list is attainable and let $T_i=T_{l,i}$
be the next operator.

On the indicated pairs $(i,v)$ at accuracy $1/m$ take the
supremum $\beta_m$ of the real numbers $\langle T_i v,v\rangle$.
The sets decrease and are nonempty. The numbers lie in one
bounded interval, so $\beta_m$ decreases to a real $\beta$.
Choose such pairs $(i_m,v_m)$ within $1/m$ of $\beta_m$.
Their expectations tend to $\beta$. For **any** sequence of
unit vectors and indices tending to infinity in the index
variable, with the old errors tending to zero, the upper
limit of the expectations is at most $\beta$. Indeed for
each fixed $m$ all sufficiently late pairs belong to its
admissible set, even if the rate of convergence has changed.

Write $D=T_{i_m}-\beta$ and $v=v_m$. Choose a fixed
$t>0$ with $t\|D\|\le1/2$ for the whole sequence, using
the uniform bound. Put $u=v+tDv$, so
$1/2\le\|u\|\le3/2$. The normalized $u$ still has all
the old errors tending to zero. For $b$ use subadditivity
and (S1), and for each old $j$ use
$$
 (T_{j,i_m}-\lambda_j)u
  =(1+tD)(T_{j,i_m}-\lambda_j)v+t[T_{j,i_m},T_{i_m}]v .
$$
The preceding upper bound on expectations gives
$\limsup\langle Du,u\rangle\le0$ by the uniform bound on
$\|u\|$. Symmetry gives the reverse estimate
$$
 \begin{aligned}
  \langle Du,u\rangle
   &=\langle Dv,v\rangle+2t\|Dv\|^2+t^2\langle D(Dv),Dv\rangle\\
   &\ge \langle Dv,v\rangle+t\|Dv\|^2 .
 \end{aligned}
$$
As $\langle Dv,v\rangle\to0$, we get $\|Dv\|\to0$.
Thus the original selected pairs show attainability of
the extended list with $\lambda_l=\beta$. This uses the
perturbed vectors only to prove the estimate.

## S2. Retaining a positive first eigenvalue

Suppose there are unit $w_i$ with $b_i(w_i)\to0$ and
$\langle T_{0,i}w_i,w_i\rangle\ge c>0$ eventually. Then
the empty list is attainable, and every supremum in its
first extension is at least $c$. Apply S1 successively
to get real $\lambda_j$ for the whole finite family,
with $\lambda_0\ge c$. Choosing once more a witness at
each accuracy gives $i_m\to\infty$ and unit vectors $v_m$
such that
$$
 b_{i_m}(v_m)\longrightarrow0,\qquad
 \|T_{j,i_m}v_m-\lambda_j v_m\|\longrightarrow0
                              \quad\text{for every }j.        \tag{S2}
$$
Increasing the required lower bound for the index when
selecting each witness also gives strictly increasing
indices if desired. No derivative bound on the new unit
vectors is part of this conclusion.

## S3. The scaled derivative on either side of a test

Work on the smooth vectors $V$ of a strongly continuous
unitary action $U$ of a finite-dimensional real Lie group.
Use the inherited Hilbert norm. Write $Y(x)=\sum_{j=1}^d x_jY_j$
for a real Lie basis with $d>0$. Fix a compact coordinate
ball $B$ about zero and take $h>0$ sufficiently small that
$hB$ lies in a compact subball of an exponential chart.
For any smooth complex $f$ supported in $B$ put
$$
 A_h(f)v=\int_{\mathbf R^d} f(x)U(\exp(hY(x)))v\,dx,\qquad
 D_j=h\,dU(Y_j).
$$
Lebesgue measure in these coordinates is used throughout.
The operator has norm at most $\|f\|_1$, preserves smooth
vectors and has adjoint $A_h(f^\vee)$ on this subspace for
$f^\vee(x)=\overline{f(-x)}$. Indeed differentiate the
orbit of the integral using the smooth orbit of $v$ on the
compact domain. On each small closed coordinate ball of the
group, the partial derivatives of the integrand are uniformly
continuous and bounded there, so the difference quotients
converge uniformly by integration on line segments. Repeat
for any fixed order. The adjoint formula follows by unitarity
and substitution $x\mapsto-x$.

In this proof $O(h)$ in an operator formula means the norm
of its value on every $v\in V$ is at most $C h\|v\|$.
The constant may depend on the fixed tests and basis. We have
$$
 \begin{split}
     D_j A_h(f)&=-A_h(\partial_j f)+O(h),\\
     A_h(f)D_j&=-A_h(\partial_j f)+O(h).                      \tag{S3}
 \end{split}
$$
In chart coordinates $y$ write $a_j^+(y)$ for the derivative
at zero in $t$ of the coordinates of
$\exp(t Y_j)\exp(Y(y))$. Use $a_j^-(y)$ for multiplication
by $\exp(tY_j)$ on the right. Both are smooth and both
have value the $j$-th unit vector at zero. The chain rule
on the integrand changes $D_j$ on the left or right to
$\sum_l a_{jl}^{\pm}(hx)\partial_{x_l}$ acting on the
orbit map in $x$. The factor $h$ is exactly the one from
the substitution $y=h x$. Integrating by parts gives the
exact replacement test
$$
            f\longmapsto
        -\sum_l\partial_{x_l}\big(a_{jl}^{\pm}(hx)f(x)\big).
                                                               \tag{S4}
$$
One can pair with any Hilbert vector to justify the
integration by parts. The product extends by zero from
the chart. On the fixed support the coefficient differs
from its value at zero by at most $C h$, and its first
$x$-derivative is bounded by $C h$. Thus the $L^1$ difference
of (S4) from $-\partial_j f$ is $O(h)$, proving (S3).
In particular the estimate for the second line uses the
norm of $v$, even if its individual derivatives are large.

For each fixed word we also have the crude bound
$$
            \|D_{j_1}\cdots D_{j_r}A_h(f)v\|
                      \le C_{f,j_1,\ldots,j_r}\|v\| .         \tag{S5}
$$
Apply (S4) on the left starting with the rightmost letter.
On tests supported in $B$ the sum of $L^1$ norms through
order $s$ of (S4) is at most a constant times the analogous
sum through $s+1$ of the input. This follows by the product
rule and bounded derivatives of the coefficients on the
same compact chart, since $0<h\le1$. Iteration proves (S5).
The bound never requires applying a derivative to a norm
error.

## S4. A finite family with small commutators

Choose a nonnegative real even smooth function $\kappa$ of
integral one supported where $\sum|x_j|\le1/8$. For instance
use the product of bumps $\exp(-1/(1-t^2))$ on $|t|<1$,
zero outside, rescaled to $|x_j|\le1/(8d)$ and divide
by its positive integral. The derivatives at the boundary
vanish by exponential decay against each inverse power.
Use $B$ large enough to contain this support. For the
imaginary unit $\mathrm i$, put
$$
            A=A_h(\kappa),\qquad
            B_j=\mathrm i A_h(\partial_j\kappa).
$$
All these operators are symmetric by S3 and parity.
Their norms are uniformly bounded. We have on $V$
$$
 D_j A=\mathrm i B_j+O(h),\qquad
 A D_j=\mathrm i B_j+O(h),\qquad
 D_j B_k=-\mathrm i A_h(\partial_j\partial_k\kappa)+O(h).
                                                               \tag{S6}
$$
Indeed these are (S3). It follows that $B_j A$ and $A B_j$
are both $-\mathrm i A D_j A+O(h)$, using the second and
first formulas respectively. Further
$$
    B_j B_k=-\mathrm i A D_j B_k+O(h)
            =-A A_h(\partial_j\partial_k\kappa)+O(h).
$$
The last main term is symmetric in $j,k$. Thus every
commutator of this finite family is $O(h)$. All errors
were composed only with uniformly bounded operators.
This avoids any product expansion of two group charts.

Suppose $p$ is a seminorm dominated by the Hilbert norm
and $p(U(g)v)\le H(g)^a p(v)$ with $H$ positive continuous
and $a\ge0$. Then
$$
          p(A_h(f)v)\le C \|f\|_1 p(v)
$$
with $C$ the maximum of $H^a$ on the compact exponential
subball. The estimate follows from finite sums by continuity,
or by integrating scalar functionals dominated by $p$.
Thus all operators satisfy the seminorm bound of S1 for
any positive rescaling $b_i=C_i p$ at any $h_i\to0$.
For smooth unit $w$ with $h L(w)\le2$, where $L$ is the
maximum of the unscaled derivative norms, we have
$$
                \|Aw-w\|\le 1/4.                            \tag{S7}
$$
Indeed the translation error is bounded by $2\sum|x_j|$
by integration along the one-parameter subgroup. Average
on the support of $\kappa$. In particular the real
expectation of $A$ is at least $3/4$.

## S5. From the bad vectors to one real covector

Assume the second alternative of P2a on smooth vectors.
Thus $h_i>0$ tends to zero, $C_i>0$ and $w_i$ are smooth
unit vectors with $h_i L(w_i)\le2$, $C_i p(w_i)\to0$, and
for every smooth $u$
$$
             \|u\|\le C_i p(u)+h_i L(u).                    \tag{S8}
$$
Assume the translate bound of S4. Apply S2 with $b_i=C_i p$
and the family $(A,B_1,\ldots,B_d)$ of S4 at $h_i$. Discard
a finite initial segment if needed for the chart. By (S7)
we obtain indices tending to infinity, unit $v_m\in V$ and
real numbers $\alpha\ge3/4$, $\beta_1,\ldots,\beta_d$.
Write $i=i_m$, $h=h_i$, so
$$
 C_i p(v_m)\to0,\qquad
       Av_m-\alpha v_m\to0,\qquad B_jv_m-\beta_j v_m\to0 .
$$
Let $\xi$ be the real covector $\xi(Y_j)=\beta_j/\alpha$.
Set $u_m=Av_m/\|Av_m\|$, defined on a tail as the
denominator tends to $\alpha$. By S4 we still have
$C_i p(u_m)\to0$. For every fixed real $Z$,
$$
           (h_i dU(Z)-\mathrm i\xi(Z))u_m\longrightarrow0.    \tag{S9}
$$
For $Y_j$, multiply (S6) by $v_m$ and subtract
$\mathrm i(\beta_j/\alpha)Av_m$. The difference tends to
zero by the last display, so one can divide by $\|Av_m\|$.
Take linear combinations for $Z$. Moreover by (S5)
every fixed word in the scaled derivatives is bounded on
$u_m$ uniformly in $m$. This uses the input $v_m$ only
through its unit norm. The two roles of $A$ are important.
It provides a first eigenvalue bounded away from zero and
it supplies the differentiable output with the word bounds.

## S6. Trace identities from scalar expectations

For any smooth unit vectors satisfying (S9) and the fixed
word bounds of S5, the expectation of any ordered scaled
word converges to the product of the corresponding scalars.
Indeed let $W_m$ be the word after removing its first letter
and put $D=h_i dU(Z)$. Skew symmetry gives
$$
 \langle u_m,D W_m u_m\rangle
   =-\langle D u_m,W_m u_m\rangle
   =\mathrm i\xi(Z)\langle u_m,W_m u_m\rangle+o(1).
$$
The error is bounded by the norm in (S9) times the bounded
norm of $W_m u_m$. Induction starts with the empty word of
expectation one. This calculation needs only the bounds on
the shorter words and no convergence of differentiated errors.

Take the invariant scalar words of P4a, or more generally
any scalar word polynomial of filtration degree at most $r>0$
with homogeneous degree-$r$ symbol $P$. Multiply the scalar
identity by $h_i^r$ and take expectations. Every shorter
word vanishes in the limit by its extra positive power of
$h_i$, and the scalar on the right tends to zero. The top
expectation tends to $\mathrm i^r P(\xi)$ independently of
the ordering of the letters. Therefore $P(\xi)=0$. In
particular
$$
        \operatorname{tr}(A_\xi^r)=0
                         \qquad(1\le r\le N)                 \tag{S10}
$$
with the real trace identification and matrix size of P4a.
Only finitely many word bounds, through length $N-1$ for
the error terms, are needed here.

## S7. A lower bound after every real conjugation

For a fixed group element $g$ use (S8) on $U(g)u_m$. The
left hand side equals one and the first term on the right
is at most $H(g)^a C_i p(u_m)\to0$. By differentiating
$U(\exp(tY_j))U(g)=U(g)U(\exp(t\operatorname{Ad}(g^{-1})Y_j))$
and applying (S9) we get
$$
     1\ \le\ \max_{1\le j\le d}
             |\xi(\operatorname{Ad}(g^{-1})Y_j)| .           \tag{S11}
$$
Indeed each of the finitely many scaled norms tends to
the displayed absolute value, by the reverse triangle
inequality on the unit vectors. This holds for every
fixed $g$, using the very same $\xi$. The group elements
need no uniform bound on their heights.

By (S10) the corresponding real matrix is nilpotent.
The real orbit minimum argument of P5 supplies one actual
$g$ making every coordinate in (S11) smaller than $1/2$.
This contradicts (S11). Thus under the scalar hypotheses
of P4a and the real matrix assumptions there, the second
alternative of P2a is impossible.

## S8. The uniform estimate on the specified action

Take a strongly continuous irreducible unitary action of
one of the specified groups with finite multiplicities for
the full compact group, a nonzero orthogonal compact type
projection and the dense smooth pair with the invariant
scalar character of P4a. Use the weighted supremum norm
$p$ of F5 for any fixed $a\ge0$. The height is continuous,
symmetric, at least one and submultiplicative. Replacing
$g$ by $g h$ in the supremum and using
$H(gh)\le H(g)H(h)$ gives the translate bound of S4.
This is [the translation inequality](../../../CombUnipotent/Unitary/UFTestTranslate.lean)
on the Hilbert space. The projection is contractive, so $p\le\|\cdot\|$.
F5 gives the fixed-radius estimates for the full smooth
subspace. If $d=0$, use the single estimate at $R=1$
since $L=0$.

For $d>0$ apply P2a on this subspace with the inherited
real norm. In [the dyadic alternative](../../../CombUnipotent/Unitary/UFDyadicAlternative.lean)
the second outcome uses $h_i=(2^{n(i)})^{-1}$ and
$C_i=2^{c(n(i))}$. They are positive, $h_i\to0$ and
$0\le C_i p(w_i)<2^{-i}$ gives precisely the convergence
in S5. Its all-vector inequality is (S8). This use of
real scalars leaves the complex action and the operators
$\mathrm i A_h(\partial_j\kappa)$ on the same subspace.
For the matrix
hypothesis of P4a, in the positive compact frame the
Cartan involution on the real Lie algebra is negative
Hermitian adjoint. Restricting to the traceless
subalgebra retains this property. A finite covering
has isomorphic Lie algebra and lifts the required
exponentials. Thus the real orbit argument applies
in all these cases. S5–S7 exclude the bad alternative.
Consequently some $C>0$ and natural $b$ satisfy
$$
  \forall R\ge1,\quad
      L(w)\le R\|w\|\quad\Longrightarrow\quad
                   \|w\|\le C R^b p(w)
$$
for all smooth $w$, including $w=0$. This is (UF3).
It is a result on the supplied action. For a positive
simple pair the [integration argument](polar.md) supplies
that action separately. The comparison (UF2) for a
prescribed original action uses its own hypotheses.

The proof replaces the inverse-integral and cutoff steps
of [P6–P7](projection.md). Its group-specific inputs after
the fixed-radius estimate are just the translate bound,
the finitely many scalar symbols and contraction on their
common real zero set. In particular (S11) needs no choice
of neighborhoods in frequency space.
