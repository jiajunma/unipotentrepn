# Weyl operators for the real character test

[Counting v4, Theorem 7.5](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=51) · [Oscillator normalization](../../src/chapters/written_unitarylift.tex#L94) · [The quotient trace](quotient.md) · [#765](https://github.com/jiajunma/unipotentrepn/issues/765)

We retain (UT4)–(UT5) and D1–D6, and assume the nonzero
output also has an admissible finite length pair of smooth
compact-finite vectors. We construct tests on the matrix
groups and take their actual lifts. In particular the
answer will not require evaluating an unlocalized product
of two distribution characters.

## E1. Kernels and linear letters

Let $\mathcal X$ be the real symplectic space of dimension
$2m$ with coordinates $T=(q,p)$ and form
$\Omega(T,T')=p'\cdot q-p\cdot q'$. Take its symplectic
Lebesgue density $dT=|\Omega^m/m!|$. Use (UT1) with
$\rho(q,p)=\sqrt2(\partial_q+i p\cdot x)$, where $\partial_q$
is the derivative along $q$ of a function of $x$. Write
$W(y)=\exp\rho(y)$. For a Schwartz symbol $b$ let
$\operatorname{Op}(b)$ have kernel
$$
 K_b(x,x')=(2\pi)^{-m}\int
       b(-(x+x')/2,\xi)\,e^{i(x-x')\cdot\xi}\,d\xi .           \tag{E1}
$$
Partial Fourier transform and this change of variables
are continuous isomorphisms on Schwartz spaces, also
for inverse kernels. By the product expansion of D4
these are trace class, and diagonal integration gives
$(2\pi)^{-m}\int b$. By integrating two kernels,
$$
 \operatorname{Tr}(\operatorname{Op}(a)\operatorname{Op}(b))
                     =(2\pi)^{-m}\int a(T)b(T)\,dT .          \tag{E2}
$$
Indeed first use midpoints and differences, whose
absolute Jacobian is one, and Fourier inversion in
the difference variable. For any bounded operator $U$
the functional $b\mapsto\operatorname{Tr}(U\operatorname{Op}(b))$
is thus continuous on Schwartz space by D4. Denote the
corresponding distribution, with the prefactor $(2\pi)^{-m}$
removed, by $b_U$. This convention has $b_1=1$ and
determines the operator by testing Schwartz products.

The symbols after multiplying $\operatorname{Op}(b)$ by
$\rho(y)$ on the left and right, respectively, are
$$
          i\sqrt2\,\Omega(y,T)b(T)\mp
                         2^{-1/2}\partial_y b(T).              \tag{E3}
$$
Differentiate (E1) in the output variable or integrate
by parts in the input. Multiplication by the midpoint
is multiplication by $-q$ and the difference contributes
$i\partial_\xi$ on the symbol. This gives both signs.
Equivalently differentiation at $s=0$ of left and
right multiplication by $W(sy)$ gives (E3). Integrating
the transport equations, or using translation and
multiplication directly in (E1), gives
$e^{i\sqrt2\Omega(y,T)}b(T\mp y/\sqrt2)$ for $W(y)$.
These operations preserve Schwartz kernels. Conjugation
by the implementing oscillator of a symplectic matrix
$R$ takes $b$ to $b\circ R^{-1}$. In fact (E1) is a
Schwartz superposition of the $W(y)$ by the symplectic
Fourier expansion of $b$ in $e^{i\sqrt2\Omega(y,T)}$.
The plane wave formula follows directly by Fourier
inversion in (E1) on test vectors. Now use covariance
of the letters and symplectic volume preservation.

## E2. The Cayley formula including its modulus

For $U$ a unitary implementer of $R$ in the oscillator,
suppose $1+R$ invertible. Put
$Z=2(R-1)(R+1)^{-1}$, an infinitesimal symplectic
matrix by the symplectic equation. Then
$$
 b_U(T)=a_U\exp(i\Omega(ZT,T)/2),\qquad
 |a_U|^2=|\det_{\mathbb R}(1-Z/2)| .                           \tag{E4}
$$
Indeed covariance gives
$\operatorname{Tr}(U W(y)\operatorname{Op}(b))=
\operatorname{Tr}(U\operatorname{Op}(b)W(Ry))$ by
cyclicity. Differentiate with (E3) in trace norm
of the Schwartz factors. For every $y$ this gives
$$
       \partial_{(R+1)y} b_U
                  =2i\Omega((R-1)y,T)b_U
$$
in distributions. The inverse exponential in (E4)
therefore reduces $b_U$ to a distribution with zero
first derivatives, since $\Omega(Z\cdot,\cdot)$
is symmetric. Such a distribution is constant.
Indeed subtract a product bump of the same integral,
then take successive primitives in the coordinates
after subtracting each coordinate marginal times a
unit bump. The zero-integral primitives are Schwartz
by integrating their tails. Thus the distribution
kills every test of total integral zero.

To determine the modulus take $B=\operatorname{Op}(b)$
a nonzero rank-one Schwartz product and integrate
$|\operatorname{Tr}(U B W(y))|^2$ in $y$. By cyclicity
this is the squared integral norm of the coefficient
of $W(y)$ between the two vectors, with $U$ applied
to one. It is unchanged on replacing $U$ by one.
For this last assertion use
$$
 W(q,p)c(x)=e^{i\sqrt2 p\cdot(x+q/\sqrt2)}c(x+\sqrt2 q).
$$
Plancherel in $p$ and integration in $q$ give a fixed
constant times the product of squared vector norms.
On the other hand insert the right product formula
of E1 into the distribution pairing for $b_U$.
Translate $T$ by $y/\sqrt2$ to put the test at $T$.
Up to a phase depending only on $y$, the result is
$a_U(2\pi)^{-m}$ times the Fourier integral of
$b(T)e^{i\Omega(ZT,T)/2}$ with kernel
$e^{i\sqrt2\Omega((1-Z/2)y,T)}$. A second Plancherel
comparison with $U=1$ gives exactly (E4).

For a smooth local section of the oscillator operators,
$a_U$ is smooth, since we may pair with a fixed compact
bump of integral one times the inverse exponential.
The trace pairing depends smoothly on these parameters
by differentiating Schwartz vectors and using D4's
summable expansion, with each fixed derivative bounded
on a compact parameter box by Schwartz seminorms. At
the identity on the identity sheet $a_1=1$. A different
sheet multiplies $a_U$ by the implementing scalar.
This proof uses the actual scalar locally and its
modulus elsewhere. There is no phase convention to
choose on a disconnected Cayley domain.

## E3. The two moment maps

Put $\mathcal X=\operatorname{Hom}_{\mathbb C}(W,V)$,
$m=nN$, and write $T^*$ for the adjoint in the given
Hermitian forms. The symplectic form in (UT1) is
$\operatorname{Im}\operatorname{tr}(T T'^*)$, since on
a signed matrix unit $e$ it pairs $e,ie$ to minus
the product of their signs. The matrix groups act by
$T\mapsto gTh^{-1}$. Use the real functionals
$$
 \begin{split}
  \mu(T)(A)&=\tfrac12\operatorname{Im}\operatorname{tr}(A T T^*),\\
  \nu(T)(Y)&=\tfrac12\operatorname{Im}\operatorname{tr}(Y T^* T)
 \end{split}                                                     \tag{E5}
$$
on the real Lie algebras of $G,H$. Thus
$d\mu_A(v)=\Omega(AT,v)$ and
$d\nu_Y(v)=-\Omega(-TY,v)$. The sign on the second
map is fixed by the inverse right action.
With the real trace pairing on skew Hermitian
matrices the two coordinates are
$-iTT^*/2,-iT^*T/2$. This follows because the trace
of a skew times a self-adjoint operator is imaginary.
The pairing is nondegenerate by complexifying to
all matrices. The factor $i$ in the frequency
identification is still to be applied to the
functionals.

Write $c(A)=(1+A/2)(1-A/2)^{-1}$ wherever defined,
and likewise on $H$. These are isometries by direct
multiplication, with inverse chart $2(g-1)(g+1)^{-1}$
and tangent identity. The ambient symplectic Cayley
parameter for $c(A)$ acts by $T\mapsto AT$, and that
for $c(Y)$ acts by $T\mapsto-TY$, since $c(Y)^{-1}=c(-Y)$.
Thus the exponentials of (E4) are respectively
$e^{i\mu(T)(A)}$ and $e^{-i\nu(T)(Y)}$. This gives
the sign even on an indefinite space and on both
prescribed covers.

On the open set $\mathcal X^\times$ of injections,
$TT^*$ has rank exactly $n$ since $T^*$ is onto.
Conversely this rank implies injectivity. The fibres
of $\mu$ there are the orbits of the free right
matrix group of $W$. Indeed the image of $TT^*$ is
the image of $T$. Another factor has the form $Th$,
and cancellation on the two sides gives $hh^*=1$.
There are smooth local sections on the image. In
signed coordinates write $B=TT^*J_V=T J_W T^\dagger$,
where $J_V,J_W$ are diagonal signature matrices.
Choose an invertible $n$ by $n$ principal block $B_{II}$
from independent rows of $T$. Solve
$P J_W P^\dagger=B_{II}$ smoothly locally by the
surjective derivative on invertible matrices. At
$P$ the variation $D=\tfrac12 C(P^\dagger)^{-1}J_W$
gives the arbitrary Hermitian $C$. Then take
$T=B_{:,I}(P^\dagger)^{-1}J_W$. The rank condition
gives the other entries by the zero Schur complement.
These are bundle charts with the full right factor.
In the rank-$n$ locus the signature constraint is open
and closed since the nonzero eigenvalues cannot cross
zero there.

The map $\nu$ is a submersion at every injection, since
its dual differential is the injective map $Y\mapsto-TY$
followed by the symplectic pairing and a sign. The
action of $G$ on each such fibre is transitive. For
two frames with the same Gram matrix the isometry on
their spans extends to all of $V$. Split off their
nondegenerate summands. For a basis of the radical
choose dual partners in the perpendicular to these
summands, possible by perfection and independence.
Subtract half the Gram matrix of the partners against
the radical basis to make the partners mutually null.
This gives paired hyperbolic spaces, and the remaining
perpendiculars have the same inertia by subtraction.
Matching these bases gives the extension.

## E4. A large-group test with an exact average

Let $f$ be smooth with compact support in the open set
of rank at least $n$ of the real dual of $G$. Rank uses
the trace coordinate in E3. It is allowed that the
support misses the image of $\mu$. Take $t>0$ tending
to zero and choose tangent Lebesgue measure $dA$ on
the Lie algebra. On the Cayley domain put
$$
      P(A)=\det_{\mathbb R}(1-\mathcal A/2),
         \qquad \mathcal A(T)=AT .
$$
Use the sheet at one near zero and any measurable
section elsewhere, obtained from a countable trivializing
cover by taking successive differences. Write $a(A)$
for the scalar of the chosen oscillator lift of $c(A)$.
Push the following complex measure to $G$ by the chosen
lift, putting $g_0=\dim_{\mathbb R} G$,
$$
        dF_t=t^{-g_0}\check f(A/t)\,P(A)\,a(A)^{-1}\,dA .
                                                                  \tag{E6}
$$
The excluded determinant zero set has measure zero by
the polynomial test since the matrix Cayley denominator
is one at zero. Formula (E4) gives
$|P(A)/a(A)|=|P(A)|^{1/2}$. Thus $F_t$ is finite and
its mass in absolute value outside any fixed neighbourhood
of zero in this chart is $O(t^\infty)$. The polynomial
factor is used to ensure this even near a singular
denominator.

In the convention (T3) let $f_t$ have inverse transform
$P(tA)\check f(A)$. This is a fixed finite differential
combination, with $f_t=f+O(t)$ in all smooth seminorms
and $\operatorname{supp}f_t\subseteq\operatorname{supp} f$.
By (E4)–(E5) the distribution symbol of $\omega(F_t)$
is the **exact** function
$$
                       f_t(\mu(\sqrt t\,T)).                   \tag{E7}
$$
Indeed the inverse scalar cancels. After rescaling the
remaining integrand has integrable majorant
$|P(tA)\check f(A)|$ times an arbitrary absolute
Schwartz test on phase space. Apply Fubini and Fourier
inversion. This use of the whole Cayley chart ensures
there is no small residual symbol on lower rank matrices.

There is a smooth compactly supported function $\psi$
on $\mathcal X^\times$ with
$\int_H\psi(T h)\,dh=1$ over the intersection of
$\mu(\mathcal X^\times)$ with $\operatorname{supp} f$.
This intersection is compact. The rank upper bound is
closed and the signature requirement is closed inside
the rank stratum by E3. Take a finite cover there by
the bundle charts of E3, compactly supported base
cutoffs summing to one over the intersection, and in
each group coordinate a smooth compact bump of mass
one. Extend by zero and sum. Use the Haar measure of
the matrix group, so the same identity holds on the
cover. For the empty intersection use zero. Set
$$
 b_t(T)=\psi(T) f_t(\mu(T)),\quad
 B_t=\operatorname{Op}(b_t(\sqrt t\,\cdot)),\qquad
 b_0(T)=\psi(T) f(\mu(T)).                                     \tag{E8}
$$
These unscaled $b_t$ are a bounded smooth family on one
compact subset of injections and converge to $b_0$.
By E1 the symbol of the weak average (D8) for $B_t$
is precisely (E7). For the interchange with a Schwartz
test note that the integral of $|\psi(T h)|$ is uniformly
bounded by the same chart construction. If $T$ is
noninjective both sides vanish. Therefore (D8) holds
on all Schwartz vectors, and (D9) gives
$$
        \operatorname{Tr}\pi(F_t)=
              \operatorname{Tr}\sigma(h\mapsto
                     \operatorname{Tr}(\omega(h)B_t)).          \tag{E9}
$$

## E5. Removing the outer part in trace norm

Choose a smooth compact cutoff at zero in (E6), supported
on the identity chart where the lift is smooth, identically
one near zero. Write $F_t^0$ for the resulting local
measure. We claim
$$
             \|\pi(F_t)-\pi(F_t^0)\|_1=O(t^\infty).             \tag{E10}
$$
In operator norm this follows from the tail bound and
unitarity. It would not in general follow in trace norm
from the mass bound alone.

For every fixed $j$, $D_{K_G}^j\pi(F_t^0)$ has polynomial
operator norm bound in $t^{-1}$ by differentiating the
density. The same is true of $D_{K_G}^j\pi(F_t)$ by
(D9) and (D6). Indeed put the letters on $q_{b_\nu}$
in a kernel expansion of $B_t$. They act on $b_\nu$
by the oscillator differential by (D5). This is a
continuous operator on Schwartz space by the quadratic
formulas, so the differentiated series is summable
in trace norm with bound by a fixed Schwartz seminorm
of the kernel. Differentiation follows also directly
by locally uniform differentiation of the translated
series. Every such seminorm grows at most polynomially
by (E1), (E8) and scaling.

Let $P_R$ project to the isotypes of compact eigenvalue
at most $R$. Its rank is polynomially bounded by T1.
Choose $j$ with $D_{K_G}^{1-j}$ trace class. On the
complement of $P_R$ the trace norm of $D_{K_G}^{-j}$
is at most $R^{-1}\|D_{K_G}^{1-j}\|_1$. For any desired
power of $t$ take $R=t^{-L}$ with $L$ larger than that
power plus the preceding polynomial loss for this
fixed $j$. This bounds the high part of the difference
by the desired power. The low part is rapid by the
operator norm estimate multiplied by the polynomial
rank. This proves (E10) without differentiating a
measurable sheet choice.

Thus the limit of the left side of (E9) multiplied
by the leading power of $\pi$ is given by (L1) on $f$.
Use the chart comparison of L6 on $F_t^0$ with the
smooth factor $P(A)/a(A)$ of value one at zero.

## E6. Excluding the other small-group elements

Write
$g_t(h)=\operatorname{Tr}(\omega(h)B_t)$.
For $h$ outside the inverse image of any neighbourhood
of the identity in the matrix group of $W$,
$$
                 |D g_t(h)|\le C_{D,l} t^l D_N(h)             \tag{E11}
$$
for every $l$ and every fixed word of compact
derivatives on the left. We prove this uniformly
even at singular Cayley denominators and at infinity.

Let $R$ be $T\mapsto Th^{-1}$ on $\mathcal X$ and use
an orthonormal real basis $(y_j,Ry_j)$ of its graph in
$\mathcal X\oplus\mathcal X$ for fixed Euclidean norms.
For $T$ in the compact support of (E8) the linear forms
$\ell_j(T)=\Omega((1-R)y_j,T)$ satisfy
$$
                    \sum_j|\ell_j(T)|^2\ge c>0.
$$
In fact the square root of the left side is the dual
norm of the graph functional
$(y,Ry)\mapsto\Omega(y,(1-R^{-1})T)$.
It is at least a fixed positive multiple of
$\|T(1-h)\|/(1+\|R\|)$, by taking a unit first
coordinate realizing the dual norm before graph
normalization. The least singular value of $T$ has
a positive lower bound on this compact set. Also
$\|R\|\le C\|h^{-1}\|=C\|h\|$ in signed orthonormal
coordinates and $\|1-h\|/(1+\|h\|)$ is bounded away
from zero on the stated complement. This proves the
bound also in a fixed neighbourhood of the supports.
When the matrix group is trivial the complement is empty.

Let $\mathcal T_h(b)$ be the trace against
$\operatorname{Op}(b(\sqrt t\,\cdot))$ as in (E9).
The undivided covariance equation used in E2 and
(E3) give
$$
     \mathcal T_h(\ell_j b)
                    =\frac{t}{2i}\mathcal T_h(\partial_{y_j+Ry_j} b).
                                                                  \tag{E12}
$$
Indeed the multiplication by the linear form before
scaling contributes $t^{-1/2}$, while the derivative
contributes $t^{1/2}$. Write a supported test as
$\sum_j\ell_j(\ell_j b/\sum_i\ell_i^2)$ and apply
(E12). The new tests have the same support and uniform
bounds on every fixed number of derivatives. All vectors
in the graph basis have both coordinates bounded by one.
Iterating gains arbitrary powers of $t$. The starting
bound is $C t^{-L}D_N(h)$ with a fixed $L$ for bounded
test families by D1, the product expansion in D4 and
scaling in (E1). This proves (E11) for the identity
derivative.

For a compact derivative put the differential of
$\omega$ on the right of $B_t$ by cyclically moving
a compact translation before differentiating. It is
a sum of quadratic products of the letters by (UT1).
By (E3) each such product gives scaled tests of the
same support with a fixed extra polynomial loss. Use
(E12) again to any desired order. This proves (E11)
with derivatives. Consequently cutting the smaller
integral of (E9) to a fixed neighbourhood of the
identity **in the matrix group**, with all its sheets,
costs $O(t^\infty)$ in trace norm by (D10). The
cutoff derivatives are supported on the same
complement for a smaller neighbourhood.

## E7. The scalar in the transfer limit

Put $l=\dim_{\mathbb R} H=n^2$. Normalize the tangent
measure $dY$ on its Lie algebra by the Haar density of
the **matrix** group. Use this and its dual $d\eta$
in the Fourier convention (T3). For $\nu$ in (E5)
define smooth densities
$$
            \nu_*(b_t\,dT)=w_t(\eta)\,d\eta .
$$
These are compactly supported on the dual of the
smaller Lie algebra and $w_t\to w_0$ in every smooth
seminorm. Indeed on the fixed compact support of
(E8) use finitely many submersion charts for $\nu$,
a smooth partition, and integrate in the other
coordinates. Compact support in the chart interiors
justifies all derivatives. This includes the
zero-dimensional target.

In the small chart $c(Y)$, take the identity lift
and denote its oscillator scalar of E2 by $a_H(Y)$.
Then (E4) and (E8) give the exact formula
$$
 \begin{split}
   g_t(c(Y))&=(2\pi)^{-m}t^{-m}a_H(Y)
                  \int e^{-i\eta(Y)/t}w_t(\eta)\,d\eta\\
            &=(2\pi)^{l-m}t^{-m}a_H(Y)\check w_t(Y/t).
 \end{split}                                                     \tag{E13}
$$
The factor $t^{-m}$ is the Jacobian on the real
$2m$-space. On a different sheet both $\omega$ and
$\sigma$ have the matching sign, so the product
of $g_t$ with $\sigma$ is unchanged. Each lift has
the reciprocal sheet mass. The factors cancel,
including on a two-point seed.

Let the leading exponents for $\pi,\sigma$ in L6 be
$d_G,d_H$ respectively, and let their cycles be
$\sum c_O O,\sum c_S S$. Equations (E9)–(E13) give
two limits of exactly the same trace,
$$
 \begin{split}
 \lim_{t\downarrow0} t^{d_G}\operatorname{Tr}\pi(F_t)
                &=\sum c_O\int_O f\,d\beta_O,\\
 \lim_{t\downarrow0} t^{m-l+d_H}\operatorname{Tr}\pi(F_t)
                &=(2\pi)^{l-m}\sum c_S\int_S w_0\,d\beta_S .
 \end{split}                                                     \tag{E14}
$$
For the second line, after E6 the local measure in (E13)
is multiplied by a fixed cutoff, the Haar Jacobian with
value one, and the smooth $a_H$ with value one. Rescaling
$Y$ by $t$ contributes $t^l$. Apply (L10) in the Cayley
chart, with equicontinuity for the varying tests. The
discarded part is rapid and both exponents are finite.
Whether the two exponents agree and how the right-hand
side integrates on the large orbits will follow from
the rank and reduction argument.
