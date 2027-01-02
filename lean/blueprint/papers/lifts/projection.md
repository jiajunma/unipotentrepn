# Uniform estimates after the compact projection norm

[#809](https://github.com/jiajunma/unipotentrepn/issues/809) · [(UF3)–(UF6)](../../src/chapters/written_givenform.tex) · [compact approximation](../ac/passage.md#v1-an-elementary-compact-approximation)

## P1. One finite-dimensional image for a fixed radius

Let $U$ be a strongly continuous unitary action on a complex Hilbert
space with finite multiplicities on the full compact group $K$.
Use the faithful finite-dimensional unitary compact embedding of V1
including the extra coordinate on either double cover, and normalized
Haar measure. Let $p$ be any norm with $p(w)\le\|w\|$ and
$p(U(k)w)=p(w)$ for $k\in K$. In (UF3) take
$p(w)=\sup_g H(g)^{-a}\|eU(g)w\|$ for $a\ge0$, a nonzero orthogonal
compact projection $e$, bi-compact-invariant height $H\ge1$ and
irreducible $U$. Right translation preserves the height on $K$,
and the common kernel is closed, invariant and misses any nonzero
vector in the image of $e$. These facts give the two norm properties.

Fix a real Lie basis $Y_1,\ldots,Y_d$, and put
$L(w)=\max_j\|dU(Y_j)w\|$ on smooth Hilbert vectors, with the
empty maximum zero. For every real $R\ge1$ there exists $A_R\ge1$
such that every such $w$ with $L(w)\le R\|w\|$ satisfies
$\|w\|\le A_R p(w)$. The vector may have infinitely many compact
types. Here is a proof keeping $R$ fixed throughout.

For $Z=\sum z_jY_j\in\operatorname{Lie}K$ the derivative along
$\exp(tZ)$ has norm $\|dU(Z)w\|\le(\sum|z_j|)L(w)$ by unitarity.
Integrating from zero to one bounds the translation error by the
same quantity. Choose an open neighborhood $O$ of one in $K$
covered by these exponentials with $\sum|z_j|\le1/(4R)$.
For a discrete compact group take $O=\{1\}$.

In a faithful unitary embedding of dimension $n\ge1$ put
$b(k)=(1+\operatorname{Re}\operatorname{tr}(k)/n)/2$.
One can always add a trivial line. Then $0\le b\le1$ and equality
to one forces $k=1$ by the squared Hilbert–Schmidt distance to
the identity. For nonempty $K\setminus O$ choose
$\max_{K\setminus O} b<r<1$. The open set $b>r$ has positive
measure by a finite translate cover. For the probability density
$f_m=b^m/\int_K b^m$ the mass off $O$ is at most
$(\max_{K\setminus O}b/r)^m/\operatorname{vol}\{b>r\}$.
Choose one $m$ with mass at most $1/8$, also possible when the
complement is empty. For $B w=\int_K f_m(k)U(k)w\,dk$ we get
$$
 \|Bw-w\|\le(1/4+2/8)\|w\|,\qquad p(Bw)\le p(w).
$$
For the second inequality pass from positive finite sums to the
integral using $|p(v)-p(w)|\le\|v-w\|$.

All left translates of $f_m$ belong to one finite-dimensional
translation-invariant space of polynomials of bounded degree in
entries and their conjugates. For each $w$, sending such a test
$f$ to $\int f(k)U(k)w\,dk$ intertwines left translation with $U|_K$
by substitution. Hence **all** $Bw$ lie in the sum $E$ of the
isotypes of that one test space. Complete reducibility there follows
by compact averaging, and $E$ is finite-dimensional by the given
finite multiplicities. If $E\ne0$, $p$ has a positive minimum $\mu$
on the Hilbert unit sphere of $E$ by continuity and separation.
Thus $\|w\|\le2\|Bw\|\le 2p(w)/\mu$. If $E=0$ the first bound
forces every eligible vector to vanish, and $A_R=1$ works.
If $d=0$ the bound at $R=1$ is already uniform in $R$.

## P2a. The implication for any fixed-radius constants

The following implication only uses homogeneity, nonnegativity and
the fixed-radius bounds on a vector space stable under scaling.
For each natural $n$ let $c_n$ be the least natural $c$ for which
$$
 \forall w,\qquad L(w)\le 2^n\|w\|\ \Longrightarrow\
                   \|w\|\le 2^c p(w).
$$
Existence follows from the assumed fixed-radius bounds
and unboundedness of powers of two.
If $c_{n+1}\le c_n+B$ for some natural $B$ and every $n$, induction
gives $c_n\le c_0+nB$. Given $R\ge1$, the least $n$ with $R\le2^n$
has $2^n\le2R$, also for $n=0$. Thus (UF3) holds with
$C=2^{c_0+B}$ and exponent $B$.

Otherwise for every natural $i$ there is $n_i\ge i$ with
$c_{n_i+1}>c_{n_i}+i$. Indeed a bound on a tail extends over
the initial segment by increasing it to dominate all the finitely
many earlier $c_{n+1}$. Failure of the defining estimate at
$n_i+1$ with exponent $c_{n_i}+i$ gives a nonzero witness.
Divide by its norm. Writing $h_i=2^{-n_i}$ and $C_i=2^{c_{n_i}}$
we have $h_i\to0$ and smooth vectors satisfying
$$
 \|w_i\|=1,\qquad h_iL(w_i)\le2,\qquad C_i p(w_i)<2^{-i}.
$$
For **every** smooth $u$ and each $i$,
$$
              \|u\|\le C_i p(u)+h_i L(u).                   \tag{P}
$$
If $L(u)\le2^{n_i}\|u\|$ use the first term alone by definition.
Otherwise the second term is larger than the left side.
This is (UF4) with no attainment or division by $p$ required.

## P2. Natural exponents in place of ratio suprema

Use the entire space of smooth vectors, which is stable under
scalar multiples. The two functions in P2a are absolutely
homogeneous there, and P1 supplies the fixed-radius bounds.
Hence P2a gives either the asserted polynomial bound or the
unit witnesses and inequality (P) on that space. Alternatively
[F5–F6](fixed-operator.md) supply the same input to P2a directly.

## P3. The quantifier on differentiated tests

For the bad sequence of P2 in positive dimension, take $B_i,Q,\chi$
as in (UF5), with $h_i,C_i$ as above. Assume the height is continuous,
symmetric and submultiplicative as there. For each fixed $g$,
$$
 C_i p(U(g)B_i(\phi))\le
 H(g)^a \max_{u\in\operatorname{supp}\chi}H(\exp Y(u))^a
              \|\phi\|_1 C_i p(w_i)\longrightarrow0.
$$
Indeed apply the translate inequality to the integrand and use
continuity of $p$. The maximum is independent of $i$.

For a **fixed** ordered word $Z_1,\ldots,Z_m$ form its scaled
derivative on $B_i$ before taking limits. On a chart the transpose
operator on tests for a single letter is
$T_{Z,h}f=-\sum_j\partial_j(b_Z^j(hx) f)$, where $b_Z$ is
the velocity of left multiplication by $\exp(tZ)$ in exponential
coordinates. It has value $Z$ at zero. The formula follows by
integration by parts against Lebesgue measure, with the factor $h$
from the scaled derivative. After the first integration every
test is still smooth and supported in the same compact chart
in the variable $hx$. Thus the iterated formula uses
$T_{Z_1,h}\cdots T_{Z_m,h}(\chi(hx)\phi)$, with the rightmost
operator applied first. Expand by the product rule. Each term
is a bounded smooth coefficient evaluated at $hx$, times
$h^r\partial^\beta\phi(x)$, $r+|\beta|=m$, where derivatives
of the cutoff count in $r$. The coefficients have compact
support inside the chart because each contains the cutoff or a
derivative of it. All terms with $r>0$ tend to zero in $L^1$.
For $r=0$ subtract $\chi(hx)(-1)^m\partial_{Z_1}\cdots
\partial_{Z_m}\phi$. The remaining coefficients tend pointwise
to zero and the Schwartz derivatives dominate integrably.
Unitarity bounds the vector error by that $L^1$ error.
No derivative of an unspecified small vector is taken.

Apply (P) to $U(g)B_i(\phi)$. Unitarity moves each differentiated
letter to $\operatorname{Ad}(g^{-1})Y_j$, with unchanged norm.
For fixed $g$ and the finite list of letters the limsup of the
maximum equals the maximum of the limsups. This gives (UF6).
Obtaining the polynomial conclusion in positive dimension still
uses the invariant character equations, contraction and the
frequency cutoff in the [remaining argument](../../src/chapters/written_givenform.tex).
The preceding steps start with a supplied action. Construction
of that action from a positive pair is [#808](https://github.com/jiajunma/unipotentrepn/issues/808).

## P4a. Scalar words on the smooth vectors

Take a supplied unitary action. Suppose its real
Lie algebra $\mathfrak g_0$ is represented faithfully by matrices,
is stable under Hermitian adjoint, and the group acts on it by
conjugation through the matrix projection. The group projection
may have a kernel. Set
$B(A,Y)=\operatorname{Re}\operatorname{tr}(AY)$ on this real algebra.
It is invariant and nondegenerate since $B(A,A^\dagger)>0$ for
$A\ne0$. For a real covector $\xi$ write $\xi(Y)=B(A_\xi,Y)$.
For $1\le j\le N$, the matrix size, form the homogeneous complex
polynomial on the real dual
$$
               P_j(\xi)=\operatorname{tr}(A_\xi^j).
$$
Extend the polynomial by complexifying its coefficients and
variables. Invariance on the real group follows by conjugation.
Its symmetric tensor therefore gives, on averaging the orderings
of its letters, a full-group-invariant word $z_j$ of degree at
most $j$ with degree-$j$ symbol $P_j$. Lie commutation follows
by differentiating the invariance, as commutators are derivations.
This construction works with complex-valued traces even when
the matrix representation after complexification has a kernel.

Assume there is a dense subspace $S$ of smooth vectors stable
under the Lie algebra on which these words act by scalars $\lambda_j$,
as in the invariant character hypothesis of (UF7). This also follows
for a simple admissible pair of smooth vectors with its full compact
action. Each invariant word preserves a nonzero finite compact
isotype, has an eigenvalue there, and its eigenspace in $S$ is a
nonzero subpair. For any smooth $v$ one has $z_jv=\lambda_jv$.
Indeed the formal adjoint word, reversing the real letters and
negating each with conjugated coefficients, acts on $S$ by
$\overline{\lambda_j}$ by testing against $S$ and skew symmetry.
Test the claimed equality for $v$ against $S$ once more. This
uses no continuity of an unbounded word on the Hilbert completion.

## P4. A real matrix criterion for the trace equations

Use the hypotheses of P4a. With the bad sequence of P2,
apply the scalar identity of P4a to $B_i(\phi)$
and multiply by $h_i^j$. The scalar term tends to zero by boundedness
of the integrals. Terms of smaller word length also vanish since
P3 gives boundedness after scaling by the corresponding lower power.
For the terms of length $j$, P3 gives
$$
                    Q(P_j(-\partial)\phi)=0.                \tag{T}
$$
Orderings agree on the constant derivatives. Only finitely many
fixed words occur, so the error remains small in norm.

## P5. Every real frequency has a usable neighborhood

A frequency with some $P_j(\xi)\ne0$ has an open neighborhood with
the same property. Otherwise $A_\xi$ is nilpotent. Indeed for
$D(t)=\det(1-tA_\xi)$, expansion of the inverse in the logarithmic
derivative gives $D'(t)=-D(t)\sum_{r\ge1}P_r(\xi)t^{r-1}$,
where higher traces have the same definition. The first $N$
coefficients on the right vanish and $\deg D'\le N-1$, so
$D=1$. Cayley–Hamilton gives $A_\xi^N=0$.

For every nilpotent $A_\xi$ the closure of its **real** adjoint
orbit contains zero. Minimize the squared Hilbert–Schmidt norm
on the intersection of the closure with the closed ball of
radius $\|A_\xi\|_{\rm HS}$. It is a global minimum since the
ball already contains an orbit point. The minimum matrix $A$
is still nilpotent. Put $Z=[A,A^\dagger]$. It is Hermitian and
belongs to $\mathfrak g_0$ by adjoint stability. The curve
$\operatorname{Ad}(\exp(tZ))A$ lies in the closure by continuity
and the group law, even if it leaves the ball. Its squared norm
has derivative zero at the minimum. By cyclicity this derivative is
$$
 2\operatorname{Re}\operatorname{tr}([Z,A]A^\dagger)
       =2\operatorname{Re}\operatorname{tr}(Z[A,A^\dagger])
       =2\|Z\|_{\rm HS}^2.
$$
Thus $A$ is normal and nilpotent. Directly,
$\ker A=\ker A^\dagger$ by equality of the two norms on each
vector, so $\operatorname{im}A$ intersects $\ker A$ trivially.
Descending the nilpotence exponent gives $A=0$.

Choose one $g$ in the actual group for which all
$|\xi(\operatorname{Ad}(g^{-1})Y_j)|<1/2$, possible by the
orbit closure statement and invariance of $B$. The same **fixed**
$g$ works on a neighborhood of $\xi$ by continuity. One can
minimize over the identity component throughout, so no change
of component or choice of global lift is needed.

## P6. Local tests by integration by parts only

In dimension $d>0$ it suffices to use
$F_\eta(x)=\int_{\mathbb R^d}e^{i x\cdot\xi}\eta(\xi)\,d\xi$
for $\eta$ smooth of compact support. This normalization does
not require any Fourier inversion theorem. Derivatives of
$F_\eta$ insert the corresponding linear factors, and integration
by parts any fixed number of times in a largest coordinate of
$x$ gives rapid decay for each derivative. For a test supported
in one neighborhood of the first kind in P5, the quotient
$\eta/((-i)^jP_j)$ extended by zero is a smooth compact test.
Its inverse integral acted on by $P_j(-\partial)$ equals $F_\eta$,
so $Q(F_\eta)=0$ by (T).

On a neighborhood of the second kind write
$\ell_j(\xi)=\xi(\operatorname{Ad}(g^{-1})Y_j)$ for the fixed $g$.
Use (UF6) of P3 $m$ times. Then $Q(F_\eta)$ is at most the maximum
over words of length $m$ of
$\|F_{\eta\prod_{\nu=1}^m i\ell_{j_\nu}}\|_1$, since
$Q(\phi)\le\|\phi\|_1$. Put $s=d+1$. Derivatives up to order $s$
of any of these new tests are bounded by
$C_{\eta,g}(1+m)^s 2^{-m}$, with support in the same compact set.
In each product rule step there are at most $1+m$ choices.
At most $s$ distinct linear factors can be hit, each at most
once, their derivatives are uniformly bounded for this finite
list, and all unhit factors have modulus at most $1/2$ there.
Use the undifferentiated estimate for $\|x\|\le1$ and $s$
integrations by parts in a largest coordinate otherwise.
The resulting bound for the absolute inverse integral is
$C'_{\eta,g}(1+m)^s 2^{-m}(1+\|x\|)^{-s}$, integrable with
norm tending to zero independently of the word. Hence
$Q(F_\eta)=0$ in this case too.

Cover the compact support of an arbitrary $\eta$ by finitely
many smaller balls with closures inside such neighborhoods.
Use a nonnegative bump in each neighborhood equal to one
on the respective smaller ball. Multiply $\eta$ by each bump
and divide by their sum where positive, extending by zero.
This is smooth since the support of $\eta$ lies inside that
open set. The resulting finite decomposition and subadditivity
give $Q(F_\eta)=0$ for every compact frequency test.

## P7. A nonnegative inverse integral and the contradiction

Choose a nonzero nonnegative smooth compactly supported $\psi$
and $\widetilde\psi(\xi)=\overline{\psi(-\xi)}$. Fubini on the
two compact supports gives
$F_{\psi*\widetilde\psi}=|F_\psi|^2$. This is nonnegative, integrable
and positive at zero. Divide by its positive integral to get
$\phi$ with integral one. Each
$\phi_\epsilon(x)=\epsilon^{-d}\phi(x/\epsilon)$, $\epsilon>0$,
is again the inverse integral of a compact smooth test by changing
variables in frequency. Thus $Q(\phi_\epsilon)=0$ by P6.

On the other hand, integrating along the one-parameter subgroup
and using P2 gives
$$
 \|(U(\exp(h_iY(x)))-1)w_i\|
     \le h_i\sum_j|x_j|L(w_i)\le2\sum_j|x_j|.
$$
Since $0\le\chi\le1$, the difference between $B_i(\phi_\epsilon)$
and $w_i$ has norm at most
$$
  2\epsilon\int \sum_j|x_j|\phi(x)\,dx
      +\int (1-\chi(h_ix))\phi_\epsilon(x)\,dx.
$$
Choose **one** $\epsilon$ making the first term less than $1/4$
by rapid decay. Then the second tends to zero by dominated convergence.
The unit norm of $w_i$ implies $Q(\phi_\epsilon)\ge3/4$,
a contradiction. This excludes exactly the second alternative of P2,
and proves (UF3) with a natural exponent uniformly for $R\ge1$
and every smooth vector. P1 already handled $d=0$.

The hypotheses on matrices hold in the positive compact frames of
[(UH1)](../../src/chapters/written_hilbert.tex). In those frames
the Cartan involution is negative Hermitian adjoint on the Lie
algebra. The determinant-one restriction is adjoint-stable and
the differential of a finite cover is an isomorphism. Heights
use the matrix projection and the compact embedding in P1 keeps
the extra sheet coordinate. The dense pair and its derivatives
are the ones supplied by integration when applying this argument
to a positive simple pair. The proof for a given action neither
requires a construction of a different action nor proves the
comparison (UF2) for an original smooth model.
