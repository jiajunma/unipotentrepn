# Taking traces through the unitary integral quotient

[Counting v4, Theorem 7.5](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=51) · [The test quotient](../../src/chapters/written_unitarylift.tex#L577) · [Positive actions](../counting/positive.md) · [#765](https://github.com/jiajunma/unipotentrepn/issues/765)

We need to pass an operator with Schwartz kernel through
the integral construction. The estimate on a dense space
in (UT4) has constants depending on the vectors. We first
prove the stronger integrated estimate on the **entire**
Hilbert space, with a single constant. We use a positive
function on flags to control convolution powers. This
requires neither a classification of tempered representations
nor a pointwise estimate uniform in all compact types.

Write $G,H$ for the groups of $V,W$ in one unitary step
of (UT5) with the Hom convention (A08). The complex
dimensions of $V,W$ are $N=n+k$ and $n$, respectively.
Here $k\ge k'\ge0$ with $k'$ the preceding width.
Keep the indicated bits and genuine characters, including
at dimension zero. We use compact probabilities. Haar on
a finite cover pushes to Haar on the matrix group. Denote
the oscillator by $\omega$, its Hilbert space by $\mathcal L$,
the smaller unitary representation by $\sigma$ on $\mathcal H$,
and the positive quotient completion by $\pi$ on $\mathcal P$.
Use the hypotheses of (UT4) on the invariant dense test
space and admissible finite length compact-finite pair of
$\sigma$. Pairings are linear in the first variable.

## D1. A positive function on the smaller group

On $H$ put $r$ equal to the smaller signature entry of
$W$, let $u_1\ge\cdots\ge u_r\ge0$ be its Cartan coordinates
and put $\rho_j=n-2j+1$. For any real $l\ge0$ define
$$
                 D_l(h)=\prod_{j=1}^r (\cosh u_j)^{-l}.
$$
In an orthonormal signed basis write $P(h)$ for the
positive-to-positive block. Its singular values are
the $\cosh u_j$ and additional ones, by the two compact
factors and the hyperbolic blocks. Thus
$D_l(h)=|\det P(h)|^{-l}$. In particular it is symmetric
under inversion. By the squeeze estimate of (UT4)–(UT5)
the coefficient of $\omega(1,h)$ between Schwartz
vectors is bounded by $D_N(h)$ times a product of fixed
Schwartz seminorms.

Take an orthonormal Witt basis with outer isotropic
lines paired to one. This means orthonormal for the
auxiliary positive metric. Use the maximal isotropic
flag of successive initial vectors. Write $t(h)$ for
the logarithms of the positive diagonal entries in
triangular factorization $h=\kappa a_t n_+$ with the
compact centralizer absorbed into $\kappa$. The
intervening definite block has diagonal identity in
$a_t$. The compact group is transitive on these flags.
Indeed an isotropic plane projects injectively to
both signed summands and the two projected Gram
matrices agree. Orthogonalizing the projected flag
and extending the frames gives compact transport.
Upper triangular isometries of the flag have diagonal
moduli $e^{t_i}$ with reciprocal opposites and a
unitary definite block, which gives the factorization.
The first $j$ column volume of $h$ is
$\exp(t_1+\cdots+t_j)$ by the triangular form. Hence
$t$ is continuous, left compact invariant, and
$t(gp)=t(g)+t(p)$ for a flag stabilizer element $p$.

With $\lambda_j=k'$ for every $j$, define
$$
 \varphi(h)=\int_{K_H}
              \exp\langle \lambda-\rho,t(hc)\rangle\,dc .
$$
It is positive, bi-compact, inversion symmetric by the
Cartan form of the inverse, and
$$
        \int_{K_H}\varphi(h c l)\,dc
                    =\varphi(h)\varphi(l).                    \tag{D1}
$$
Indeed in the inner flag integral factor $l c'$ into
compact and triangular parts. Use additivity and absorb
the compact factor by right invariance of $dc$.
Moreover
$$
         \varphi(h)\ \ge C\exp\langle\lambda-\rho,u\rangle
                                                               \tag{D2}
$$
with fixed $C>0$. Take $h=a_u$. On a fixed compact
neighbourhood of one of positive measure all leading
minors of $c$ of sizes through $r$ have absolute value
at least $1/2$. The first $j$ column volume after $a_u$
is at least $e^{u_1+\cdots+u_j}/2$ by that minor and
at most $e^{u_1+\cdots+u_j}$ by the exterior norm.
Thus $t_j(a_u c)-u_j$ stays bounded, giving (D2).
By (UT4), every coefficient between test vectors is
bounded by a constant depending on them times $\varphi$,
since the spare factor $e^{-\sum u_i}$ absorbs the
polynomial. For $r=0$ take $\varphi=D_l=1$.

## D2. An explicit convergent flag integral

We prove
$$
                  C_0=\int_H D_N(h)\varphi(h)\,dh<\infty .    \tag{D3}
$$
By compact invariance and Tonelli replace $\varphi$ by
the single exponential in D1. For $r>0$ peel off the
first isotropic line and its dual. The remaining
Hermitian matrix is $J_0=\operatorname{diag}(1,-1)$
in block notation with both sizes reduced by one.
In the chart of M1 and (M5) of
[the induction calculation](induction.md) use
$$
 h=c\operatorname{diag}(a,h_0,a^{-1})
 \begin{pmatrix}
  1&-z^\dagger J_0&i x-z^\dagger J_0 z/2\\
  0&1&z\\0&0&1
 \end{pmatrix},\qquad a=e^t>0,\quad x\in\mathbb R,
                 \quad z\in\mathbb C^{n-2}.
$$
Here $\dagger$ denotes ordinary conjugate transpose.
The displayed upper block follows by the isometry
equations and has Lebesgue Haar by triangular translation.
Absorb the scalar phase into $c$. The measure up to
a constant is $dc\,a^{2(n-1)}dt\,dh_0\,dz\,dx$, by
the weights one on $z$ and two on $x$. The remaining
triangular heights are those of $h_0$ by factorization
there.

Write $z=(v,w)$ in the two signed subspaces and let
$P,Q$ be the two top blocks of $h_0$. Set $L=P^{-1}Q$,
so $I-LL^\dagger=P^{-1}P^{-\dagger}>0$ by the isometry
equation. The new positive direction is the sum of the
two outer vectors divided by $\sqrt2$. The positive
block after removing $c$ has lower-right entry $P$,
upper-right row $-a v^\dagger/\sqrt2$, lower-left
column $(Pv+Qw)/\sqrt2$, and upper-left entry
$(a+a^{-1}+iax-a z^\dagger J_0z/2)/2$.
Taking its Schur complement yields
$$
  |\det P(h)|=|\det P|\,\frac a2
    \left|1+a^{-2}+i x+
       (\|v\|^2+\|w\|^2)/2+v^\dagger Lw\right| .
$$
Translate $x$ to remove the imaginary cross term.
The remaining quadratic term is positive Hermitian,
with twice its matrix having diagonal identity blocks
and off-diagonal blocks $L,L^\dagger$. Its determinant
up to a fixed factor is $|\det P|^{-2}$ by the other
Schur complement. Thus making the quadratic term
Euclidean costs a Jacobian equal to a fixed constant
times $|\det P|^2$ over the reals.

Rescale the complex variables by $\sqrt{1+a^{-2}}$
and the real centre by $1+a^{-2}$. We obtain
$$
  \int D_N(h)\,dz\,dx=
   C_{N,n}\, D_{N-2}(h_0)\,a^{-N}
                     (1+a^{-2})^{n-1-N}.
$$
Indeed the remaining integral in $x$ is a constant
times $(1+\|z\|^2)^{1-N}$, finite for $N>1$ before
integrating in $z$, and the latter integral converges
for $N>n-1$ by real dimension $2(n-2)$. These hold
whenever a line is peeled off. With Haar and the first
exponential factor the integral in $t$ becomes a
constant times
$$
          \int_{\mathbb R} e^{k't}(2\cosh t)^{-k-1}\,dt .
$$
It converges even at $k'=k$. The remaining parameters
are $N-2,n-2$ with the same $k,k'$ and the shifted
list of $\rho_j$. Iterate to the compact case. This
proves (D3), also with any determinant cover.

## D3. From the dense test space to uniform estimates

For nonnegative bi-compact functions the integral
against $\varphi$ of a convolution is the product of
the integrals, by inserting a compact average and
(D1), with Tonelli throughout. In particular the
integrals for $D_N$ and $D_N*D_N$ are $C_0$ and
$C_0^2$. The convolution is finite everywhere since
$D_N$ is square integrable by the radial bound in
(UT4) and $N>\rho_1$ in noncompact rank.

For either kernel $D$ and bounded compactly supported
measurable $f$ with $|f|\le D$ let $T=\sigma(f)^*\sigma(f)$.
For each test vector $v$ and integer $m\ge1$ the estimate
of D1 gives
$$
     0\le (T^m v,v)\le C_v
               \left(\int D\varphi\right)^{2m}.
$$
Expand the convolutions, take absolute values and use
symmetry of $D$. For unit $v$ repeated Cauchy–Schwarz
bounds $(Tv,v)$ by $(T^{2^j}v,v)^{1/2^j}$. Letting
$j$ grow removes $C_v$. Density then yields
$\|\sigma(f)\|\le\int D\varphi$. Choose the phase of
$f$ to cancel that of a coefficient on increasing
compact sets. Monotone convergence proves for arbitrary
Hilbert vectors
$$
   \int_H D(h)|(\sigma(h)v,w)|\,dh
             \le\left(\int D\varphi\right)\|v\|\,\|w\|.         \tag{D4}
$$
Thus for a function dominated by a multiple of $D$
one can define its integrated operator weakly by
absolutely convergent coefficients. The same estimate
applies to the resulting operator norm.

## D4. Trace class on the quotient

For $a$ Schwartz in the oscillator set
$q_a v=[a\otimes v]\in\mathcal P$ initially on the
test space. By (UT5), D1 and (D4) it extends to a
bounded map $\mathcal H\to\mathcal P$ with bound a
fixed Schwartz seminorm in $a$. It satisfies
$$
 q_{\omega(h)a}=q_a\sigma(h^{-1}),\qquad
 \pi(g)q_a=q_{\omega(g)a},\qquad
 q_a^*q_b=\int_H(\omega(h)b,a)\sigma(h)\,dh .                   \tag{D5}
$$
The first two identities follow on the dense tests
from the balanced construction, the third from (UT5)
with absolute convergence on all vectors. Here the
factor of the product acting by $\omega$ is indicated
by the group variable. Use the compact Laplacian of
$K_H$ in T1. By differentiating the first formula
on finite vectors,
$q_a D_{K_H}^j=q_{D_{K_H}^j a}$ on them, with the
operator on the right in the oscillator. The latter
map has operator norm bounded by another Schwartz
seminorm by smooth covariance. As $D_{K_H}^{-j}$ on
$\mathcal H$ is trace class for $j$ large by T1,
$q_a$ is trace class between Hilbert spaces with a
Schwartz seminorm bound. In particular it is
Hilbert–Schmidt.

For an operator $B$ on $\mathcal L$ with Schwartz kernel
put
$$
  B=\sum_\nu b_\nu a_\nu^*,\qquad
  \mathcal Q(B)=\sum_\nu q_{b_\nu}q_{a_\nu}^*,\qquad
  f_B(h)=\operatorname{Tr}_{\mathcal L}(\omega(h)B),            \tag{D6}
$$
where $b a^*$ sends $x$ to $(x,a)b$. Use an expansion
absolutely summable for each product of Schwartz
seminorms of the two factors. Here is an elementary
construction with bounds. In each variable translate
a fixed smooth partition of unity on unit cubes,
obtained by dividing a compact bump by the sum of
its integer translates. Expand each cut kernel on a
larger translated periodic box in a double Fourier
series. Multiply the separate exponentials by
translated cutoffs equal to one on the smaller
support and supported inside the larger box. In the
two cube indices and the two Fourier indices the
coefficients decrease faster than every inverse
power by the Schwartz bounds and integration by
parts, with each estimate controlled by a fixed
kernel seminorm. The cut exponentials have polynomial
seminorm growth. This proves the required summability
and continuity, including convergence of the operator
series and the second series in trace norm. It also
proves that the trace of a Schwartz kernel is its
diagonal integral by passing from a single product.

To check independence and the trace identity, for a
single product use (D5) and cyclicity. For the sum
we have $f_B(h)=\sum_\nu(\omega(h)b_\nu,a_\nu)$,
bounded absolutely by $D_N(h)$ times a kernel
seminorm. By the trace norm bound on $q$ and (D4) on
coefficients,
$$
     \sigma(f_B)=\sum_\nu q_{a_\nu}^*q_{b_\nu},\qquad
     \operatorname{Tr}_{\mathcal P}\mathcal Q(B)
           =\operatorname{Tr}_{\mathcal H}\sigma(f_B).         \tag{D7}
$$
The integral on the left is weak and the sum on the
right trace norm convergent. The following identity
also proves independence of $\mathcal Q(B)$ itself.

## D5. A weak average sufficient for the character

Let $F$ be a finite complex measure on $G$.
Suppose $B$ as in D4 satisfies
on Schwartz vectors
$$
   \omega(F)=\int_H\omega(r) B\omega(r)^{-1}\,dr               \tag{D8}
$$
in the weak sense. For the right side, absolute
convergence against Schwartz vectors follows from
D1 applied twice and square integrability of $D_N$.
We claim the precise trace identity
$$
      \pi(F)=\mathcal Q(B),\qquad
      \operatorname{Tr}\pi(F)=\operatorname{Tr}\sigma(f_B).   \tag{D9}
$$

Test $\mathcal Q(B)$ between $q_c v$ and $q_d w$
with $c,d$ Schwartz and $v,w$ in the dense test space.
By (D5) the term for $b a^*$ is
$$
 \int_{H^2}(\omega(h)c,a)(\omega(l)b,d)
                         (\sigma(lh)v,w)\,dh\,dl .
$$
For the product of weak integrals take first compact
cutoffs in both variables. Removing them successively
gives the product by weak convergence in each variable
with the other held fixed, and gives this double
integral by domination with
$D_N(h)D_N(l)|(\sigma(lh)v,w)|$ times seminorms.
The integral is bounded by (D4) for $D_N*D_N$, also
after summing the seminorm bounds in (D6). Substitute
$r=h^{-1}$ and $s=lh$, with product Haar unchanged by
unimodularity. The inner integral in $r$, summed over
the products, is
$$
       \int_H(\omega(s)\omega(r)B\omega(r)^{-1} c,d)\,dr .
$$
It depends only on $B$, proving the independence in
D4 even without (D8), by density of these tensors in
the quotient.

Under (D8) this becomes $(\omega(s)\omega(F)c,d)$.
Integrating it against $(\sigma(s)v,w)$ gives exactly
$(\pi(F)q_c v,q_d w)$ by (UT5). To justify this last
interchange, in the joint estimate of (UT4)–(UT5)
bound $2\sum_{i,j}\min(u_i,v_j)$ by $2r\sum_j v_j$,
where $v_j$ are the large positive singular logarithms.
The term $-n\sum_j v_j$ absorbs this bound since
$2r\le n$. Thus $D_N(s)$ times seminorms is a majorant
uniform in $g$. Now (D4) gives absolute convergence. Density proves the operator equality
and (D7) proves the trace assertion.

## D6. Distribution tests with tails on the smaller group

For later use, let $f$ be smooth on $H$ with its
derivatives through order $2j$ under left compact
translations bounded by $A D_N$, where $j$ is so large
that $D_{K_H}^{-j}$ on $\mathcal H$ is trace class.
Then
$$
          \|\sigma(f)\|_1\le C A .                             \tag{D10}
$$
Indeed by (D4) each differentiated function gives a
bounded weak operator with norm at most a constant
times $A$. Pair with compact-finite vectors, change
variables by left compact multiplication and move
the derivatives to the function. The derivative
identities follow by dominated convergence, using
left compact invariance of $D_N$ and (D4). Applying
the inverse compact power proves (D10) by density.
The derivatives of $f_B$ have such bounds since the
compact Lie letters may be put on the outside
Schwartz vector and the sum in (D6) has the stated
seminorm control. This permits the character test
in (D9) to be localized with an actual trace norm
estimate on the discarded part.
