# Integrating the positive pair by finite polar subdivisions

[JAMS, Theorem 2.1](https://doi.org/10.1090/jams/1082) ·
[(UH1)–(UH4)](../../src/chapters/written_hilbert.tex) ·
[Given action and simple quotients](forms.md) ·
[The compact projection test](projection.md) ·
[#808](https://github.com/jiajunma/unipotentrepn/issues/808) ·
[#809](https://github.com/jiajunma/unipotentrepn/issues/809)

## I0. The domain of the construction

Use the real matrix groups of Table 2.1,
their specified covers and the indicated
determinant-one subgroups. Let $M$ be a
nonzero simple admissible finitely generated
pair with the **full** compact action, smooth
on each finite compact span, with the given
compact differential and covariance. Give
it a positive definite Hermitian form with
(UH1) for every compact element and real
Lie letter. Write $\mathcal H$ for its
completion, with $M$ identified with its
dense image, and $P(k)$ for the continuous
unitary compact action there. We give the
integration argument with two finite
estimates and a local comparison along the
polar decomposition. It gives the action
on this very Hilbert space, and in particular
an input to the estimate of P7. It does
not assert that a given smooth action on a
different space is its space of smooth vectors.

Use the real Lie algebra with a compact
invariant norm $|\,|$ and write $Xv$ for the
given derivative. The compact completion,
matrix polar decomposition, and the bound
(UH2) are the inputs from
[chapter 28](../../src/chapters/written_hilbert.tex).
Recall how to read their constants. For a finite
sum $E$ of full compact types, the degree
$m$ span on $E$ is compact stable. Each of the
skew operators of an orthonormal compact basis
has norm there bounded by $a_E+bm$ for $b$
independent of $E$. One can see this one
operator at a time. Diagonalize it on $E$ and
on the complex Lie algebra with its compact
invariant metric. Words of length at most
$m$ in these eigenletters on the eigenvectors
span. Their eigenvalues are sums by the
bracket rule, and unequal eigenvalues are
orthogonal in the given form. The signed
Casimir is symmetric, preserves $E$ by
compact invariance and commutes with the
letters. Its eigenvalues on this span are
among its eigenvalues on $E$. Therefore
the identity before (UH2) bounds the sum
of the squared norms of noncompact letters
by a quadratic in $m$ with leading coefficient
independent of $E$. Cauchy–Schwarz and
iteration give
$$
     \|X_1\cdots X_r v\|\le C^r(a)_r
                            |X_1|\cdots|X_r|\|v\|,\qquad v\in E,
                                                               \tag{I1}
$$
where $(a)_0=1$, $(a)_{r+1}=(a+r)(a)_r$,
$C\ge1$ independent of $E$ and $a=a_E'$
a positive integer. No generator bound is
taken over the entire infinite module.
In particular spectra can be estimated
without choosing a norm on a quotient.

For comparison, [Neeb, Theorem 6.8, p. 22](https://arxiv.org/pdf/1002.4792#page=22)
integrates a star representation on a
dense domain for a 1-connected BCH Lie
group under the Banach and analytic vector
hypotheses or the equianalytic hypothesis.
The form and (I1) give precisely skew action
and a common ball of convergent exponential
series here. Passing from a simply connected
integration theorem to the specified group
would still require its periods and its
components. I4–I5 below use only the two
polar coordinates and a finite product of
local unitaries.

## I1. Unitarity using polynomial approximants

Let $b$ bound the bracket by $b|X||Y|$.
Choose $r_0>0$ with $2Cr_0\le1/2$ and
$br_0\le1/2$. For $|Z|\le r_0$ put
$$
         S_N(Z)v=\sum_{j=0}^N Z^j v/j!.
$$
Since $(a)_j/j!=\binom{a+j-1}{j}\le 2^{a+j-1}$
by binomial expansion, each summand has
norm at most $2^{a-1-j}\|v\|$. Thus the
sums converge uniformly on this ball on
each $E$ to a continuous linear-in-$v$
expression $U_Zv$. We always use such an
$E$ containing the input vector. For one
additional letter there is the uniform bound
$$
 \|Z^j Wv/j!\|\le A_E 2^{-j}|W|\|v\|,\qquad
                   A_E=C a\,2^a.                               \tag{I2}
$$
Indeed $(a)_{j+1}/j!=a\binom{a+j}{j}$.
In particular
$\|(U_Z-S_N(Z))Wv\|\le A_E2^{-N}|W|\|v\|$.

For $t\in[0,1]$ the derivative of
$S_N(tZ)v$ differs from $Z S_N(tZ)v$
by $-t^N Z^{N+1}v/N!$, of norm at most
$A_E2^{-N}|Z|\|v\|$. In the derivative
of its squared norm the term involving
$Z S_N(tZ)v$ has zero real part by (UH1).
The norm of the polynomial is at most
$2^a\|v\|$. The real mean value inequality
now gives
$$
  \left|\|S_N(Z)v\|^2-\|v\|^2\right|
       \le 2^{a+1} A_E 2^{-N}|Z|\|v\|^2 .
$$
Letting $N$ grow gives an isometry on $M$.
It extends by completion. On $M$ moving
powers across the form shows that the
adjoint of this extension equals $U_{-Z}$
by density. Since both are isometries,
both are unitary. On a general vector $w$
strong continuity follows by comparison
with $v\in M$ at cost $2\|w-v\|$.
Covariance follows on every polynomial
by conjugation by $P(k)$ and passes to
the limit. For $Z\in\mathfrak k_0$ the
polynomial limit acts on each compact
span by its usual matrix exponential, so
$U_Z=P(\exp Z)$ there and on completion.

## I2. The logarithmic derivative with a finite triangular sum

For a $C^1$ curve $Z=Z(t)$ in the indicated
ball put $W=Z'(t)$ and define in the
finite-dimensional Lie algebra
$$
           L(Z,W)=\sum_{m\ge0}\frac{(-1)^m}{(m+1)!}
                                      (\operatorname{ad} Z)^m W .
$$
On every compact parameter interval one has
$$
 \frac{d}{dt} U_{Z(t)}v=U_{Z(t)} L(Z(t),W(t))v\qquad (v\in M).    \tag{I3}
$$
For a finite sum the exact identity is
$$
 \frac{d}{dt} S_{N+1}(Z)v=
 \sum_{m=0}^N \frac{(-1)^m}{(m+1)!}
                   S_{N-m}(Z)((\operatorname{ad} Z)^m W)v .
                                                               \tag{I4}
$$
Indeed $WZ^i=\sum_{m=0}^i(-1)^m\binom{i}{m}
 Z^{i-m}((\operatorname{ad} Z)^mW)$ by
one commutation and Pascal induction.
In the derivative of $Z^{n+1}$ sum this
over the $n+1$ insertions. The finite
sum of the coefficients $\binom{i}{m}$
over $m\le i\le n$ is $\binom{n+1}{m+1}$
by telescoping. Dividing by $(n+1)!$
and collecting the finite triangle proves
(I4).

For $0\le m\le N$ the error of replacing
$S_{N-m}$ by $U_Z$ in that term is at most
$A_E2^{-(N-m)}2^{-m}|W|\|v\|$ by (I2).
The missing tail of $U_Z L(Z,W)v$ has
norm at most $A_E2^{-N}|W|\|v\|$ since
$\|W'v\|\le A_E|W'|\|v\|$ and $U_Z$ is
unitary. The total error is bounded by
$$
                  A_E(N+2)2^{-N}|W|\|v\|.                      \tag{I5}
$$
This tends to zero uniformly. Hence the
derivatives converge to the continuous
expression on the right of (I3). For
instance integrate (I4) from any fixed
time and take the uniform limit, using
(I5) times the length of the interval.
This proves (I3) using only a finite
reindexing. The same computation for
the defining matrices gives
$(\exp Z)'=\exp Z\, L(Z,W)$. In the
last estimate use the ordinary matrix
bound for $\exp Z$ on the ball in place
of isometry. Equivalently (I4) in
finite dimension tends to this identity
by the exponential norm majorant.

## I3. Comparing two local exponentials

Here is a useful uniqueness test. Let $A(t)$
be unitaries for $0\le t\le1$ such that
for every $v\in M$ the vector $A(t)v$ is
$C^1$ with derivative $A(t)Yv$, where
$|Y|\le r_0$. Then
$$
                        A(1)=A(0)U_Y .                         \tag{I6}
$$
In fact the derivative of
$A(t)S_N((1-t)Y)v$ is just
$$
               \frac{(1-t)^N}{N!} A(t)Y^{N+1}v .
$$
This is differentiation of a finite
sum of vector functions. Consecutive
terms cancel. Its norm is at most
$A_E2^{-N}|Y|\|v\|$ by (I2). Compare
the two endpoints by the mean value
inequality, pass to the limit and use
density. The argument does not require
$A(t)$ to preserve $M$.

Take $A(t)=U_{Z(t)}$ with
$Z(t)=\log(\exp X\exp(tY))$ for sufficiently
small real $X,Y$. The matrix ball can be
chosen independently of $v$ and uniformly
for $0\le t\le1$ by continuity, with
$|Z(t)|<r_0$. The logarithm is smooth
on this chart, and lies in the Lie
algebra by the inverse, adjoint, real
and quaternionic equations of chapter 28.
For a determinant-one subgroup its trace
is zero since it is small and the
exponential of the trace is one. On
a cover use one identity sheet. The
matrix identity of I2 gives $L(Z,W)=Y$
after cancellation, since the differential
of the matrix projection is injective.
Thus (I3) gives exactly the hypothesis
of (I6). We conclude
$$
                U_{\log(\exp X\exp Y)}=U_X U_Y                \tag{I7}
$$
on completion. If the Lie algebra is
zero all these assertions hold with
$U_0=1$.

## I4. A local action on a group with polar decomposition

This part needs no series. Suppose
$g=k(g)\exp X(g)$ are continuous unique
polar coordinates on $G$, $X(g)\in\mathfrak p_0$,
with $\mathfrak p_0$ compact invariant.
Let $P$ be a strongly continuous unitary
action of $K$. Suppose $F$ is a strongly
continuous unitary map on an identity
chart, $F(1)=1$, equal to $P$ on compact
elements there, covariant for conjugation
by $K$, and multiplicative for sufficiently
small factors as in (I7). Fix an open
identity neighborhood $V$ such that for
any $a,b\in V$ the product is in the
chart and $F(ab)=F(a)F(b)$. Take
$\delta>0$ with $\exp\{X:|X|<\delta\}$
inside $V$, for a compact invariant norm.
Define
$$
        \Pi(g)=P(k(g))\,F(\exp(X(g)/N))^N ,
        \qquad N\ge1,\quad |X(g)|<N\delta .                   \tag{I8}
$$
Then $\Pi$ is a strongly continuous unitary
representation. It restricts to $P$, and
coincides with $F$ near one.

First the expression does not depend on
$N$. On refining to $Nm$ all partial products
within one old step are exponentials of
multiples $j/(Nm)$ of $X(g)$ for
$0\le j\le m$, so stay in $V$. Induction
and multiplicativity give the same factor.
Compare two choices by their product as a
common refinement. Locally one $N$ works
by strict inequality. Finite products of
strongly continuous unitaries are strongly
continuous, by adding and subtracting one
mixed product and using isometry. This
proves continuity. At one both polar
factors are in $V$ on a sufficiently small
neighborhood and $N=1$ is allowed. Hence
$\Pi=F$ there. For compact $k$ use $X(k)=0$.

For fixed $g$ choose $N$ as in (I8).
For $g'$ close to $g$ keep this $N$ and
write
$$
   a=\exp(X(g)/N),\qquad b=\exp(X(g')/N),\qquad
   h_j=(k(g)a^j)^{-1}k(g')b^j,\quad 0\le j\le N .
$$
All $h_j$ belong to $V$ after shrinking
around $g$, since this is a finite list
and every $h_j$ equals one at $g'=g$.
Use the group identity $a h_{j+1}=h_j b$
to get
$$
    F(a) F(h_{j+1})=F(h_j) F(b),\qquad
    F(a)^N F(h_N)=F(h_0) F(b)^N .                              \tag{I9}
$$
The second equality follows by induction
starting with $F(h_0)$. Here $h_0=k(g)^{-1}k(g')$
is compact and $h_N=g^{-1}g'$. Consequently
$$
                     \Pi(g')=\Pi(g) F(g^{-1}g')                \tag{I10}
$$
for $g'$ near $g$. The size of this
neighborhood can depend on $g$.

For real $Y$ the function
$\Pi(g\exp(tY))\Pi(\exp(tY))^{-1}$
is locally constant on $\mathbf R$.
Indeed (I10) at both base points adds
the same small right factor $F(\exp(sY))$
in numerator and denominator for a shift
by $s$. By connectedness it equals $\Pi(g)$.
Thus the multiplication law holds on
the right by every exponential. On the
right by $k\in K$, the new polar coordinates
are $k(g)k$ and $\operatorname{Ad}(k^{-1})X(g)$.
Use covariance in (I8) to obtain the law
there too. Every element has these two
factors, proving the assertion. This
finite calculation works component by
component and uses no choice of a
contracting homotopy or lift of a loop.

## I5. The specified group and the dense smooth vectors

Take $F(\exp X)=U_X$ on a small invariant
chart from I1–I3. If an element of this
chart is in $K$, its logarithm is compact
by the adjoint-inverse matrix equation on
the identity sheet. Thus every hypothesis
of I4 holds by the polar calculation of I0.
All products in (I9) take place in the
given group. In particular every compact
component and each deck operator has
its prescribed action by (I8). A common
kernel acting trivially on the pair still
acts trivially on completion. The case
$G=K$, including a finite group, simply
uses the given compact action.

For $v\in M$ we have
$\Pi(\exp X)v=v+Xv+O_v(|X|^2)$
on a smaller ball by the binomial
estimate of I1, summing from degree two.
This gives the derivative along all
real directions at once. In group charts
the derivative at $g$ on a tangent vector
$W$ is
$$
            \Pi(g)\big((dL_{g^{-1}}W)v\big).
$$
Indeed left translation reduces the
difference quotient to the identity.
In a fixed Lie basis this is a finite sum
of smooth scalar coefficients linear in
$W$ times the continuous orbit maps of
$X_i v\in M$. Thus the maps on $M$ are
$C^1$. Inductively if all are $C^j$ the
same formula makes all of them $C^{j+1}$.
This proves smoothness on the dense
pair. Any other strongly continuous
unitary action with the same compact
action and derivatives has derivative
$A(t)Yv$ on each small one-parameter
subgroup by multiplication. This is
continuous on $M$ as a function of $t$.
Apply (I6) and then (I8) to prove equality
on the entire group.

By the compact completion assertion of I0,
the compact-finite vectors are exactly $M$.
For irreducibility let $Q$ be the orthogonal
projection onto a closed invariant subspace.
The orthogonal complement is invariant
by unitarity, so $Q$ commutes with the
action. It preserves the compact-finite
part by taking the finite orbit span to
its image. Differentiating on $M$ shows
that $Q(M)$ is a subpair. Simplicity
gives zero or $M$. By density and $Q^2=Q$
this gives zero or identity on completion.
This proves precisely the integration
assertion for a positive simple pair.

## I6. Applying the frequency estimate

In the action of I5 the Lie algebra of
the matrix image is adjoint-stable in
the positive frame. The trace polynomials
of [P4](projection.md) are therefore
available, and their symmetrizations in
the enveloping algebra are invariant
under all components, by conjugation in
the matrix projection and the permutation
of factors in symmetrization. They
commute with Lie letters by differentiating
invariance. On $M$ each is scalar. Indeed
it preserves a nonzero finite-dimensional
compact isotypic subspace by full compact
invariance. The kernel after subtraction
of an eigenvalue there is a nonzero
subpair. This checks the scalar input
of P4 directly. The dense pair consists
of smooth vectors with the given derivatives
by I5. All compact multiplicities are the
original finite ones.

Fix any occurring compact type and its
nonzero orthogonal projection $e$. For
the height and derivative norm of P1,
and any $a\ge0$, all hypotheses of P7
now hold. In particular the weighted
supremum is separating, since a vector
whose entire orbit is killed by $e$
has closed invariant span contained in
$\ker e$ and I5 gives irreducibility.
Hence for some $C>0$ and integer $d\ge0$
$$
   \|w\|\le C R^d \sup_{g\in G} H(g)^{-a}\|e\Pi(g)w\|
   \quad\text{if}\quad R\ge1,\quad L(w)\le R\|w\|
$$
for every smooth $w$ in this completion.
This supplies the actual pair application
of (UF3), also for a positive simple
quotient once its form is constructed.
The comparison of the original given
smooth action with its pair remains
the separate argument of [F1–F3](forms.md).
