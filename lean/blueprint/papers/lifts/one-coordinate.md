# A single compact coefficient on the input of JAMS Theorem 2.1

[The ten rows](../THEOREM21.md) ·
[The ideal on this space](theorem21-input.md) ·
[One frequency](one-frequency.md) ·
[#707](https://github.com/jiajunma/unipotentrepn/issues/707) ·
[#809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[#810](https://github.com/jiajunma/unipotentrepn/issues/810)

We give the passage back to (2.2) with one complex
coefficient and one finite-dimensional calculation.
The compact group is always the full preimage. Write
$(v,w)$ for the inner product linear in $v$. In the
Lean convention read it as the inner product with
arguments $w,v$. We use real parts or squared norms
in all estimates.

## I146. Fixing the coefficient before taking the exponent

Let $\pi$ on $F$ be the given input. By [M0–8](trace-finiteness.md)
and [I21–23](theorem21-input.md), $M=F_K$ is dense,
simple and admissible as a pair and has the required
stable annihilation and sector. In the argument here
allow a pair isomorphism $r:M\to S$ onto a simple pair
with a positive invariant form. In the application we
can use $S=M$ after transport of the form along the
family isomorphism. Let $U$ on $\mathcal H$ be the
specified irreducible unitary completion of [I5](polar.md).
The inclusion of $S$ identifies it with the full smooth
compact-finite part of $\mathcal H$.

Choose a unit $u\in S$ belonging to one compact isotype
$\tau$. Such a choice exists by splitting any nonzero
finite compact span. Define
$$
 \ell(w)=(w,u),\qquad Pw=\ell(w)u,\qquad
 T(x)=\ell(r(e_\tau^F x)).
$$
Here $e_\tau^F$ is the compact projector on the given
space. Its image is finite dimensional by M0 and M4
and its map into that image is continuous. Hence $T$
is a continuous linear functional on $F$. The operator
$P$ on the Hilbert space is a nonzero contraction.
There is no condition on the compact multiplicity of
$\tau$ other than finiteness. In particular the line of
$u$ need not be compact invariant.

On $M$ we have $T=\ell r$ by compact orthogonality
and $K$-equivariance. For every $g\in G$ and $v\in M$,
$$
                       T(\pi(g)v)=\ell(U(g)r(v)).             \tag{I146}
$$
Indeed the difference is smooth on the group, linear in
$v$, vanishes on $K$ and has right derivative at $X$
the difference for $d\pi(X)v$. On this pair the real
trace Casimir is scalar by M5. Apply [L4](local-casimir.md),
or take this coordinate in L5. These identities only
apply $r$ to vectors in its algebraic domain.

In the positive defining frame put
$H(g)=1+\|g\|_{\rm HS}^2+\|g^{-1}\|_{\rm HS}^2$,
using matrices downstairs in a cover. It is symmetric,
continuous and bi-invariant under $K$. Submultiplicativity
follows by Cauchy–Schwarz on the matrix products for
$gh$ and $h^{-1}g^{-1}$. For size zero it is one.
Use (UF1) of M8 just for $|T|$ to get $a\ge0$ and
a continuous seminorm $q$ on $F$ such that
$|T(\pi(g)x)|\le H(g)^a q(x)$ for all $g,x$. Thus
$$
 p(w)=\sup_g H(g)^{-a}\|P U(g)w\|,\qquad p(r(v))\le q(v).
                                                               \tag{I147}
$$
The bound on each term by $\|w\|$ shows this is a
finite seminorm with $|p(w)-p(w')|\le\|w-w'\|$.
Its kernel is the intersection of the kernels of
$\ell U(g)$, hence a proper closed invariant subspace.
It is zero by irreducibility. Substitution $g\mapsto gh$
gives $p(U(h)w)\le H(h)^a p(w)$ since $H(gh)\le H(g)H(h)$ gives
$$
 H(g)^{-a}\|P U(gh)w\|
   \le H(h)^a H(gh)^{-a}\|P U(gh)w\|.
$$
For $h\in K$ right invariance gives equality
with $p(w)$ directly, even though $H(h)$ can exceed one.

## I147. Polynomial observation for an arbitrary nonzero contraction

Use any strongly continuous irreducible unitary action
$U$ on $\mathcal H$ for the matrix groups of
[F5](fixed-operator.md), including the determinant-one
variants with the same compact and Lie tests. Assume
finite multiplicities for the full compact group,
a dense compact-finite part of smooth vectors and the
scalar trace words of [P4a](projection.md) there.
No special packet is needed. For any nonzero bounded
complex linear $P$ on $\mathcal H$ of norm at most one
set $p(w)=\sup_g H(g)^{-a}\|P U(g)w\|$ for any
fixed $a\ge0$ with the height of F5. We have
$p(w)\le\|w\|$, $p(U(k)w)=p(w)$ and
$p(U(h)w)\le H(h)^a p(w)$ by right compact
invariance and $H(gh)\le H(g)H(h)$ as in I146. The kernel is
the common kernel of $P U(g)$, hence closed,
proper and invariant, so zero. Choose the basis $Y_j$
of [L1](local-casimir.md). Write $W$ for the smooth vectors
with their inherited norm and $L(w)=\max_j\|dU(Y_j)w\|$,
zero for an empty list. Then for some $C>0$ and natural $b$
$$
  R\ge1,\quad L(w)\le R\|w\|\quad\Longrightarrow\quad
                \|w\|\le C R^b p(w)\qquad(w\in W).          \tag{I148}
$$

We check the change of test in [F1–6](fixed-operator.md)
and [S1–8](one-frequency.md). In F1–4 compact averaging
uses only the compact invariance, domination and separation
of $p$. The finite-rank operator $B_R$ is built from an
auxiliary compact matrix coefficient, independently of $P$.
Every compact translate of the input has the same $p$.
Hence the nonnegative weighted combinations and their
normalized limits satisfy $p(B_Rw)\le p(w)$ by continuity.
The common finite-dimensional image and the half-norm error
on $L(w)\le R\|w\|$ are unchanged. A real spanning list for
the image is a complex spanning list together with its
multiples by $\mathrm i$. This proves
[compactApproxAt](../../../CombUnipotent/Unitary/UFFixedModel.lean)
for every radius, with $j:W\to\mathcal H$ the real-linear
isometric inclusion. In Lie dimension zero use the
fixed-radius estimate at one.

For the actual groups [F14–16 and I168–169](common-observation.md)
give the finite image for abstract tests, the full compact
frame and the hypotheses of the simultaneous column estimate.
In positive dimension [P2a](projection.md) applies.
In the bad alternative take $h_i,C_i,w_i$ there. Use
the **same** test $C_i p$ on the inherited real space
of $W$ for S1–2. In S3–4 every test operator has
$p$-bound given by the integral of the absolute kernel
times the maximum of $H^a$ on a fixed compact set,
by the translation inequality and continuity above.
The commutator and first expectation estimates do not
use $P$. In particular we have all hypotheses of
[rayleigh_sequence_positive](../../../CombUnipotent/Unitary/UFIndexSequence.lean)
and obtain one subsequence as in I30. No averaging
operator needs to commute with $P$.

## I148. The first output, before normalization

For the actual actions [I170](common-observation.md) gives
the estimates on the whole finite family before selection.
Here are the inputs to [frequency_output_exclude](../../../CombUnipotent/Unitary/UFOutputExclude.lean)
in the bad alternative used in I147. This is also
the last step of its proof. Restrict $h_i,C_i$ to
the common subsequence chosen there, using the index $n$
for the subsequence. On $W$ set $D_j=dU(Y_j)$.
In the notation of S3–4 let $v_n$ be the selected
smooth units, $s\ge3/4$ and $t_j$ the real numbers
obtained for $A$ and $B_j$. Use
$$
 x_n=A_{h_n}(\kappa)v_n,\qquad
 z_{jn}=\mathrm i A_{h_n}(\partial_j\kappa)v_n .
$$
Then $x_n-sv_n$ and $z_{jn}-t_jv_n$ tend to zero,
and $C_n p(v_n)\to0$. Formula (S6) gives
$h_nD_j x_n-\mathrm i z_{jn}\to0$ with precisely
this sign. The $p$-bound of I147 gives
$C_n p(x_n)\le K C_n p(v_n)$ with one fixed $K$.
For every ordered word of length less than the
defining matrix size, (S5) bounds that word in
the $h_nD_j$ on $x_n$ by a constant independent
of $n$. These are bounds on the first output, so
no derivative is taken of a sequence merely known
to converge in norm. Drop an initial segment for
the chart for all data at once. The inequality
(P) holds for **all** of $W$ on each remaining
index.

Use the complex space $W$ with its inherited norm,
$T(g)=U(g)|_W$ and $J:W\hookrightarrow\mathcal H$
the complex linear isometric inclusion. Each $D_j$
maps $W$ to itself and is skew by unitarity.
Transport is by $\operatorname{Ad}(g^{-1})Y_j$,
from moving $g$ to the left of $\exp(tY_j)$.
In the native rows take any complex basis of the
defining space. For [I30–32](frequency-application.md)
use the following choices. In the trace words use the
matrices of the **trace dual** to the $Y_j$ and
keep the $Y_j$ themselves as operators. As in I31
the equations on every $y\in W$ use the sum over
all ordered tuples and the average over labelled
permutations for repeated entries as well. The
symmetrized words are full invariant central, and
the equations extend from the dense invariant pair
by moving each adjoint word to that pair as in
[P4a](projection.md). Neither the operator $P$ nor
a projection of $y$ appears in those scalar equations.
These are the scalar, domain and output hypotheses
of the cited declaration for the native groups.

For every group of I147 the same contradiction is
available directly. On a tail $\|x_n\|\ge1/2$, and on the
units $x_n/\|x_n\|$ the scaled derivatives converge
to multiplication by $\mathrm i t_j/s$ in the sense
of (S9). Indeed subtract $\mathrm i(t_j/s)x_n$
from $\mathrm i z_{jn}$ and use both of the first
two limits. All word bounds and vanishing of the
rescaled test persist. The trace argument S6, expanded in I31,
gives a nilpotent real trace-dual matrix by vanishing
of traces through the matrix size. By S7 and P5
conjugation contracts its coordinates strictly below
$1/2$ by one actual group element as in I32. On a
determinant-one subgroup the contracting directions
$[A,A^\dagger]$ are traceless and their exponentials
still belong to the group. The translated version of (P)
forces the maximum there to be at least one, since
the same element multiplies the rescaled test by
at most its fixed height power. This contradiction
finishes (I148), including for the line projection
in I146.

## I149. Contraction of the compact resolvent

In a finite compact invariant subspace of $S$ take
$D=1-\sum_i dU(K_i)^2$ for the orthonormal compact
letters of L1. Compact derivatives preserve this
subspace since finite-dimensional subspaces are closed.
By skewness $D$ is Hermitian with $D\ge1$. For every
finite compact invariant seminorm $p$ on it,
$$
 p((1+tD)^{-1}y)\le (1+t)^{-1}p(y),\qquad
                         p(D^{-1}y)\le p(y)\quad(t\ge0).
                                                               \tag{I149}
$$
All inverses for an input agree in larger finite
compact subspaces by uniqueness of solution.

Indeed for $l>0$ compact letters let $B_s$ be the
average of the $2l$ unitary matrices at $\exp(\pm sK_i)$.
Then $p(B_s y)\le p(y)$. For $a,t\ge0$ and $s\ne0$ put
$z=2lt/s^2$. The triangle inequality gives
$$
 p((a+t+z)y-zB_s y)\ge (a+t)p(y).
$$
Twice differentiating in each of these finite spaces,
or taking the second symmetric differences, gives
$z(1-B_s)y\to t(D-1)y$ as $s\to0$. A finite seminorm
is continuous on the finite space by expansion in a
basis. Hence $p((a+tD)y)\ge(a+t)p(y)$. Take $a=1$,
then $a=0,t=1$, and replace $y$ by the respective
inverse images. For $l=0$ both estimates follow
directly from $D=1$.

## I150. A single scale for the norm bound

Suppose on a finite-dimensional Hilbert space $D$
is Hermitian with $D\ge1$, $p$ has the first contraction
of (I149), and a function $L$ satisfies
$L(y)\le C_0(Dy,y)^{1/2}$ with $C_0\ge0$. Suppose
also (I148) holds with constants $C,b$ for every
vector of this finite space. Then for every
positive integer $m$ with $2m>b$ we have
$$
                    \|v\|\le C' p(D^m v),                    \tag{I150}
$$
with $C'$ depending only on $C,C_0,b,m$.

Here is a one-variable proof. For $v\ne0$ put
$R_t=(1+tD)^{-1}$, $w_t=R_t^mD^m v$, and choose
$t$ maximizing $f(t)=t^b\|w_t\|^2$ on $[0,1]$.
For $b=0$ one can apply (I148) directly with a
sufficiently large $R$ for $v$, then use
$p(v)\le p(D^m v)$ by the second contraction.
That contraction follows from the first by taking
$tR_t\to D^{-1}$. So take $b>0$. We have $t>0$
since $f(1)>0$. The derivative at this $t$ is
nonnegative, using the left derivative if $t=1$.
Set $w=w_t$ and $u=R_t w$. In an orthonormal
eigenbasis each factor in $w_t$ is
$(\lambda/(1+t\lambda))^m$. Differentiation gives
$t w_t'=-m(w-u)$, so
$$
 0\le t^{1-b}f'(t)=(b-2m)\|w\|^2+2m\operatorname{Re}(u,w).
$$
It follows that $\|u\|\ge c\|w\|$,
$c=1-b/(2m)>0$. Also
$4t(Du,u)\le\|w\|^2$ by $(1+x)^2\ge4x$ at
$x=t\lambda$. Thus $L(u)\le R\|u\|$ for
$R=t^{-1/2}\max(1,C_0/(2c))$. Apply (I148) only
at this one radius. Since $\lambda/(1+\lambda)\ge1/2$
and $p(u)\le p(D^m v)$ by $m+1$ contractions,
$$
\begin{aligned}
 2^{-m}\|v\|&\le \|w_1\|\le t^{b/2}\|w\|\\
             &\le c^{-1}t^{b/2}\|u\|
              \le c^{-1} C\max(1,C_0/(2c))^b p(D^m v).
\end{aligned}
$$
The zero vector satisfies the conclusion immediately.
Neither the size of the spectral set nor any compact
multiplicity occurs in this constant.

## I151. The one differential seminorm on the original space

Use the data of I146 and the same compact basis in $D$.
In the six native rows take the polynomial estimate for the
original height from [I171](common-observation.md). In the
four type A rows use I147–148 directly.
On $S$ the scalar $c_Z$ of the real trace Casimir is
real, since pairing its action with a nonzero vector
is a difference of sums of squared norms. Moving the
skew letters across the inner product gives
$$
 \sum_j\|dU(Y_j)y\|^2
       =2((D-1)y,y)-c_Z\|y\|^2
       \le (2+|c_Z|)(Dy,y).
$$
The compact basis can be empty. The sum concerns
all real basis letters, so $L$ of I147 satisfies
the energy hypothesis of I150 with
$C_0=(2+|c_Z|)^{1/2}$. For $v\in M$ take the
finite compact span of $r(v)$. Its vectors are
smooth. Though noncompact derivatives can leave
the span, their norms in $\mathcal H$ give a function
on that span with precisely this bound. Apply
I149–150 there with the radius estimate of I148.
Choose $m$ once with $2m>b$, using the exponent in
(I148) for this particular $p$.
For all $v\in M$ this gives
$$
 \|r(v)\|\le C' p(D^m r(v))
       = C' p(r(d\pi(D^m)v))
       \le C' q(d\pi(D^m)v).                                 \tag{I151}
$$
Here $D$ in $d\pi$ denotes the same compact word.
It is applied on $F$ by continuous operators by
[V2](../ac/passage.md). This proves continuity
into the Hilbert norm using one continuous seminorm
on $F$. There is no need to sum over compact types
or choose exponents for other coordinates.

## I152. Detection of the kernel and the prescribed form

Use (I151) to extend $r$ uniquely to a continuous
complex linear map $J:F\to\mathcal H$. For each
$x\in F$ take the limit of $r(v_n)$ for any sequence
in $M$ converging to $x$. The bound applied to
differences, Hilbert completeness and the density
in the metrizable space give existence and independence.
The same bound holds at the limit.

For each $g$, (I146) extends by continuity to
$T\pi(g)=\ell U(g)J$. For $x\in F$ and $g,h\in G$
we therefore have
$$
 \ell U(h)(J\pi(g)x-U(g)Jx)
                 =T(\pi(h)\pi(g)x)-T(\pi(hg)x)=0 .
$$
The intersection of these kernels over $h$ is zero
by I146. Thus $J$ intertwines the entire group. Its
kernel is proper since $r(M)=S\ne0$, hence zero
by closed-subspace irreducibility of the given action.
Its image is dense since it contains $S$. Consequently
$$
                          Q(x,y)=(Jx,Jy)
$$
is Hermitian, linear in $x$, jointly continuous by
composition, strictly positive on the diagonal off
zero and invariant for every group element. By density
its completion is the specified irreducible unitary
representation, with the given compact and kernel
actions. These are exactly the tests of
[form_iff](../../../CombUnipotent/Theory/JAMSUnitarity.lean).
For fixed pair form this extension is unique by density.

For completeness two such forms with possibly different
pair forms are positive scalar multiples. On each finite
isotype of $M$ represent the second form relative to the
first by a linear operator. Distinct isotypes are
orthogonal for either form by compact invariance.
The resulting direct sum operator commutes with $K$,
and with every real letter by differentiating the two
invariances on the smooth vectors and using nondegeneracy.
It has an eigenvalue on a nonzero finite isotype.
The corresponding eigenspace is a nonzero subpair,
hence all of $M$ by M4. The scalar is positive by
evaluation on any nonzero vector. Continuity gives
the same scalar on $F$.

This is the implication from pair positivity for the
given packet. In [U3](full.md) positivity itself
comes from the four type A proofs and the six full-group
proofs of [I145](full-axes.md). The bound (I151) by
itself would not establish membership or positivity.

## I153. The same estimate inside the positive lift

To use (UF3) in [F2](forms.md) take **one irreducible
summand** of the positive completion there, with its
own nonzero compact test projection and any $a\ge0$.
Here is the central scalar check even without a prior
packet identification. Suppose more generally that
$U$ is irreducible unitary with a nonzero finite compact
isotype of smooth vectors. Each invariant word $z$ of
P4a on the smooth space commutes with every $U(g)$ by
covariance. It preserves that isotype, so has there
an eigenvector $v\ne0$ with eigenvalue $\lambda$.
The same eigenvalue holds on the span of $U(G)v$.
This span is dense by irreducibility and consists
of smooth vectors. For every smooth $y$, moving
the formal adjoint across the pairing against this
dense span gives $z^* y=\bar\lambda y$. Moving it
back now proves $z y=\lambda y$ on all smooth vectors.
No Hilbert continuity of $z$ was used.

This checks the scalar hypothesis for any irreducible
admissible unitary completion as in (UF3), with its
dense smooth compact-finite pair. In the situation of
F2, compact-finite vectors in a summand are smooth,
since the summand comes from an orthogonal summand
of the positive finite-length pair and integration
keeps its smooth vectors. Thus use I147–148 with $P=e$
on this summand. For finitely many such summands take
the largest constant and exponent, as $R\ge1$. This
step in the proof of the positive lift uses no positivity
conclusion for its output, no property of a given $F$
in (2.2) and no identification of an arbitrary smooth
dual with a conjugate realization.
