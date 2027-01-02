# The Euler estimate at a point of maximum infinitesimal rank

[A-2.1](../THEOREM21.md) · [#384](https://github.com/jiajunma/unipotentrepn/issues/384) · [#386](https://github.com/jiajunma/unipotentrepn/issues/386)

This is the local argument after exchanging the generators in
[U4](../ac/euler.md). It uses only the span of the conjugation
fields at each point. We obtain the bound in the form of a
[dense linear projection](../../../CombUnipotent/Annihilator/ProjectionDimension.lean).
The stronger description using individual open support orbits
in U1–3 is also available.

## I191. A projection supplied by derivations

Let $V=\mathfrak g$ be a direct sum of the complex general
linear, orthogonal and symplectic matrix algebras, $m=\dim V$.
Use a nondegenerate invariant trace pairing to identify $V$
with its dual. In a Weyl module with coordinates $y_i$ on $V$
take $v\ne0$ with
$$
 E v=(d-m)v,\qquad L_Bv=0\quad(B\in V),
 \qquad E=y\cdot\partial,\quad L_B=[B,y]\cdot\partial .
$$
Take $d$ real. Put $S=\mathbf C[V]$, $I=\operatorname{Ann}_S v$
and $Y=V(I)$. Assume every point of $Y$ is nilpotent. It is
nonempty by [FA3](../ac/elementary-steps.md). The module
$Sv$ is cyclic over $S$, even when the ambient Weyl module
is infinite over $S$.

The derivations $L_B,E$ preserve $I$ by the product rule
and the scalar action on $v$. They preserve its radical.
Indeed for such a derivation $\delta$ and $f^n\in I$ with
$n>0$, expand $\delta^n(f^n)$. Modulo $\sqrt I$ only
$n!(\delta f)^n$ can remain, and the original derivative
belongs to $I$. Hence $\delta f\in\sqrt I$. These derivations
extend by the quotient rule to the local polynomial ring
$R=S_x$ at any $x\in Y$, preserving $J=(\sqrt I)_x$.

Choose $x$ maximizing $r=\dim [V,x]$ on $Y$. Write
$P=[V,x]$, choose a complement $Q$ and centered linear
coordinates $t_i$ on $P$ extended by zero on $Q$ in
$y-x=p+q$. Choose $B_i$ so $[B_i,x]$ is the matching
basis. Then $(L_{B_j}t_i)$ specializes to the identity.
Its inverse over $R$ gives combinations $\delta_i$ of
the fields preserving $J$ with $\delta_i t_j=\delta_{ij}$,
as in [dual_apply](../../../CombUnipotent/AC/JacobianLift.lean).

The $r$ corresponding **linear** coordinates give a dense
projection of $Y$. Indeed any polynomial relation on $Y$
lies in $J$ locally by FA3. A relation in the linear
coordinates is a relation in $t$ after an invertible
constant translation. Apply the $\delta_i$ according to
the exponents of a monomial of largest total degree in a
putative nonzero relation. All other monomials vanish
and this one gives a nonzero constant, impossible in $J$.
Commutation is needed only on polynomials in $t$, where
these are ordinary partials. Thus every dimension bound
on a set containing $Y$ is at least $r$.

## I192. The normal trace without an orbit dimension formula

For any nilpotent $x$ write $P=[V,x]$, $r=\dim P$ and
$C=\ker\operatorname{ad}(x)$. In the chains of
[G1](../ac/eigenflags.md) take $Z$ diagonal with eigenvalue
$j-(l-1)/2$ in degree $j=0,\ldots,l-1$ of a length $l$
chain. For a linear factor use any Jordan chains. These
can also be obtained by choosing bases of
$\ker x\cap\operatorname{im}x^{l-1}$ modulo
$\ker x\cap\operatorname{im}x^l$ and lifting the chosen
bottoms through $x^{l-1}$. The resulting strings are
independent by applying the largest remaining power
reaching a bottom, and their sizes sum to the dimension
by the successive rank differences. In the other factors
opposite degrees pair, so $Z\in V$ in every case.
Then $[Z,x]=x$. In particular **every** nilpotent $y$
lies in $[V,y]$ by the same construction at $y$.

Put $T=\operatorname{ad}Z$ and $A=1-T$. They preserve
$P$ and $C$. A map commuting with $x$ from a chain of
length $l$ to one of length $b$ is determined by its
value in degree zero, supported in degrees
$i\ge\max(0,b-l)$. The corresponding $T$-weight
$i+(l-b)/2$ is nonnegative. Restriction to the invariant
space of skew maps preserves this bound. Since $C=P^\perp$
by invariance of the trace, $A$ on $V/P$ is dual to
$1+T$ on $C$. Thus every weight on $V/P$ is at least
one and an $A$-invariant complement $Q$ exists by
splitting eigenspaces.

Write $c=\operatorname{tr}(T|_C)$. The bracket map
$B\mapsto[B,x]$ identifies $V/C$ with $P$, carrying
$-T$ to $A$ by Jacobi. As $T$ is skew for the trace
pairing, its total trace is zero. Thus the trace of
$A$ on $P$ is $c$, and on $V/P$ it is $m-r+c$.
They sum to $m$, giving
$$
        c=r/2,\qquad \operatorname{tr}(A|_Q)=m-r/2.
$$
This calculation is additive on direct sums and uses
no choice of connected component.

## I193. Cutting the radical at the chosen point

Use the complement of I192 at the point of I191. Write
$D=E-L_Z$ so its vector at $y$ is $Ay$, with $Ax=0$.
Together the $L_{B_i}$ and the constant fields $N_j$
of a basis of $Q$ give an invertible frame at $x$.
Write in the local ring with maximal ideal $\mathfrak m$
$$
             D=\sum_i a_i L_{B_i}+\sum_j b_j N_j .
$$
Every coefficient lies in $\mathfrak m$. On the principal
open of the frame determinant in $Y$, the $L_{B_i}$ span
$[V,y]$ by maximality of $r$. By I192 it contains $y$.
Thus every $b_j$ vanishes on this open of $Y$, so lies in
$J$ by FA3. This is the only use of the maximum rank.

By [I173](../ac/coordinate-derivations.md) the dualized
fields of I191 give $J\cap(t)R=(t)J$. At $t=0$ the field
$D$ has vector $Aq\in Q$, so by uniqueness of frame
coordinates $b$ restricts exactly to $A|_Q\,q$.
This invertible list generates the maximal ideal modulo
$(t)$. Hence $J=(b)+(t)J$ and $J=(b)$ by Nakayama.
Differentiating at $x$ gives $db$ zero on $P$ and
$A|_Q$ on $Q$, since the frame coefficients vanish
at that point. The differentials identify
$J/\mathfrak m J$ with the annihilator of $P$. As
$D(x)=0$, the induced action on this fibre corresponds
to precomposition with $A$. Its weights are at least
one. The argument permits arbitrary nilpotents in
$S/I$.

## I194. Comparing the two actions on the last layer

Localize the Weyl module as an $S$-module at $x$. Partial
derivatives extend by
$\partial(w/s)=(\partial w)/s-(\partial s)w/s^2$.
For well-definedness the product rule on
$S_x\otimes_S M$ respects the balancing relation on each
tensor. It agrees with the formula on fractions. Exactness
identifies $Rv$ with $R/IR\ne0$. A power of $J$ kills $Rv$
by finite generation and the radical power test. Take $k$
largest with $W=J^kRv\ne0$. Then $JW=0$ and
$W/\mathfrak m W\ne0$ by Nakayama. This is a single layer
for the entire product.

The fields $L_B,D$ preserve $W$. Also $D$ preserves
$\mathfrak m$ and hence acts on the fibre. That fibre
is a quotient of $(J/\mathfrak mJ)^{\otimes k}$ by
multiplication on $v$, with the zeroth tensor power
$\mathbf C$. As $Dv=(d-m)v$, its eigenvalues have
the form $d-m+\mu$, with $\mu$ a sum of $k$ weights
of I193. Indeed products of lifts of weight vectors
span and the Leibniz rule gives the asserted eigenvalue
modulo $\mathfrak m W$. In particular $\mu\ge k$.

In the frame of I193 the $a_i L_{B_i}$ send $W$ to
$\mathfrak m W$. For $w\in W$,
$$
   b_j N_j w=N_j(b_jw)-(N_j b_j)w=-(N_j b_j)w.
$$
The scalar of $D$ on the fibre is therefore
$-\operatorname{tr}(A|_Q)=-m+r/2$ by I192–193.
Since the fibre is nonzero we conclude
$$
       d+\mu=r/2,\qquad 2d\le r\le\dim Y .
$$
Equality $2d=r$ forces $k=0$, hence $IR=J$ at the
chosen point. At $x=0$ of maximal rank the tangent
list may be empty. The same proof uses the constant
frame and $A=1$. For $V=0$ the nonzero vector already
forces $d=0$. Thus [U4](../ac/euler.md) needs only
this polynomial estimate after exchanging generators.
