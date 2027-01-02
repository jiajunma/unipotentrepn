# Local equations by derivations on the two sides of the PBW bound

[The application to A-2.1](../THEOREM21.md) · [Euler estimate](euler.md) ·
[The single reduction](single-reduction.md) · [Good parameters](../parabolic/reduction.md) ·
[#384](https://github.com/jiajunma/unipotentrepn/issues/384) ·
[#534](https://github.com/jiajunma/unipotentrepn/issues/534) ·
[#707](https://github.com/jiajunma/unipotentrepn/issues/707)

The two uses of a Jacobian are different. In the Euler
estimate we cut a reduced orbit by tangent coordinates.
In the upper bound we impose the entries of the source
moment over a coefficient ring which may have nilpotents.
In both cases a derivation taking one coordinate to one
proves injectivity of multiplication by that coordinate.

## I172. A coordinate cannot kill a nonzero element

Let $R$ be a commutative algebra over a field of characteristic
zero, $M$ a Noetherian $R$-module, $t\in R$ and
$\partial$ a derivation of $R$ with $\partial t=1$.
Suppose an additive map $\nabla$ on $M$ satisfies
$\nabla(au)=(\partial a)u+a\nabla u$.
Then multiplication by $t$ on $M$ is injective.

Take the least $s\ge0$ for which
$\ker(t^s)=\ker(t^{s+1})$. It exists by the ascending
chain condition. If $s>0$ take $u$ killed by $t^s$
with $t^{s-1}u\ne0$. Differentiating $t^su=0$ gives
$$
          s t^{s-1}u+t^s\nabla u=0 .
$$
Multiplication by $t$ places $\nabla u$ in $\ker(t^{s+1})$,
hence in $\ker(t^s)$. Thus $s t^{s-1}u=0$, impossible
since $s$ is a unit. Consequently $s=0$, as required.
For a ring acting on itself use $\nabla=\partial$.
There is no finite-dimensionality over the field
assumption.

For use with a list $t_i$ choose derivations $D_j$ and
form $A_{ij}=D_j(t_i)$. If $\det A$ is a unit put
$$
            \partial_i=\sum_j (A^{-1})_{ji}D_j .
$$
Then $\partial_i t_k=\delta_{ki}$. This is precisely
[dual_apply](../../../CombUnipotent/AC/JacobianLift.lean),
with both algebras there taken equal to the local ring.
We may first invert the determinant, extending derivations
by the quotient rule. If a family of derivations preserves
an ideal then so does each such combination. The same
formula applied to their module operators gives the
required product rule on $M$.

## I173. Two consequences of the same injectivity

Consider a Noetherian ring as in I172 with
$\partial_i t_j=\delta_{ij}$. Give a finite module
$M$ operators satisfying the corresponding product rules.
In any order, multiplication by the next entry of the
list is injective on the quotient by all earlier ones.
Indeed its operator descends to that quotient since
its derivation kills each preceding entry. Apply I172.
The derivations need not commute.

First, all relations $\sum_i t_i u_i=0$ in $M$ are
sums of pair relations. For a nonempty list ending
at $l$, reduce modulo the previous entries and use
injectivity to write $u_l=\sum_{i<l}t_i v_i$.
Subtract the relations having $t_i v_i$ at $l$ and
$-t_l v_i$ at $i$. Now omit the last entry and induct.
The empty list has zero relation module. This gives
exactness in degree one of the Koszul complex on $M$.

Second, if $N\subset M$ is stable under the operators
and $I=(t_i)$, then
$$
                  N\cap IM=IN .
$$
For one entry $tu\in N$ implies $u\in N$ by I172 on
$M/N$. Thus $N/tN$ embeds into $M/tM$ with cokernel
$(M/N)/t(M/N)$. The remaining operators preserve this
exact sequence because their derivations kill $t$.
Repeat one entry at a time. The resulting injection is
the asserted equality. In particular it applies with
$M=R$ and $N$ a stable ideal.

## I174. Independent linear parts at a closed point

Let $R$ be the local polynomial ring of a finite-dimensional
affine space over $\mathbf C$ at a complex point $x$.
Let $b_1,\ldots,b_c\in\mathfrak m_x$ have independent
differentials at $x$. Then $R/(b)$ is reduced.

Complete the list by centered linear forms $w_1,\ldots,w_r$
so that the full differential is invertible at $x$.
Their classes together span $\mathfrak m_x/\mathfrak m_x^2$,
since this space has the basis of the centered coordinate
functions by the linear term formula. Thus $(b,w)=\mathfrak m_x$
by the finite module determinant argument of
[FA2](elementary-steps.md). Apply I172 to the full list
and the ordinary partial derivatives. The dual operators
for the $w_i$ descend to $R/(b)$ and, for each unused
$w_i$, through any previously imposed $w$'s.

At the end the quotient is $\mathbf C$. Go backwards
one variable $w$ at a time. In the current local ring
$A$ suppose $A/(w)$ reduced. Its kernel $(w)$ contains
the nilradical $L$ of $A$. Write any $u\in L$ as $w v$.
If $u^a=0$, then $w^a v^a=0$, so $v^a=0$ by I172.
Thus $L=wL$. The ring is Noetherian and $w$ is in the
maximal ideal, so $L=0$ by Nakayama. This proves the
assertion including an empty list or a zero-dimensional
quotient. The same proof works in a principal open
containing $x$.

## I175. Local equations of the orbit from the Euler field

At a nilpotent $x$ in the complex matrix Lie algebra
$V$ write $P=[\mathfrak g,x]$. Use the trace and the
chain grading $Z$ with eigenvalue $j-(l-1)/2$ at
position $j$ of a chain of length $l$, starting at zero
as in [G1](eigenflags.md). The pairing of opposite
positions gives skewness of $Z$ in the cases with a form. Thus
$[Z,x]=x$ and $A=1-\operatorname{ad}Z$ is semisimple,
annihilates $x$ and preserves $P$. It acts invertibly
on $V/P$. Indeed the dual is $\mathfrak g_x$ under trace,
with operator $1+\operatorname{ad}Z$. On the maps
intertwining chains of lengths $l,b$, a term sending
degree zero to degree $i$ has
$i\ge\max(0,b-l)$ and weight $i+(l-b)/2\ge0$ for
$\operatorname{ad}Z$. The restriction to skew maps
preserves the bound. In particular the eigenvalues on
$V/P$ are at least one. This computation only uses
the linear tangent space.

Choose an $A$-invariant complement $Q$ of $P$ by
splitting each eigenspace. Write $y=x+p+q$ and let
$t_i$ be the coordinates of $p\in P$. Denote the
local polynomial ring by $R$ and the reduced orbit
ideal by $J$. Choose $B_i$ with $[B_i,x]$ the basis
of $P$ dual to the $t_i$. The fields
$L_i(y)=[B_i,y]$ preserve $J$. Indeed on the open
orbit they differentiate functions vanishing there
along conjugation curves. This is a local assertion,
so shrinking to avoid the denominators and the orbit
boundary is permitted. The matrix $(L_j t_i)$ at
$x$ is the identity. Thus I172–173 applied to
the dualized fields give
$$
                 J\cap(t)R=(t)J .
$$

Take constant fields $N_j$ given by a basis of $Q$.
The combined frame $(L_i,N_j)$ is invertible over $R$.
Write the Euler field corrected by conjugation as
$$
       D(y)=Ay=\sum_i a_i(y)L_i(y)+\sum_j b_j(y)N_j .
$$
All coefficients vanish at $x$. Each $b_j$ belongs
to $J$. In fact $D$ is tangent on the orbit, since
each conjugate of $x$ has a conjugate of $Z$ with the
same bracket property. The $L_i$ remain a tangent
basis wherever this frame is invertible on the orbit.
On the affine plane $t=0$, $Ay=Aq\in Q$. Uniqueness
in the frame gives **exactly** $a=0$ and $b=A|_Q q$
there, in the basis of $Q$.
The restrictions of the $b_j$ therefore generate the
maximal ideal of $R/(t)$. Every member of $J$ belongs
to that ideal after restriction. Lifting coefficients
and using the displayed intersection gives
$$
             J=(b)+(t)J,\qquad J=(b)
$$
by Nakayama. The differentials $db_j(x)$ are independent
already on $Q$ and vanish on $P$. They give a basis
of the conormal space. Thus
$J/\mathfrak m_x J\to P^\perp\subset V^*$ by differentiation
is an isomorphism, where $P^\perp$ denotes the annihilator.
As $D(x)=0$, the map carries the action of $D$ to
precomposition by $A$. This proves the conormal
identification and the weight bound for U2.

The proof is componentwise on any open support orbit
in [U1](euler.md), including either orientation, and
works for products by taking direct sums. At $x=0$
the tangent list is empty and $A=1$ for the grading of
the length-one chains. We have proved a statement about
the **reduced orbit ideal**. The cyclic module on which its
powers act in U1 may have arbitrary nilpotent layers.

## I176. The symbol comparison over an arbitrary smaller ring

Use [SR1](single-reduction.md), with the smaller PBW
**support** equality. Work at a joint point $(f,z)$
over a specified outside top point. Put
$E=\operatorname{Hom}(W,V)$, $y=ff^*$ and $x=f^*f$.
Use all matrix variables, with $z$ on the smaller skew
algebra, and set
$$
 R=\mathbf C[E]\otimes \operatorname{gr}B',
 \qquad b=z-y/2,\qquad C=R/(b).
$$
The list $b_i$ consists of the entries of $b$ paired by
trace with a basis of the smaller algebra. By SR1 the image
of $f$ is nondegenerate with complement of dimension zero
or a symmetric line. By [K1](strictness.md) the derivative
of $y$ is onto. In the notation of
[SourceMoment.line](../../../CombUnipotent/AC/SmallExcess.lean)
we have $\ker f=\ker(f^*f)$ since an element of
$\operatorname{im} f$ in $\ker f^*$ is zero. Also
$\dim\ker f^*\le1$. Apply this lemma and
[SourceMoment.lift](../../../CombUnipotent/AC/DifferentialImage.lean)
to each skew matrix. The forms have opposite signs and
the required vanishing block is on $\ker f^*$. No
polarization is imposed here.
The nonzero factor $-1/2$ on the $f$-derivative of $b$
does not affect surjectivity.

In the localization of $R$ at the point, choose ordinary
partial derivatives in the $f$ variables giving a unit
minor on the $b_i$. They kill the entire second factor
and so respect **every** relation in $\operatorname{gr}B'$.
Dualize by I172. Thus I173 gives exactness of the first
symbol relations in this local ring, without a smoothness
or reducedness assumption on the smaller ring.

For clarity, the filtered maps on the original free
modules are right multiplication by $j(Y)$ and
$$
 a\otimes(Y\wedge Z)\longmapsto
 a j(Y)\otimes Z-a j(Z)\otimes Y-a\otimes[Y,Z].
$$
Their composite vanishes by the Lie relation. With two
units of filtration per exterior letter the bracket
term disappears in the symbol. The two leading maps
are the row of the $b_i$ and precisely the pair
relations of I173, since the source Weyl symbol is
$-y/2$. The filtered modules carry their commuting
left action before taking symbols. Now apply the
[filtered comparison K3](strictness.md), with the
multiplicative set in the **commutative** symbol ring.
This gives
$$
     C_{(f,z)}\ \simeq\ (\operatorname{gr}Q)_{(f,z)} .
$$
The point evaluates $1$ to $1$, hence the class of the
unit survives in $Q$. The comparison uses the image
filtration on $Q$. It requires no localization of the
filtered algebra. When the source Lie algebra is zero
the list and the first relation module are empty.

## I177. Reducedness above the outside top

Assume now the smaller PBW ideal equals the orbit closure
ideal locally at every smaller top point, the second
inductive assertion in [SR5](single-reduction.md).
At a joint point of I176, $z$ belongs to that top by
SR1. The local ring of $C$ is obtained from the local
polynomial ring of $E$ at $f$ by imposing the smaller
equations evaluated at $y/2$. Indeed first eliminate
the variables $z$ by $z=y/2$. Every denominator which
is a unit at the smaller point remains a unit here.
The induction hypothesis therefore permits equality
of **ideals** after substitution, even though the map
need not preserve arbitrary injections.

By I175 these local equations may be taken to be a
list of functions with independent differentials at
$z$. The pullbacks have independent differentials at
$f$ by surjectivity in I176. Apply I174, obtaining
reducedness of the actual joint ring at this point.
This also treats the empty list. No reducedness
property away from the two tops has been used.

At $e$ on the outside top, take one nonvanishing
maximal minor for each positive required power rank
of $e$ and multiply them into $q$, with empty product
one. In $C$ use $q(x/2)$. By SR1 every point on this
principal open has the exact outside ranks since
the upper bounds already hold. The preceding proof
applies at every such closed point, including when
the full orbit has two connected components. A nonzero
nilpotent of $C[1/q]$ would survive at a maximal ideal
containing its annihilator, hence at a complex point
by [FA3](elementary-steps.md). Thus $C[1/q]$ is reduced.
The kernel of the symbol comparison also vanishes there
by I176 and the same maximal ideal argument.

It follows that all polynomials vanishing on the
outside orbit closure die in $C[1/q]$ by the radical
test. This conclusion applies to the invariant
subalgebra localized at $q$ since it injects there by
exact localization. To conclude equality in the actual
outside PBW quotient one still needs generation,
the strict quotients and the **support** equality
in [SR3–4](single-reduction.md). These give the reverse
inclusion as in SR5. In particular this argument does
not deduce equality of ideals from equality of sets
alone.
