# Returning to the two orthogonal blocks

[A-2.1](../THEOREM21.md) · [Ordinary descent](ordinary-descent.md) · [Records](good-records.md) · [#462](https://github.com/jiajunma/unipotentrepn/issues/462) · [#472](https://github.com/jiajunma/unipotentrepn/issues/472) · [#473](https://github.com/jiajunma/unipotentrepn/issues/473) · [#474](https://github.com/jiajunma/unipotentrepn/issues/474) · [#497](https://github.com/jiajunma/unipotentrepn/issues/497) · [#498](https://github.com/jiajunma/unipotentrepn/issues/498) · [#707](https://github.com/jiajunma/unipotentrepn/issues/707)

## I103. The two ranks in each block

Use I94 for an ordinary orthogonal target $B,D$ of
ordered signature $(p,q)$ with a positive dual
row. Put $p_1=p,p_2=q$, and let $2m$ be the smaller
defining dimension. Use **one fixed** decomposition
of the smaller symplectic space into paired
Lagrangians $R\oplus R^*$, with signs $-,+$.
At a contributing signed orbit take the frame
of [GW1](../ac/witt-frames.md). The two position
matrices $X_i$ have $p_i$ rows and $m$ columns.
For a joint point $f$ above the orbit put
$$
 S_i=X_i^tX_i,\quad s_i=\operatorname{rank}S_i(f),
 \quad w_i=p_i-2m+s_i,\qquad
 s_i^*=\max_{\Omega\cap\operatorname{Supp}_{\rm pos}N}
                      \operatorname{rank}S_i .
$$
Here $\Omega$ is the open of injective frames with
each Gram form invertible on the selected complement
to its radical at $f$. The bit $e_i$ is read at
$s_i^*$ in GW3. In particular its zero convention
is imposed at $p_i-2m+s_i^*=0$.

Use the two block [Fourier exchanges](../ac/transverse.md)
in the indicated bases. On the transverse chart the
symmetric variables are $U_1=U,U_2=-V$, with
$d=\det(1-VU)\ne0$ and $J=U(1-VU)^{-1}$.
In this chart $V$ denotes a matrix and $d$ is a
function, distinct from the excess of I95. For symmetric
derivatives use the matrix $D$ with
$D_{ii}=\partial_{U_{ii}}$, $D_{ij}=D_{ji}=
\frac12\partial_{U_{ij}}$ for $i<j$, and the same
convention for every symmetric variable. Use trace
pairing and the branch of each formal power of
$d$ with constant term one.

## I104. The one symbol point needed from the smaller pair

For the coupled simple $N$, [GW1–6](../ac/witt-frames.md)
give the two bits and a simple differential module
on the Gram matrices. Use [GC1–4](../ac/transverse.md)
on this module to obtain the smaller simple pair
$T$ with its full compact group. We need that
$z=ff^*/2$ occurs on the symbol of $T$, including
the **order** of its two blocks.

Here is the part of (GC12) needed for the count.
The original Bernstein symbol is present at $f$
by I95. In GW1 the complementary derivative
components vanish there. The two Gram maps have
surjective derivative on the frame opens, so the
symmetric derivative symbols vanish there by the
weighted pullback of DL5. After (GC2) this gives
the point (GC5) on the order symbol at $U=V=0$.
The coefficient symbol is still $z$ since the
exchanges act only on the Weyl variables.

In the actual localization (GC9) use the levels
$\mathbf C[U,V,d^{-1}]\otimes T_j$ for a good
compact filtration of $T$. They are good for
order. Conjugation by the symplectic transporter
$r$ of (GC7) and its inverse preserve the PBW
levels with coefficients in this ring. Thus any
finite generating span of the graded coefficient
module generates here after extending scalars.
The connection (GC11) has order at most one
and its scalar term has order zero. Consequently
the symbol in this frame has the derivative
coordinates given by the graph of evaluation
on $r^{-1}\partial r$ and coefficient coordinates
conjugated by $r$. The comparison of supports in
OQ4 is valid on this position open. At zero,
$r=1$, so (GC5) implies the asserted presence
of $z$ in $\operatorname{Supp}\operatorname{gr}T$.

Write the two off-diagonal blocks of $z$ as
$\xi_1:R^*\to R$ and $\xi_2:R\to R^*$. Their
pairing Lie letters are respectively the lower
and upper symmetric blocks by trace duality.
At $f$ the two values are $S_1(f)/2,-S_2(f)/2$
by GW1. Hence their ranks are $s_1,s_2$. The
upper right block has **positive domain**, the
lower left negative. This fixes the order of the
two rank inequalities used below. At $m=0$ the
chart is a point with two zero ranks.

## I105. The whole smaller symbol, including a second tie

Let $K_+,K_-$ be the two position maxima of I96
for the **next** coupled module, the one formed
from $T$. Take both zero when $m=0$. On the
entire smaller symbol we have
$$
                \operatorname{rank}\xi_1\le K_+,
           \qquad \operatorname{rank}\xi_2\le K_- .
$$
Indeed let $g$ be the rectangular variable in
that next module. On its Bernstein support the
restrictions of $g$ to the two signs have ranks
bounded by the respective coordinate maxima,
by DL5 and the two choices of position in I96.
Each block of the compact moment $g^*g/2$
factors through the restriction to its domain.
Thus the larger block minors vanish on the
entire joint support. Some power of each minor
kills the joint graded module by the radical
test. The same power kills its invariant part
and both parities of the latter. In the induced
filtration of OQ3 these are the two successive
factors of the symbol of $T$. Doubling the
power kills the symbol itself. The radical
does not depend on the filtration by OQ4.

In particular $s_1\le K_+$ and $s_2\le K_-$ by
I104. There is no assertion that these are equal.
When the smaller alternating step has excess one
the bound by a selected signed term in [GZ1](../ac/missing-sign.md)
may not be used. The present bound suffices
because we shall invoke the disappearance of
a bit only on a saturated axis.

## I106. A rank bound through formal transport

Fix one block. Let $0\le s\le m$. Suppose the
corresponding commuting symmetric Lie coordinates
$\xi$ have rank at most $s$ on the entire symbol
of the smaller pair. On any finitely many actual
coefficient vectors $w_j$ their polynomial module
is supported in rank at most $s$. This is the
weight argument of [GZ2](../ac/missing-sign.md)
with just this one bound. In detail the compact
central weights in level $a$ satisfy $|c|\le C+2a$,
allowing half weights on the cover. A minor of
size $s+1$ has weight of absolute value $2(s+1)$.
A power of it kills the symbol and hence loses
one degree relative to its word length on actual
vectors. Iteration on a weight vector would
eventually exceed the weight bound. Thus each
minor kills each listed vector to some power.
The same bounds hold on their polynomial module
because the entries commute.

Use the [formal Gram calculation](../ac/gram-heat.md).
For any finite module $F$ over the symmetric
coordinate ring supported in that rank locus,
$w\in F$, polynomial $P$ and sufficiently large
integer $b$, a power of the ideal of $(s+1)$-minors
of $D$ kills
$$
           P(U,V)d^{\,b-s/2}
                   \exp(\operatorname{tr}(\xi J))w .
$$
Indeed GH3 embeds $F$ in finitely many local
quotients of a common nilpotence order $e$.
After faithful scalar extension the residue
matrix has $s$ Gram rows. By GH4 take $b\ge e-1$
to clear the denominators of the nilpotent
difference. The remaining exponential with
$d^{-s/2}$ is the heat expression of GH2.
Thus one may use the common ideal power
$1+\deg_U P+mb$. This is a coefficientwise
argument. It does not require that the entries
act semisimply or that the rank ideal itself
kill $F$.

Now impose $s_i=s$ and $w_i=0$, so
$p_i=2m-s$. In (GC11) the logarithmic coefficient
on this side is $m+1-p_i/2=1+s/2$.
For the first block (GC7) gives
$r^{-1}\partial_U r$ in the lower symmetric
algebra with matrix $\partial_U J$, and the
first frame determinant is $d^{-1}$ while the
second is one. Thus on formal power series in
$U$, with $V$ held fixed, the operator
$$
       d^{-1-s/2}\exp(\operatorname{tr}(\xi J))
$$
intertwines the transported derivative with
ordinary differentiation. This follows from
the product rule and commutativity and the
operator is invertible at zero. For the second
block use $(-V,-U)$ after the symplectic
basis change of GC1, with the negative upper
letters. The two triangular eliminations of
the block matrix with identity diagonal give
$\det(1-VU)=\det(1-UV)$ and negation preserves
the rank ideal. This is [GZ3](../ac/missing-sign.md).

Take a nonzero vector of the global exchanged
simple. Its restriction to $d\ne0$ is nonzero
by GC2. In (GC9) write it as
$d^{-j}\sum P_a(U,V)w_a$. Multiply the original
vector by $d^{j+1+b}$. Under the intertwiner we
have exactly the displayed heat expressions.
The annihilation by an ideal power therefore
holds on the actual chart and on the global
simple. Indeed expansion is injective after
clearing $d$, and restriction to this nonzero
open is injective by simplicity. Undo (GC2).
The nonzero vector is killed by a power of
the corresponding Gram minor ideal. Its
ordinary differential module is simple, so
all vectors are locally killed by powers of
that ideal by commuting through derivatives.
By (GW3) and (GW8) this bounds the coordinate
rank on $\Omega$ by $s$. The fixed minor there
gives the reverse inequality. Thus
$$
                        s_i^*=s_i .
$$
This proof of the needed case of GZ4 uses only
the one indicated symbol bound. For $s=m$ the
conclusion holds already by column size.

## I107. At most one pair for a transverse record

Take arbitrary nonnegative upper bounds
$u_+\ge K_+$ and $u_-\ge K_-$ and put
$$
             A=p-2m+u_+,\qquad B=q-2m+u_- .
$$
The smaller ordered pair $T$ and the two bits
$(e_1,e_2)$ of GW3 determine $M_0$ up to
isomorphism at its given signature. This is
[GD1](../ac/uniform.md). To see the point of
the intersection argument, the position
Lagrangians of I103 were fixed independently
of the top term. Any two allowed invariant
frame opens meet on every ordinary component
of the same coupled simple. Indeed the
ordinary isotypic parts are permuted by the
row group and each ordinary support is
irreducible. The two maximal Gram ranks and
the characters agree there. The identity
after cancelling these characters descends
to the common Gram base by GW2. Simplicity
extends that identity and gives the same $T$.

In the other direction an isomorphism of
smaller pairs gives an isomorphism on the
transverse chart by both formulas of (GC11).
Extension and inverse Fourier exchange give
the same global simple on Gram matrices.
Its irreducible coordinate support meets both
base opens, hence their intersection. The
frame pullback there is nonzero by the local
sections of GW2. Undoing the same bits and
extending identifies the original coupled
simples. Invariance under the connected
symplectic group is automatic by GW1.
Taking invariants recovers $M_0$ by OQ2.

By I104–105 and GW1 we have
$$
  0\le w_1\le A,\qquad 0\le w_2\le B .
$$
If $A=0$ then $s_1=u_+=K_+$ and $w_1=0$.
I105 bounds the entire first block by $s_1$,
so I106 proves $s_1^*=s_1$. Hence $e_1=0$
by GW3. If $B=0$ the second block gives
$e_2=0$ by the same reasoning, using $s_2$.
This proves the uniform bound (GD2), even
when the symbol of $T$ has several terms.
The label never includes a choice of top term.

## I108. A direct injection at the return

Suppose $B,D$ have positive ambient top and at
least two dual rows, say $(x,y,z,\ldots)$ with
$z=0$ if absent. For the shorter alternating list
assume the conclusion of I102, **including its
counting injection and the rank estimates**.
The same assertion for the zero middle space
uses its single empty precursor. Consider any
finite separated list of competitors at this
ordered orthogonal signature.

Obtain $T$ and its two bits by I107 for each
member. On the distinct shorter isomorphism
classes take the counting records of I102 and
use one choice per class. Write $\rho$ for the
orthogonal precursor of a counting record at
$(u,v)$. Use
$$
 \beta=[\,y=z>0\text{ and }t_-(\rho)=0\,],
 \quad u_+=v,\quad u_-=u-\beta
$$
in I107. These bounds are nonnegative by I102.
With the notation of I88,
$$
       A=a,\qquad B=b-\beta,\qquad
       A+B=x-y+2-\beta\ge1 .
$$
The sum identity uses $2m-u-v=y-1$, also
when $z=0$. Thus $a\ge0,b\ge\beta$ and
the two axes cannot meet. Assign to the
current member the shorter counting record
and the following two bits in I88.

| Case | Post-twist $\epsilon$ | Final determinant $e$ |
|---|---:|---:|
| $A=0$ | $1$ | $e_2$ |
| $B=0$ | $1$ | $e_1$ |
| $A,B>0$ | $e_2$ | $e_1$ |

Each row is allowed by (PT2). The shorter
record fixes the row. In the first two rows
I107 makes the omitted bit zero. Thus equality
of records recovers both bits as well as the
isomorphism class of $T$. I107 now recovers
the original class. This is the required
injection. It uses no identification of the
bit assigned for counting with a particular
twist of the original representation.

## I109. Ordinary good exhaustion by simultaneous induction

For every ordinary good list at every ordered
signature the I87 construction on complete
records is a bijection onto the full packet.
In the alternating cases with a positive list
retain also the counting injection of I102.
Prove both claims simultaneously by the
number of positive rows.

Use I93 for the empty lists and the zero
orbits. For a nonempty $C$ list at the zero
orbit the supplement in I102 holds by the
empty smaller space. In the remaining $C,M$
cases use I102 with the shorter orthogonal
conclusion. For a remaining $B,D$ list there
are at least two rows by H2. Apply I108
using the shorter alternating conclusion
with its supplement. A counting injection
on each finite separated list bounds its
size by the number of complete records.
By (PT5) the constructed list already has
that size with pairwise distinct members.
A missing member could be appended, violating
the bound. This also applies to zero records.
No comparison of the two injections on the
same simple is used. Every invoked exhaustion
or supplement was on a strictly shorter list.

Thus both determinant components, the two
equal-rank tests and the prescribed metaplectic
sector are included. Together with [I92](good-records.md)
this gives all six good rows of Table 2.1
directly on the full compact groups.
