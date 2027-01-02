# Excluding a crossed form slot on the full flag

[A-2.1](../THEOREM21.md) · [The cuts](mixed-cuts.md) · [The graph](../../src/chapters/written_planes.tex) · [The runs](../../src/chapters/written_mixedbound.tex) · [#627](https://github.com/jiajunma/unipotentrepn/issues/627) · [#651](https://github.com/jiajunma/unipotentrepn/issues/651) · [#652](https://github.com/jiajunma/unipotentrepn/issues/652) · [#653](https://github.com/jiajunma/unipotentrepn/issues/653) · [#802](https://github.com/jiajunma/unipotentrepn/issues/802) · [#707](https://github.com/jiajunma/unipotentrepn/issues/707)

## I126. When the auxiliary module has no sections

The filtration injection in [I113](mixed-operators.md)
suffices for both relative rank tests in I121 and I123.
For the auxiliary extension in [FK3](../ac/plane-kernel.md)
we also need to know that a module with zero sections
cannot have symbols on the top. Here is a short proof
of the reverse inclusion of [FL4](../ac/flag-lift.md)
there.

Use the alternating complex of standard affine charts
in I113. For each order include the whole finite chart
complex of that level, and form their graded direct sum
$C^\bullet$ with parameter $t$ acting by inclusion to
the next level. This is a complex over the left word
Rees algebra
$$
                   A=\bigoplus_j D_j t^j
$$
with central $t$ and $A/tA=R=\operatorname{gr}D$.
It is left Noetherian. Indeed filter the algebra by the
word degree of the coefficients, giving degree zero
to $t$. Its associated graded has bidegree $(i,j)$
equal to $\operatorname{gr}_iD$ for $0\le i\le j$
and zero otherwise. This is $R[t]$ with the generators
of $R$ on the diagonal. Lift generators of leading
ideals and reduce degree. The complexes are bounded
below in order. Localization in the **flag functions**
is exact on each level. Thus $t$ is injective on terms,
and $\overline C=C/tC$ is the graded chart complex of
the symbol.

Write $H=H^1(C)$. From multiplication by $t$, ignoring
the internal degree shift, we have
$$
  H/tH\hookrightarrow H^1(\overline C),\qquad
  0\longrightarrow H^0(C)/tH^0(C)
    \longrightarrow H^0(\overline C)
    \longrightarrow H[t]\longrightarrow0,
  \qquad H[t]=\ker(t:H\to H).
$$
For instance lift a compatible tuple and take its
differences divided by $t$. This is a cocycle killed
in cohomology by $t$. Changing the lifts adds a
coboundary. If its class is zero subtract a multiple
of $t$ to make the lifts compatible. Conversely if
$t$ times a cocycle is a coboundary, the witnessing
tuple modulo $t$ gives it by this construction. A
cocycle reducing to a coboundary can be corrected
in the same way to be divisible by $t$. This gives
both assertions without any completion.

The first cohomology of $\overline C$ is finite over
$R$ by the same presentations as in I113 and
[PS2–3](../ac/projective-sections.md). It vanishes
at each top prime. Indeed by I111 the localized
incidence maps isomorphically to the local base,
and one standard flag chart contains its closed
point, so contains the entire local spectrum.
Inserting this index first contracts the alternating
complex in positive degrees. Terms localize by
exactness and the finite intersections of charts.

It follows that $H/tH$ is finite and zero locally
on the top. Lifts of a finite homogeneous generating
list generate $H$ over $A$ by induction on degree.
Hence the ascending chain of kernels of $t^j$ in
$H$ stabilizes at some $q$. In particular
$H[t]\cap t^qH=0$, since $t^{q+1}v=0$ implies
$t^q v=0$. Filter $H[t]$ by its intersections with
$t^jH$. Each successive quotient embeds in
$t^jH/t^{j+1}H$, a quotient of $H/tH$ up to shift.
All these are ordinary $R$-modules. Thus $H[t]$
also vanishes at every top prime. We have localized
only modules over the commutative symbol ring in
this step.

Finally $H^0(C)$ is the Rees module of the section
filtration by definition. Its reduction modulo $t$
therefore equals $H^0(\overline C)$ locally on
the top. The latter is the actual local symbol
module by I113. In particular zero global sections
force the asserted absence of top symbols.

## I127. A nonzero coefficient module on both sides

In [FW1–3](../ac/largest-string.md) fix the largest
remaining bad height $k$, allowing ties. Here $F$
is a fixed isotropic $k$-plane, $P=P_F$, and
$h_F=(\dim V_{\rm rel}-k-\epsilon)/2$. Use
$U'$ for the enveloping algebra on $F^\perp/F$
and $I'$ for its greatest stable ideal at the
parameter left after removing this pair. Put
$B'=U'/I'$. For the nonzero section case in FK3
we have a nonzero finite left word module $Z$
over the current image, with commuting right $B'$
and a locally algebraic $P$-action. Its derivative
is the left letter minus the right residual letter
plus $h_F\operatorname{tr}_F$, as in (FW4).

Use the polynomial calculation FW1 and weight-zero
test FW2. The shifted coordinates on the linear
block are strictly decreasing before squaring and
can take only the $k$ values of $\rho_k$. This
uses the full squared polynomial, so the argument
does not require distinct absolute values, or the
absence of a zero. Repetition of this largest
height does not enlarge the set. Thus for the
radical invariants $T$ one has
$$
     Z=U(\overline{\mathfrak n})\otimes T,\qquad
     T\ne0,\qquad T\text{ finite over }U'.
$$
The invariant central evaluation on $T$ on the
left is the required residual one by cancellation
in (FW2).

Here is all of FW3 needed for the two evaluations.
Choose a finite generating span $S$ for $T$ on
the left stable under the residual group, by
local finiteness. On $T$ left and right letters
differ by the differential preserving $S$.
Commuting the two actions gives
$U'_jS=SU'_j$ for all $j$ by induction.
In particular $S$ also generates on the right.
Writing $J$ for the left annihilator of $T$,
evaluation on a basis of $S$ injects the order
$j$ part of $U'/J$ into a fixed finite sum of
$SU'_j$. The right action factors through $B'$.
If $d'$ is the dimension of the residual top,
these spaces grow as $O((j+1)^{d'})$ by PB2
and polynomial module growth. Apply [I39](packet-growth.md)
to $J$ to obtain $(I')^m T=0$. Choose the least
such $m\ge1$ and use
$$
                       T_0=(I')^{m-1}T .
$$
This is nonzero, equivariant by stability, finite
on the left by Noetherianity, and a bimodule over
$B'$. The corresponding induced space
$M_0=U(\overline{\mathfrak n})\otimes T_0$
is a left submodule of $Z$, by PBW induction
from the parabolic submodule $T_0\subset T$.
It retains the right action and $P$-action.
It already factors through the ambient word
image by inclusion. This choice dispenses with
a further simplicity argument for $T_0$, including
when the invariant central evaluation has two
extensions.

## I128. The extension used on a pair of planes

Use I127 and the [two middle spaces and their
kernel](../ac/plane-kernel.md) of FK1–2. Write
$X$ for the full variety of isotropic $k$-planes.
On $B(E,F)\ne0$ the orbit where $\dim(E\cap F)=k-1$
is closed. Use $\mathcal C$ with normal kernel
$B'\otimes(\det(E\cap F))^{2h_F}\otimes\det\mathcal N$
there. We need a coherent $P$-equivariant extension
with right $B'$-action **missing the top on the
entire variety**, including at $F$.

First take $\mathcal E$ generated inside the direct
image from this open by an untwisted finite $P$-span
of a nonzero twisted section, exactly as in I119.
Localizing commutes with the direct image by the
finite diagram of principal intersections. The
differential $d(Y)=\alpha(Y)-R_{b'(Y_0)}
+h_F\operatorname{tr}_F(Y)$ shows stability under
right multiplication by every residual letter.
Here $Y_0$ is the residual projection of
$Y\in\mathfrak p_F$ and $R$ denotes right
multiplication. By the simplicity for all three
actions proved in FK2, the restriction is all of
$\mathcal C$. No nonzero submodule disappears
upon restriction, since a section of this direct
image is determined on the open. The order
filtration from those generators is $P$-stable.

If the sections of $\mathcal E$ are zero, I126
gives the required conclusion with
$\mathcal H_F=\mathcal E$. Otherwise I113 gives
finiteness of those sections over the image and
the displayed differential verifies (FW4).
Apply I127 to them and use its nonzero $T_0$
and $M_0$ in [FK3–4](../ac/plane-kernel.md).
At the point $F$ take freely all normal derivatives
of $T_0$, with the given two residual actions.
On $T_0$ the normal trace is the tangent trace
$-2h_F\operatorname{tr}_F$, giving the same
combined differential since the operator shift
is $+h_F\operatorname{tr}_F$. Thus the left
parabolic action there is exactly the one used
for $M_0$. Every vector in this point module on
a chart through $F$ extends uniquely by zero.
The ordered opposite words have leading normal
terms the corresponding monomials in a tangent
basis, with only lower normal orders left over.
Hence $M_0$ is isomorphic to the sections of
this point module, preserving all three actions.

Apply the [two evaluations of FK4](../ac/plane-kernel.md)
to $\mathcal A\otimes_D M_0$. The kernel of
evaluation at the point module misses the top
because the graded modules agree there with
the same $\operatorname{gr}M_0$. Its image under
the second evaluation, into $\mathcal E$, still
misses the top by the induced good filtrations.
Over the indicated open the point module is
zero, while the second evaluation has nonzero
image by $0\ne M_0\subseteq\Gamma(X,\mathcal E)$
and the direct image property above. Its image
on that open is all of $\mathcal C$ by FK2.
Take that global image of the kernel as
$\mathcal H_F$. Give it the filtration induced
from $\mathcal E$. It is good by Noetherianity,
with the same support by OQ4, and remains
$P$-stable. In particular the simplicity used
in the argument belongs to the **open** module
with the three actions. The point coefficient
need only be the nonzero bimodule of I127.

## I129. The first crossed form slot

Assume a simple pair on the full group, and keep
the notation of [I118–125](mixed-cuts.md). We
show that each $a_{ij}$ for $i<j$ vanishes. Use
[I121](mixed-cuts.md) in the [graph argument
(P1–2)](../../src/chapters/written_planes.tex).
To recall its hypotheses, the current height must
be largest among the remaining bad heights, the
relative simple must meet its mixed symbol top,
and the line radical must act by the actual
operators. I128 supplies the extension for a
second plane $F$ through that line. Its $P_F$
action transports a **single** choice over all
such planes. Only left operators on the first
plane act in the projection. Over $B(E,\ell)\ne0$
the graph equations give freely the derivatives
normal to the graph. The generator on a section
of the line radical orbits is regular of rank
one over the left coefficient algebra, up to a
line. A nonzero coefficient map after a projective
twist therefore gives (P2). The target may have
torsion in the base of these orbits. The section
here means the pullback of the isomorphism of
transport along the algebraic orbit section, so
it does not presume pointwise injectivity on
such a module. By I122 one can project onto an
ordinary summand where this map remains nonzero.
It would miss the top by (P2), as would its
translates, which is impossible. Thus (P1) holds
on the entire relative position support.

If a crossed slot exists, choose the least first
index $i$ in one and take the first $j>i$ paired
to it. Use the dense fine flag. Its projection to
the prefix through $j$ is in the dense orbit of
that lift by I119, as is the further projection
through $j-1$. In the latter prefix the unmatched
common slots are confined to the last position by
I125. In the form table precisely the earlier
slots whose mate has not yet appeared contribute
to the excess. This follows in the split model
of FO1 by testing the pairing of each slot with
its unique mate. No position before $i$ contributes
to the excess. At position $i$ select a nonzero
vector $v$ of the slot matched to $j$. It is in
the first nonzero excess jump, even if $i=j-1$
and there is a common slot there too. Its translate
$Lv$ gives a nonzero isotropic line $\ell$ in
the residual space, pairing with the refinement
at $j$ by the nondegenerate slot pairing. The
relative position support contains this plane
by I119. The height $k_j$ is largest among the
remaining ones. I121 verifies both the top
and the line radical hypotheses for this very
fibre, contradicting (P1). This proves diagonality.

## I130. Counting by an explicit injection

Write $t_i=a_{ii}$, $l_i=u_{i,i+1}$,
$l_0=l_s=0$. I125 gives $l_i=0$ at each even
$i$. Now I129 permits the nondegenerate central
test of I124. In the order (P3) all earlier
form slots in this test are zero. The preceding
first and second counts from the common part
are $l_{i-1}+l_i$ and $l_i+l_{i+1}$. Adding
$t_{i+1}$ on the second side gives
$$
 k_i=l_{i-1}+t_i+l_i,\qquad
 k_{i+1}\le l_{i-1}+l_i+\delta\qquad(i<s)
$$
where the equality holds also at $s$. Use zero
extra allowance when a required central block
is absent.

In the alternating case $\delta=0$. For odd $i<s$
this forces $l_i=k_{i+1}$ and $t_{i+1}=0$.
Every entry is fixed and there are no bits.
At a maximal $D^*$ plane all these $l_i$ are
even since the heights are even. Thus I115 puts
the plane in the component of a real plane.

In the symmetric case $\delta\le1$. Each even
$t_j$ belongs to $\{0,1\}$, with
$l_{j-1}=k_j-t_j$. An odd $t_i$ is
$k_i-k_{i+1}+t_{i+1}$ if $i<s$ and $k_i$
otherwise. When $t_j=1$ at even $j$, equality
with the extra one at $j-1$ forces $t_{j-1}>0$,
and determines either bit given the other at a
fixed table and residual simple. If $j<s$ and
$k_j=k_{j+1}$ the cut at $j$ uses the extra one
as well. Hence $t_{j+1}>0$ and its bit is
determined from that at $j$. Within a constant
run of heights each complete odd-even pair is
either both zero or both positive. After a positive
pair every later complete pair in that run is
positive.

Encode each maximal run of length $m'$ by one
integer in $[0,m']$. Use the indices of the
original list starting with $1$.

* For a run starting odd at $f$, if $f+2j$ is the
  first positive odd slot in the run, record
  $2j+\sigma_{f+2j}$. If there is none, record
  $m'$. In the latter case the length must be
  even, since a final odd slot of the run is
  positive by the drop or the end. In even length
  the other codes are strictly less than $m'$.
  In odd length the last odd slot and its bit
  are allowed to use $m'-1,m'$.
* For a run starting even record zero if its first
  slot is positive. The preceding odd slot is
  positive by the strict drop, and the first bit
  is determined from it. Positivity propagates
  through the run. If its first slot is zero,
  use one plus the odd-start code of the remaining
  $m'-1$ slots, with code zero on an empty remainder.

For two assignments with the same residual class
and codes, first recover all the **even** entries
$t_j$. An odd-start code fixes the first nonzero
complete pair, if any, and the rest of the complete
pairs follow. The even-start rule fixes the first
even entry and either forces all the following ones
or reduces to that same decoding. The formulas above
now give all $l_i$ and odd $t_i$, including the
last odd position before a strict drop whose value
can depend on the next run. Only **now** compare
bits. In each positive string the first bit agrees
by the code or comes from the preceding odd slot.
The two separate reflection ratios in I124 propagate
agreement. There is no need for a uniform offset
across tables. Hence I115 recovers the same simple.

## I131. The full mixed upper bound

Associate to every simple the class $N$ in the
residual good packet and the integers of I130,
or no integers for the two starred groups.
This assignment is injective on every finite list
of pairwise nonisomorphic simples by I115 and I130.
The dimensions, real signature, full component
actions and covering sector in its target are
those of I118. Thus its size is at most
$$
           bh,\qquad
 b=
 \begin{cases}
   \prod_{a:n_a>0}(n_a+1)&\text{in } B,D,C,M,\\
   1&\text{in } C^*,D^* .
 \end{cases}
$$
This includes $h=0$ by I115. For a single pair
the table test there has one bit or none, giving
the same formula. With no bad pair it is the
good packet itself by I92 and I109. The injection
on finite lists requires no prior enumeration of
the packet. It is an upper bound on the actual
pairs. To deduce positivity by a count one still
needs enough independent positive columns with
all factors in this same packet.

## I132. Actual positive columns at that ideal

Use one good residual representative for each class
counted by $h$. In the ordinary rows choose as well
an integer $r_a\in[0,n_a]$ for each occurring height.
These are labels for **columns** as in (MS1), with no
prior identification with the integers attached to
simples in I130. In the starred rows there is only
the residual choice. This gives $bh$ columns. If
$h=0$ there are none. Use the good pairs themselves
when there are no bad rows.

Take one ordered real flag with jumps $k_i$. Indeed
use the orthogonal sum of the paired spaces of I116,
one for each jump, and the residual model. This
constructs a real flag on the required component
in $D^*$. Adapted orthonormal frames in the largest
plane extend by $L$ and the orthogonal complement,
so the real compact is transitive on these flags,
with compact Levi the full stabilizer in it. On
the first $r_a$ blocks of height $a$ put determinant
sign and on the others the trivial character. On
quaternionic blocks use the trivial character.
In $M$ use also a root of the determinant sign on
**every** linear block and the genuine residual
action. By [J144](../parabolic/mp-levi.md) on the
whole linear part, the product of the root coordinates
gives the total linear root. The kernel on the
product of all preimages consists of central signs
with product one. They act trivially on this tensor
of genuine factors. This works also at residual rank
zero. Inflate by the trivial action on the unipotent
radical. Its triangular exponential coordinates give
the unique lift through the identity.

The good simple integrates by I92, I109 and UH1–4.
Thus we have the unitary inducing action $\tau$
of the real Levi. Use the [compact integral](../counting/positive.md)
on normalized sections (MS2), with probability Haar
on the actual compact and
$F(gp)=\Delta_P(p)^{-1/2}\tau(p)^{-1}F(g)$.
This is unitary and strongly continuous by D3.
Its compact-finite module $Y$ is nonzero. A nonzero
continuous section supported in a local chart exists
by a scalar bump and a nonzero vector, then compact
convolution approximates it by V1. Evaluation on a
finite compact test space gives the Hom on the
compact Levi by the covariance formula in I117.
The inducing pair is admissible so this space is
finite dimensional. Every compact-finite vector of
the induction is smooth by D3. The same sections
can be taken [in stages](../ac/blocks.md) by
evaluation, since half moduli multiply and the
compact integrals agree.

Differentiate in real opposite frames. As in I117
this gives the fields, residual operators and the
half trace in FL1. The scalar characters have
zero differential. Iterating uses the product rule
in that same frame, whose real tangent variables
complexify to the complex chart variables.
The coefficient action factors through the good
quotient. I112 therefore kills $Y$ by the full
greatest ideal at this parameter. This proves
membership of the constituents before any count
of their multiplicities. All covering signs are
preserved.

Finally any nonzero subquotient of $Y$ contains
a nonzero subpair generated by a finite compact
span, and that has a simple quotient by the
ascending chain condition on its Lie submodules.
This simple is admissible by exact compact projection.
It is in the indicated packet. By I131 only
finitely many classes are possible, since any
larger finite separated list is excluded. Choose
one nonzero compact type from each and let $e$
be the sum of the distinct isotypic projections.
Every strict inclusion of subpairs strictly
increases the dimension after applying $e$ by
the same argument on the quotient. Since $eY$ is
finite dimensional the lengths of all chains are
bounded. A longest chain gives a composition series.
Every subpair splits by orthogonal complement on
the finite compact isotypes, since real Lie letters
are skew. Thus $Y$ is a finite sum of positive
simples. Their Hilbert closures realize this sum
orthogonally by the exponential argument of UH1–4.

## I133. The remaining linear independence test

Let $c=bh$. For the finite family just constructed
take one representative for each simple class
that occurs. If their multiplicity matrix has
independent columns then it has at least $c$ rows.
I131 supplies the opposite inequality on **all**
simple pairs. A missing pair would give a separated
list of length at least $c+1$ by adjoining it to
the rows. Thus every pair has occurred, and
inherits the positive form of I132. This criterion
also applies to $c=0$, and for $c=1$ nonvanishing
in I132 gives the required independence. In
particular the two starred rows with a unique good
residual simple need no comparison of induced
cycles or traces. Higher column counts require
a proof of independence.
