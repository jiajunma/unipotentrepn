# A direct upper bound for the two unitary rows

[A-2.1](../THEOREM21.md) · [Chapter 36](../../src/chapters/written_unitarycount.tex) · [UD1–4](../ac/adjacent-unitary.md) · [UE1–4](../ac/bad-unitary.md) · [#321](https://github.com/jiajunma/unipotentrepn/issues/321) · [#565](https://github.com/jiajunma/unipotentrepn/issues/565) · [#567](https://github.com/jiajunma/unipotentrepn/issues/567)

## I71. One deletion at outside bit zero

Consider an ordinary simple Weyl module on a split
chain as in [I54](arrow-lift.md), in the strong
convention of I57. Keep the two full-rank tests of
[I66](arrow-opens.md) and arbitrary prescribed internal
bits. Assume the current outside bits are zero.
Write $X_1=(A_+,A_-)^t$ in blocks from $V=V_1$
to $P_+\oplus P_-$ and $Y_1=(B_+,B_-)$ in the reverse
direction. Put $n_1=\dim V$, $p_\epsilon=\dim P_\epsilon$.
Let $a_\epsilon,l_\epsilon$ be the maximal ranks of
$A_\epsilon,B_\epsilon$ on their respective supports.
They can be tested separately by local nilpotence of
minors. Apply [I68–69](arrow-rank.md) to $A_\epsilon^t$
with domain $P_\epsilon^*$ and all other Weyl variables
as coefficients. The strong group on $P_\epsilon$
is ordinary and acts trivially on those coefficients.
Thus
$$
          a_\epsilon+l_\epsilon\le n_1 .
$$
Both full-rank tests require the respective sums to
be at least $n_1$. It follows that
$a_++a_-=n_1$ and $l_\epsilon=a_{-\epsilon}$.
Consequently on the dense injection open the image
is a direct sum $U_+\oplus U_-$ of dimensions $a_\pm$.
This is a single orbit of the three matrix groups.
The individual rank equations and injectivity give
a locally closed locus with transporters by completing
image frames and matching the domain. The orbit is
open in the product of the two specified rank strata.

Identify $V$ with the image. Split
$P_\epsilon=U_\epsilon\oplus C_\epsilon$.
The stabilizer is given by upper triangular blocks
with diagonal $h_\epsilon,k_\epsilon$ there, and
$h_+\oplus h_-$ on $V$, with the prescribed root
if present. The normal space is
$\bigoplus_\epsilon\operatorname{Hom}(U_{-\epsilon},C_\epsilon)$
by the differential of each rank condition from kernel
to cokernel. In [I60](arrow-charts.md) take the remaining
Weyl algebra as $B$. Divide the fibre action by the
ordinary normal determinant. Its differential is then
the strong action on the remaining arrows. The additive
blocks and the $k_\epsilon$ act trivially by zero
differential and connectedness. At $V$ pull the
determinant root back by multiplying the two roots
at $U_\pm$. The old bit at $V$ is now the bit on
**both** outside blocks. The kernel of this multiplication
acts trivially. For a missing block use the single
remaining root and keep any scalar sector separately.

The new fibre is an ordinary simple on the shorter
chain by I60 and [I67](arrow-rank.md). The two full
tests for the remaining arrows survive separately by
I67. The two ranks and the equivariant isomorphism
class of this shorter module determine the starting
one. Indeed restore the specified determinant and
root actions on the stabilizer and apply I60 and I58.
If $n_1=0$ this reads the single final column, with
the sole scalar simple on the empty chain.

## I72. Fixing the next injection first

Suppose the first two deletions of I71 are allowed,
so the outside bits and the bit at $V_1$ vanish.
Denote the outside dimensions after them by
$a_\epsilon,a'_\epsilon$ successively. Thus the
first image and the image of the composite have
these split dimensions on a common dense position
open. Indeed I67 applied over the first orbit gives
the position support of the tail in its frame, and
I71 applies to its first arrow.

For the adjacent estimate reverse the order of
restriction. Freeze an injection $X_2:V_2\to V$.
This is one open orbit under changes of basis at
$V$, by column completion. Identify its image with
$D=V_2$ and write $V=D\oplus R$, $r=\dim R=c_2$,
$$
                 X_1=(J,C):D\oplus R\to P_+\oplus P_- .
$$
The normal space is zero. The stabilizer at $V$ consists
of $\left(\begin{smallmatrix}h&H\\0&k\end{smallmatrix}\right)$
with $h$ acting also at $V_2$, $H:R\to D$ and
$k\in\mathrm{GL}(R)$. A possible bit on $V_2$ is
retained. Keep the first and all later arrows as
coefficient variables. By I60 and I67 the resulting
fibre is ordinary simple. The first reverse map still
attains rank $n_1$. In particular its projection to
$R$ attains rank $r$. This is the derivative matrix
dual to $C$, whose entries commute with $J$.

Restrict next at $J$. Its dense orbit is the split
injection with dimensions $a'_\epsilon$ by the joint
position assertion above. Use changes of frame with
$H=0$ to transport $J$, keeping $C$ and later arrows
as coefficients. Divide by the normal determinant
as in I71. The resulting ordinary simple $T_J$ still
has full derivative rank $r$ for $C$ by I67.
Write the image of $J$ as $D_+\oplus D_-$ and
$P_\epsilon=D_\epsilon\oplus\bar P_\epsilon$. Project
$C$ to $Z_\epsilon:R\to\bar P_\epsilon$.
By the position rule of I67 these maps have maximal
ranks $k_\epsilon=a_\epsilon-a'_\epsilon$ and the
stack is injective on the dense open, since $X_1$
was injective with the indicated split image modulo
the image of $J$. In particular $k_++k_-=r$.

The group of additive $H$ fixes the $J$ variables
and acts on $C$ by $C-JH$. It preserves the normal
kernel in the $J$ chart since it fixes those positions
pointwise. Its vector field differentiates only $C$,
so on the fibre there is no scalar correction and
$J$ takes its fixed value. These are all translations
in $S_\epsilon:R\to D_\epsilon$, the remaining
coordinates of $C$. The additive actions are algebraic,
so each of these partial derivatives is locally nilpotent
by differentiating polynomial orbits. Hence
$$
        T_J=\mathbf C[S]\otimes T_0,\qquad
        T_0=\bigcap_\alpha\ker\partial_{S_\alpha}.
$$
For a single coordinate subtract $S^b\partial_S^b v/b!$
at the largest surviving order $b$. Descend and use
the highest derivative for uniqueness. Repeat in
commuting coordinates. This also proves that $T_0$
is ordinary simple in the remaining variables, since
any proper nonzero submodule extends by polynomials.
The group
$\mathrm{GL}(\bar P_+)\times\mathrm{GL}(\bar P_-)
\times\mathrm{GL}(R)$ acts strongly and without any
deck bit on $T_0$, trivially on the later variables.
Indeed these changes act by blocks with zero translation
and the fields on the $S$ factor kill its constants.

The ranks on the $Z$ position support are unchanged.
The full derivative of $Z$ also attains rank $r$.
Otherwise every full minor of the derivative of $C$
acts locally nilpotently, since a term using an $S$
column lowers $S$ degree and the minors using only
$Z$ columns would already act locally nilpotently on
$T_0$. This contradicts the retained test. If $V_2=0$
the two frozen injections have no columns. The same
argument uses $D=0$, $T_J=T_0$ and $a'_\epsilon=0$.

## I73. The adjacent inequalities

In the positions $Z$ of I72 the dense orbit of the
three groups is open in the product of the two rank
strata of ranks $k_+,k_-$. Indeed on this open the
kernels are complementary in $R$, since the stack
is injective and the ranks sum to $r$. Choosing
bases of these two summands and extending the image
bases gives a transporter on rank minors. Its
stabilizer is the invertible part of the linear
space of simultaneous intertwiners. It is therefore
connected, by the line from one invertible tuple
to another with finitely many singular parameters
omitted. All chart conditions follow from I61.
In taking just these positions, the support is
the orbit closure. Higher ranks are excluded,
and the nonempty injection open is a single orbit.
The product of the individual rank strata is
irreducible by transitivity under independent
general linear changes and hence has that same
closure.

Use [I70](arrow-rank.md) with the larger group
allowing **independent** changes of the two copies
of $R$. It supplies their strong actions on the
existing simple $T_0$ with the other variables as
coefficients. Apply I68–69 to each $Z_\epsilon$
and its transpose. For its reverse maximal rank
$l_\epsilon$ this gives
$$
       k_\epsilon+l_\epsilon\le
                    \min(r,\dim\bar P_\epsilon).
$$
Since $\sum l_\epsilon\ge r$ and $\sum k_\epsilon=r$,
both sums $k_\epsilon+l_\epsilon$ equal $r$.
In particular
$$
    a_{-\epsilon}-a'_{-\epsilon}
     = k_{-\epsilon}\le \dim\bar P_\epsilon-k_\epsilon
     =p_\epsilon-a_\epsilon .
$$
These are exactly the two inequalities in (UC8).
All rank tests used in this argument are on the
given simple or its actual fibres. No existence
assertion for a simple extension on an arbitrary
orbit is needed.

## I74. Reading the initial columns

At $m$ successive steps with outside bit zero write
$p_i^\epsilon$ for the successive outside dimensions,
starting at $p_0^\epsilon$. The drops
$g_i^\epsilon=p_{i-1}^\epsilon-p_i^\epsilon$ are
nonnegative with sum over signs $c_i$. By I73 the
numbers
$$
                  h_i^\sigma=g_i^{(-1)^{i-1}\sigma}
                    \qquad(1\le i\le m)
$$
decrease weakly in $i$ for each generator sign $\sigma$.
Set $h_{m+1}^\sigma=0$. Take $h_i^\sigma-h_{i+1}^\sigma$
rows of length $i$ with generator sign $\sigma$ and
alternating signs from the generator. These numbers
give exactly the columns $c_1,\ldots,c_m$. Their
signature is $(p_0^+-p_m^+,p_0^--p_m^-)$ by summing
the sign counts at each position. The diagram recovers
all drops, hence all intermediate dimensions. Together
with the terminal equivariant module it therefore
determines the starting module by I71. This diagram
is used only as an index. We need no identification
of it with a particular cycle coefficient. In the
all-zero-bit case take the full list and use the
unique scalar simple at the end.

## I75. The two odd outside bits

Suppose the remaining nonempty list consists of
paired heights
$b_1,b_1,b_2,b_2,\ldots,b_l,b_l$ with $b_i$ weakly
decreasing, all of one parity. Set $t=\sum b_i$.
The two outside bits are odd and all internal bits
zero. Write the outside spaces as $P,Q$ of total
dimension $2t$. Exchange only the component at $Q$
of the first arrow. The new positions are
$$
       V\xrightarrow A P,\qquad Q\xrightarrow D V,
       \qquad \cdots\longrightarrow V_2\longrightarrow V,
                   \quad \dim V=2t-b_1 .
$$
I57 keeps the bits. These positions have finitely
many orbits. For fixed rank, $D$ up to changes at
$Q$ is a subspace of $V$. Equivalently it gives an
onto map to a space of complementary dimension,
up to basis change there. Together with $A$ this
is the split orientation in I62. On fixed rank
minors, take the quotient map by frames. A transport
carrying the subspaces to each other lifts to the
domain of $D$ by completing kernel and image bases.
This gives local closedness and the transporters of
I61 on each rank stratum. The remaining tail maps
are injective on the dense orbit by I58 and I67,
since their minors have not changed.

At this orbit $A$ is onto and $D$ injective. Otherwise
scaling a line in a cokernel complement or a kernel
gives one isolated odd bit, contrary to I60. The tail
is a descending flag starting at $V$ and ending at
zero. In fact
$$
                        V=\ker A\oplus\operatorname{im}D .
$$
If the intersection contains $w\ne0$, take the
deepest flag space containing it. Project onto its
line killing the next space. The projection $e$
preserves the flag and has $Ae=0$. The torus
$1+(z-1)e$ preserves the image of $D$ and induces
a single line scaling at $Q$, with identity at $P$.
All flag restrictions have zero bits, contradicting
I60. If the sum is proper, take the last flag space
not contained in that sum and choose $w$ there outside
it. Project onto its line killing the sum and therefore
the next flag space. This time the torus fixes the
image of $D$ pointwise and induces a single line scaling
on $V/\ker A=P$, again impossible. A missing outside
space creates no exception since a contradiction
uses only the side where such a line exists.

Thus $AD$ is an isomorphism and $\dim P=\dim Q=t$.
The pairs with these properties form one open orbit
in the two first positions. Use $\operatorname{im}D$
followed by $\ker A$ to get a frame by nonzero minors.
The matrix stabilizer is
$$
                 (h,h,h\oplus k)\ \text{on }(P,Q,V),
             \qquad k\in\mathrm{GL}_{t-b_1}.
$$
Apply I60 on this orbit, keeping the remaining arrows
as coefficients. There is no normal determinant.
The two roots over $h$ have identical square.
Simultaneous sign change acts trivially. Their equal-root
lift therefore descends to an ordinary action, and the
whole preimage acts by that action times $z_P/z_Q$.
There is no free sign choice. The resulting strong
fibre is ordinary simple by I67. The remaining arrows
keep both tests. They form an all-zero-bit chain in
signature $(t,t-b_1)$ for the list
$b_1,b_2,b_2,\ldots,b_l,b_l$. Its $b_1$ rows all
have odd length, since each positive length can end
only at an odd index. Their signature difference is
$b_1$. Hence every generator is positive and I74 gives
at most one possibility. Restoring the specified roots,
applying I60 and undoing the exchange prove uniqueness
of the original odd-bit tail **if it exists**.

## I76. The bound for every original simple pair

Use the actual pair and cover of (2.2). If there is
a simple, [I52–53](signature-obstruction.md) force the
split into good heights $g$ and pairs of bad heights
$b,b$, with $p,q\ge t=\sum b_i$. Reorder with good
heights first, then consecutive pairs of the bad
heights, weakly decreasing in each group. By I55–57
each simple pair determines a strong simple Weyl
module in this order from which it is recovered.
Both rank tests hold by [I66](arrow-opens.md).

The first outside bit is $N-c_1+\delta$ and subsequent
ones are the adjacent sums $c_i+c_{i+1}$ by I57 and
I71. Thus each good step has bit zero. If $g$ is empty
and there is a bad tail, its first bit is already odd.
Otherwise the transition gives the odd bit for the
nonempty bad tail. Inside it all bits are zero.
Consequently I74 and I75 attach to each starting pair
a generator-signed diagram for $g$ at signature
$(p-t,q-t)$, and two classes with the same diagram
agree. For the empty tail the residual module in I74
is the scalar one. With no good heights and a nonempty
tail the diagram is empty, forcing $p=q=t$ by I75.
At $N=0$ the only possible simple is the prescribed
sector on the line.

This proves precisely the required inequality
$$
 \#\{\text{simple pair classes at the given ideal and sector}\}
   \ \le\ \#\mathscr D(g;p-t,q-t).
$$
The right hand side is the index set of the positive
models in [I35–37](unitary-columns.md). It agrees with
[unitaryList](../../../CombUnipotent/CountingProof/ACount.lean)
on the **sorted** input. In the split case the list
enumerates the two generator counts at every length
once, filtering by $(u+t,v+t)=(p,q)$. This catches
a failed size bound before taking any natural
differences. On a paired list the filter is precisely
the displayed residual signature. With no split both
the list and the competitor set are empty. The finite
list theorem counts these indices. The injection
above supplies the comparison with actual pairs.
No classification theorem for the ambient category
or independence of global distribution characters
enters this bound.
