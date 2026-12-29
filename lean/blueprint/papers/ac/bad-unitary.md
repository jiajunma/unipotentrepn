# The paired bad tail of a unitary chain

[AC companion](README.md) · [#567](https://github.com/jiajunma/unipotentrepn/issues/567) · [Counting v4 Lemma 7.6 and Theorem 7.7](https://arxiv.org/pdf/2205.05266v4#page=52) · [Ordering by parity](ordered-chain.md) · [The adjacent inequality](adjacent-unitary.md)

For a column list $g$ in decreasing order let $\mathscr D(g;u,v)$ be the finite set of alternating **generator** diagrams of that shape in signature $(u,v)$, empty for a negative coordinate. The empty list has one diagram at $(0,0)$. Split the dual rows as in [UJ2](unitary-parity.md#uj2-a-test-at-the-jumps) into the good heights $g$ and two copies of the bad heights $b$, and put $t=\sum b_i$. We prove an upper bound, before considering any induced members,
$$
  \#\{ \text{simple pair classes in the specified sector killed by } I_\lambda \}
                \ \le\ \#\mathscr D(g;p-t,q-t).
 \tag{UE}
$$
The left side refers to the original signature $(p,q)$ and the half-neutral character of the entire list. We also prove the bound for the abstract simple Weyl modules with the two open tests and the bits of (UR1). No counting formula or irreducibility theorem for parabolic induction enters the proof.

## UE1. Reading a prefix with even deck bits

Take a chain for which [UD2](adjacent-unitary.md#ud2-one-split-arrow) can be applied $m$ times, so the outside bits at those stages vanish. Let the successive split dimensions be $(p_i^+,p_i^-)$, starting at $i=0$, and put $g_i^\epsilon=p_{i-1}^\epsilon-p_i^\epsilon$. Thus $g_i^++g_i^-=c_i$. By [UD5](adjacent-unitary.md#ud5-a-single-rectangular-exchange) the numbers
$$
                   h_i^\sigma=g_i^{\,(-1)^{i-1}\sigma}
                          \qquad (1\le i\le m)
$$
are decreasing in the weak sense for each generator sign $\sigma$. Set $h_{m+1}^\sigma=0$. Take $h_i^\sigma-h_{i+1}^\sigma$ rows of length $i$ with generator sign $\sigma$. Their columns have heights $(c_1,\ldots,c_m)$, and in the $i$th position from the generator their sign counts are $g_i^\epsilon$. The signature is therefore $(p_0^+-p_m^+,p_0^--p_m^-)$. The diagram recovers every drop and hence every intermediate dimension. By the reconstruction in UD2 it and the final module determine the original simple up to isomorphism. No identification of this auxiliary diagram with a coefficient of the original cycle is being made.

In particular when **all** bits vanish, the upper bound is the number of diagrams for the whole list and the given signature. The last zero space has just the scalar Weyl algebra, with the only possible simple of dimension one. Each step requires only the two open tests on the current chain, preserved by UD1–UD2.

## UE2. The two odd endpoints

Consider separately a nonempty list
$$
             c=(b_1,b_1,b_2,b_2,\ldots,b_l,b_l)
$$
of paired heights in decreasing order with a common parity. Its sum is $2t$. Suppose the two outside bits are both one, and every internal bit is zero. Call the outside spaces $P,Q$, and write $V=V_1$ of dimension $2t-b_1$. Exchange only the $Q$ component of the first arrow. This gives the positions
$$
     V\xrightarrow{A}P,\qquad Q\xrightarrow{D}V,\qquad
        V_s\to\cdots\to V_2\to V .
 \tag{UE1}
$$
Here $D$ can absorb the sign of the exchange. Use the determinant correction of [UR2](ordered-chain.md#ur2-deck-signs-and-a-stabilizer-obstruction). The bits do not change.

There are finitely many matrix orbits for these positions. For fixed rank of $D$, modulo changes at $Q$ it specifies just a subspace in $V$. The same information is given by an onto map from $V$ to a space of the complementary dimension up to basis change at its target. With that map and $A$ we have the split orientation of [X1](weyl-orbits.md#x1-the-two-spaces-of-arrows). This proves finiteness including all rank strata. The orbit charts of [X2](weyl-orbits.md#x2-orbit-charts-inside-ambient-affine-charts) use a linear transporter equation at each arrow and apply in either direction. Thus the simple module has a dense position orbit here. At a point of this orbit all the tail arrows $X_i$, $i\ge2$, are injective. Their minors act exactly as before the partial exchange, and [DL1](differential.md#dl1-extension-from-an-open) applies to the new positions.

The scalar test (UR2) rules out a nonzero cokernel of $A$, since scaling one line of a complement in $P$ would give a single odd bit. It similarly rules out a nonzero kernel of $D$. We claim
$$
                     V=\ker A\oplus\operatorname{im}D .
 \tag{UE2}
$$
The injective tail identifies its spaces with a flag $V=F_1\supset F_2\supset\cdots\supset F_s=0$. A torus on $V$ preserving this flag acts also on the tail by restriction. Those internal actions have zero bits.

* If $\ker A\cap\operatorname{im}D$ contains a nonzero vector $w$, take the deepest $F_i$ containing $w$. A projection onto $\mathbf Cw$ killing $F_{i+1}$ preserves the whole flag. For this projection $e$ take $1+(z-1)e$ on $V$ and the tail restrictions. It preserves $\operatorname{im}D$, and $Ae=0$. Thus it lifts by $D$ to a one-line scaling on $Q$ and uses the identity on $P$. This violates (UR2).
* If $U=\ker A+\operatorname{im}D$ is proper, take the last $F_i$ not contained in $U$ and $w\in F_i\setminus U$. Take the projection onto $\mathbf Cw$ killing $U$, hence killing $F_{i+1}$. This also preserves the flag. It fixes the $D$ map with identity on $Q$ after forming the torus as above. It induces a one-line scaling on $V/\ker A=P$, again contradicting (UR2).

This proves (UE2). In particular $AD$ is an isomorphism and $\dim P=\dim Q=t$. The argument includes a missing block, since an obstruction involves only the block where a line can actually be scaled.

## UE3. At most one tail

Now take just $A,D$ as positions, keeping the rest of the Weyl algebra as coefficients. The open $\det AD\ne0$ is a transitive orbit for the two outside groups and $\mathrm{GL}(V)$. A frame is obtained using $D$ on its image and a basis of $\ker A$ by pivot minors, and $AD$ to match $Q$ with $P$. These choices give local sections, with roots added for the covers, and differentiating a section gives the required tangent surjectivity. There is no normal space on this open. In the splitting (UE2), in the order $\operatorname{im}D,\ker A$, the stabilizer uses
$$
       (h,h,h\oplus k)
          \text{ on }(P,Q,V),\qquad
            h\in\mathrm{GL}_t,\quad k\in\mathrm{GL}_{t-b_1}.
$$
Its two outside roots square to the same determinant. Use the same root on both factors to lift $h$. Their simultaneous sign change acts trivially because the two prescribed bits are odd. This action descends to an ordinary strong action of $\mathrm{GL}_t$ on the fibre of DL3. Independent sign changes have the prescribed scalar values, which reconstruct the action of the full preimage. Explicitly the full action differs from the action of the equal-root lift by the factor $z_P/z_Q\in\{1,-1\}$. There is no new choice of character. The $k$ block and every deeper block are ordinary and strong.

The fibre on this orbit is ordinary simple for the remaining Weyl algebra by [DL3](differential.md#dl3-fibre-over-a-transitive-orbit) and the group generation argument of UD2. It has both tail tests by [UD1](adjacent-unitary.md#ud1-keeping-position-tests-under-transport), since only the first arrow was partially exchanged. It determines the original simple, by the fibre reconstruction, uniqueness over an open and inverse Fourier exchange. It is an all-even-bit chain in signature $(t,t-b_1)$ with column list
$$
                       (b_1,b_2,b_2,\ldots,b_l,b_l).
$$
All positive row lengths are odd since a new row length can end only after an odd number of columns. The number of rows is $b_1$, also the signature difference. This forces every generator sign to be positive. Thus UE1 gives at most one possibility, including the one-column case when the second summand of the signature is zero. This establishes the tail bound without any existence assumption.

## UE4. Reassembly

Use the order of [UR1](ordered-chain.md#ur1-the-ordered-lift) for a simple pair module. The lifted Weyl simple satisfies the two open tests by [UR6](ordered-chain.md#ur6-both-orientations), and the lift preserves distinct classes. If $m$ is the number of good heights, (UR1) says exactly that we have $m$ successive outside bits zero, followed, when $b$ is nonempty, by the odd outside bit of UE2. Indeed the initial bit is $N-c_1+\delta$ and successive internal bits compare the two adjacent heights. Delete this prefix by UE1. If there is no remaining height, the terminal signature is $(0,0)$ and the scalar module is unique. Otherwise UE2–UE3 require terminal signature $(t,t)$ and leave at most one possible terminal module. Consequently the diagram of UE1 belongs to $\mathscr D(g;p-t,q-t)$ and determines the starting class. This proves (UE). The cases of zero good heights and total dimension zero give the empty prefix and the same conclusion.

As an example let the good-first order be $(1,2,2)$ in the linear sector. The two bits on the internal vertices are $1,0$. The only possible signature after deleting the first column is $(2,2)$. At signature $(3,2)$ the first drop must be positive, so there is at most one simple. The sorted transpose has rows $(3,2)$ and admits both choices of generator sign on the row of length two. Counting the signed points independently would give an upper bound of two. The different counts will be reconciled by the cycle of the induction.

The proposed targets for [#567](https://github.com/jiajunma/unipotentrepn/issues/567) are `BMSZ.AC.MixedUnitary.bad_complement`, `bad_tail_unique` and `signed_prefix_bound`. Only a one-arrow untwisted exchange is used in UD5. The odd-bit argument itself uses a partial change of Weyl generators and the stabilizer obstruction.
