# Exhaustion at good parity by alternating the two descents

[AC companion](README.md) · [#498](https://github.com/jiajunma/unipotentrepn/issues/498) · [#19](https://github.com/jiajunma/unipotentrepn/issues/19) · [JAMS 3.6, 3.16 and 5.2](https://doi.org/10.1090/jams/1082) · [Corrected tail convention](../../../../papers/BMSZ_correction.tex) · [All simple cycles](ordinary.md)

The upper bound needed in [HC5](identification.md#hc5-what-remains-of-a-counting-argument) can be proved for **all** good parameters by using the information retained in the associated cycle calculation. We give the finite injection. Its values are counting labels. We need no claim that it inverts the construction on the nose. In particular the proof never assumes that equal marked cycles distinguish arbitrary paintings.

Fix a classical signature and a good-parity dual list $\delta$. A module in the count is a simple pair module killed by $I_\lambda$ in the prescribed sector. All ordered orthogonal signatures use full groups. Write $L_s(\delta)$ for the set of extended paintings at this signature, using both $B$ labels, with an additional bit precisely for $B$ and for nonempty $D$. The two conclusions are
$$
 \begin{gathered}
    M_1,\ldots,M_t\ \text{pairwise nonisomorphic modules in the count}
                   \quad\Longrightarrow\quad t\le |L_s(\delta)|,\\
    \text{the constructed map on } L_s(\delta)
         \text{ exhausts both the pair and smooth classes.}
 \end{gathered}
 \tag{PC}
$$
For the quaternionic groups these conclusions already follow by OS3 and HC4. We prove (PC) in the four ordinary types, without the character or cell bound in Counting.

## PC1. Induction data

Induct on the number of positive dual rows, simultaneously in all ordered signatures of the relevant type. By [HC2–HC3](identification.md#hc3-membership-and-separation) every constructed class is simple in the required sector and the constructed map is injective. In particular the same holds for its compact-finite modules by AS3 and AS6. This part of the prior proof only used nonvanishing, the actual cycle, the elementary recovery bits, corrected painting descent and the joint uniqueness theorem. It did not use (PC).

Once the inequality in (PC) is available in a given size, any omitted pair class adjoined to the constructed list gives a contradiction. Every such module is then identified with an actual compact-finite module of the construction. Thus we have the polynomial presentation of [GR2](rotation.md#gr2-the-preceding-oscillator-on-the-two-row-blocks) at every **smaller nonempty orthogonal** list before using it on the current step. At zero orbits, including the empty seeds, [HC4](identification.md#hc4-unconditional-tests-for-arbitrary-members) and [OD2–OD3](ordinary.md#od2-a-finite-upper-bound-at-a-single-signed-orbit) give (PC) directly.

Maintain one extra assertion on the symplectic and metaplectic steps. For a nonempty list assign a counting label to each simple. This assignment is injective, and the ranks $K_+,K_-$ of its two rectangular positions from SC1 satisfy the bounds in PC2–PC3 below. At a single odd row of $C$ the smaller orthogonal space is empty, there is a unique label with empty $D$ precursor and both bounds are zero. The same assertion is then immediate, including the row $[1]$. In this induction the counting label of a symplectic simple and the label of its actual realization need not have been compared.

Here are the finite inputs on paintings. Each is applied to the unselected shapes with an independent subset of primitive pairs, as in (3.8).

* The [image theorem for $C,M$](../../../CombUnipotent/MYD/CMDescentTotal.lean#L49) gives a **unique** preimage of a compatible orthogonal painting when the first two rows are strict. At a positive tie it requires and suffices that the orthogonal tail does not end in $s$. The second row is zero if absent. Both compatible $B$ labels are included.
* The [primitive-pair rule](../../../CombUnipotent/MYD/Primitive.lean#L86) deletes the first designated pair on descent from $C,M$ and retains all the designated positions on descent from $B,D$. A strict first pair contributes one independent bit if its difference is even. This includes a lone positive even row with the second height zero. A positive tie contributes no bit. For a lone odd row there is no such bit and the preceding $D$ list is empty.
* The [two-step image and signature](../../../CombUnipotent/MYD/BDImage.lean#L66) describe orthogonal paintings by an inner orthogonal painting and a genuine one-column $D$ tail. Their explicit conditions are used in PC4 below. This is the corrected descent of [H1](histories.md#h1-the-data-passed-to-the-next-step).

## PC2. Symplectic target with strict first pair

Write $r$ for the target rank, $n$ for the size of the smaller orthogonal space. When the first two rows are strict the excess is zero. By [SC1–SC3](symplectic-source.md), choosing positive positions gives a nondegenerate dense chart, with an ordered smaller orthogonal simple $T$ of signature
$$
                (u,v)=(n-K_+,K_+),\qquad K_-=u .
 \tag{PC2}
$$
The label $T$ is intrinsic. In fact the position orbit is specified by $K_+$, and changing a point in the orbit transports the fibre by the group action, including the normalization (SC2). Conversely two originals giving the same ordered isomorphism class of $T$ have the same position orbit and stabilizer fibre. They agree by DL3, DL1 and (OQ3). This argument does not require them to meet the same signed term. A fixed matrix realization of the ordered source may be chosen using any isometries, since changes of orthonormal frames act by the compact group.

By induction write $T$ by its unique **constructed** orthogonal label, including the outer bit $\delta_0$ when present. Denote the painting and its primitive selection by $\rho,\wp_0$. The strict case of PC1 gives one painting over this precursor. Carry $\wp_0$ back and set the new primitive bit equal to $\delta_0$. Precisely when no first bit is possible the precursor is empty $D$ and has no outer bit either. This gives an injection into the symplectic labels. The ranks carried by this counting label satisfy
$$
                          K_+=v,\qquad K_-=u .
$$
The argument includes the smallest genuine case with a single even row and a one-dimensional $B$ precursor.

## PC3. Symplectic target with a balanced first pair

Now $d=1$. For any contributing orbit the two position ranks at its joint point sum to $n-1$. Therefore
$$
                     n-1\le K_++K_-\le n
$$
by [MR1](mixed-rank.md#mr1-statement). At least one of the two position ranks there is maximal, and the image is nondegenerate. We show that a positive-position chart of rank $K_+$ exists in either case and yields an orthogonal $T$ whose outer bit is zero and whose last tail letter is different from $s$. Use the ordered signature
$$
                           (u,v)=(n-K_+,K_+).
$$

**Sum equal to $n-1$.** Both ranks at the chosen top point are maximal, so use positive positions in SC2. The unused line is in the positive sign of the orthogonal source. By [GD3](uniform.md#gd3-reading-the-surviving-reflection-in-the-other-direction) its reflection acts by $+1$ on the corresponding top line of $T$. By induction $T$ is an actual orthogonal construction, necessarily for a nonempty list since the tie was positive. Before its final determinant every nonzero first positive coordinate of a marked leading pair is positive by [H4](histories.md#h4-existence-of-a-surviving-path). That determinant negates the mark on this factor. Hence its bit is zero, and by the cut test of H4 the last letter of its painting is different from $s$. In this case $K_-=u-1$.

**Sum equal to $n$.** Start with a dense polarization at the chosen top point. If this is negative, the negative-position image has dimension $K_-=u$ in the positive sign of the source. Thus the ordered signature is still $(u,v)$. By [GP4](rectangular.md#gp4-two-full-projections) the positive-position chart exists as well and yields the same $T$. This uses both dense **coordinate** projections, even if only one of them is reached at this top point.

Again write $T$ as an actual orthogonal construction by induction. With $\varepsilon_\rho$ its orthogonal post-twist and $\delta_0$ its outer bit, its twist exponents in **sign order** are
$$
                    (e_+,e_-)=(\delta_0,\delta_0+\varepsilon_\rho)
                                         \pmod 2.
 \tag{PC3}
$$
If $\varepsilon_\rho=1$, [GR](rotation.md) excludes the sum $n$. Hence $\varepsilon_\rho=0$. This is the tail class $d$ by H4. On every top term, any nonzero length-one sign has exactly its corresponding twist in (PC3), since the orthogonal lift before these twists inserts the unmarked pair by [M4](marks.md#m4-which-character-occurs). In the initially visible polarization GD3 requires a positive cut in the corresponding coordinate. Thus the two equal bits in (PC3) must both be zero. In particular the outer bit is zero and the tail ends in $d$. Here $K_-=u$.

In both cases, $T$ is read from the unique positive-position orbit, so the same recovery proof as in PC2 applies. In particular a collision between the two rank sums is also impossible for a fixed $T$. Use the tie case of PC1 on its actual painting $\rho$ and carry back $\wp_0$ with no new bit. We have an injection into the symplectic counting labels. Summarizing the additional assertion for balanced input,
$$
       K_+=v,\qquad
       K_-\le
       \begin{cases}
           u & \rho\text{ ends in }d,\\
           u-1 & \rho\text{ ends in }r\text{ or }c .
       \end{cases}
 \tag{PC4}
$$
The last upper bound really uses the exclusion of the complementary ranks, and $u\ge1$ in that row. It will remove one excess possibility in the next orthogonal count.

## PC4. Orthogonal target and its allowed tails

Consider now $B$ or nonempty $D$ with at least two rows, written $(x,y,\delta')$. A single orthogonal row has zero orbit and was included in PC1. Fix the target signature $(p,q)$. Write $2m$ for the defining dimension of the intermediate symplectic group of type $C$ or $M$, and put $z$ equal to the first row of $\delta'$ or zero if absent.

By [GD1](uniform.md#gd1-a-single-transverse-label-for-the-orthogonal-simple) each simple has a smaller symplectic simple $T$ and at most the two dense determinant bits. Use the **counting** label of this $T$ from PC2 or PC3. It has an orthogonal precursor painting $\rho$ of the list $\delta'$ with signature $(u,v)$, and the specified primitive choices. Keep that record fixed for the moment. The list sizes give
$$
 \begin{gathered}
       2m-u-v=y-1,\\
       a=p-2m+v,\qquad b=q-2m+u,\qquad
       a+b=x-y+2=2j,\qquad j=(x-y)/2+1 .
 \end{gathered}
 \tag{PC5}
$$
For example in type $B$ the intermediate dimension is $y+|\delta'|$ and the inner size is $|\delta'|+1$. In type $D$ these are $y+|\delta'|-1$ and $|\delta'|$. Thus $j$ is a positive integer even when $x=y$. Here $a,b$ are the corrected tail exponents. The signature formula in [11.4](../../../CombUnipotent/MYD/BDImage.lean#L114) is exactly
$$
                  (p,q)=(u+y-1+a,\ v+y-1+b).
$$

The possible one-column tails from 11.4 have length $j$. In the strict case $y>z$ all such tails are allowed. When $y=z>0$ the inner last letter must be $d$ or one of $r,c$. In the former case again all tails are allowed. In the latter case the tail must contain $s$ or $c$. This is exactly the image condition in [11.8](../../../CombUnipotent/MYD/BDImage.lean#L47).

For completeness the count per $(a,b)$ is as follows. There are three possible classes according as the last letter belongs to $\{d\},\{r,c\},\{s\}$. The [range and extra condition](../../../CombUnipotent/MYD/TailExponents.lean#L8) and the [column construction](../../../CombUnipotent/MYD/TailColumn.lean) give the table for nonnegative $a,b$ of sum $2j$.

| Class | Ordinary range | Additional condition when $s$ or $c$ is required |
|---|---|---|
| $d$ | $a,b>0$ | $b\ge2$ |
| $r,c$ | $a>0$ | $b\ge1$ |
| $s$ | $a=0$ | $b\ge1$ |

There is one column per allowed class. For instance each $r$ costs $(2,0)$, each $s$ costs $(0,2)$ and each $c$ or $d$ costs $(1,1)$. The last two can occur at most once each and all letters have to be in layer order. In class $d$ the parity of $a$ specifies whether $c$ is also present. In class $r,c$ it specifies whether $c$ is present, with $d$ absent. The numbers of $r,s$ are then forced, with the all-$s$ column on the remaining axis. This also gives the table directly. Inserting the extra condition removes the $d$ column when $b=1$ and leaves no column when $b=0$.

The two-step painting bijection restores the entire orthogonal painting from $\rho$ and each such column. Its intermediate painting must be the one in the counting label of $T$ by the uniqueness in PC1. Carry the whole intermediate primitive selection to the target, unchanged at this orthogonal step. Different intermediate counting labels therefore give disjoint sets of available output labels, including when they differ only by a primitive bit. Every allowed column can use either final determinant bit.

## PC5. Comparing the two finite bounds

For each fixed intermediate $T$ the number of available output labels in PC4, with the final bit included, is
$$
 \begin{array}{c|c|c}
  \text{case} & \text{zero if} & \text{otherwise}\\ \hline
  y>z\ \text{or inner last letter }d
       & a<0\ \text{or } b<0
       & 2^{[a>0]+[b>0]}\\
  y=z>0,\ \text{inner last letter }r,c
       & a<0\ \text{or } b<1
       & 2^{[a>0]+[b>1]} .
 \end{array}
 \tag{PC6}
$$
Indeed $a+b\ge2$ and in the second row $a+(b-1)\ge1$. In the first case an interior pair gives two columns, an axis one. In the second use the same rule with the second axis moved to $b=1$, by the table of PC4.

These are upper bounds for the number of original simples over that $T$. In the first row use $u_+=v,u_-=u$ from PC2 or PC3 in [GD2](uniform.md#gd2-uniform-bounds-for-the-two-bits). The two exponents in GD2 are exactly $a,b$ by (PC5). In the second row use $u_+=v,u_-=u-1$ from (PC4). The exponents are $a,b-1$. Thus any finite list can be partitioned by the intermediate $T$ and counted in disjoint subsets of the available labels. This proves the fixed-signature inequality in (PC) for the orthogonal step, completing the simultaneous induction.

The comparison uses no numerical formula for the number of all simple modules. In particular a simple meeting several signed orbits is counted only once by GD1. If the next rank drop is balanced with an inner last letter $r$ or $c$, retaining the weaker bound $K_-\le u$ would give an extra factor of two at $b=1$ and would even permit the forbidden axis $b=0$.

## PC6. The packet statements

The inequality on arbitrary finite lists implies the same inequality on smooth classes by AS3 and AS6. In the notation of the paper the bound is twice the number of extended paintings for $B$ and nonempty $D$, and exactly the number of extended paintings for all other cases. This proves Proposition 3.6 in its entire good-parity range. Applying the filling argument of PC1 gives Theorem 5.2. Together with HC2–HC3 this gives Theorem 3.16. In every case the actual cycle of the resulting class is the table in H3–H5 with the stated final twist. This is another proof of 5.3 using exhaustion, while [OD1–OD3](ordinary.md) give a shorter proof if only that theorem is required.

**Checks on the edges.**

* For a lone even row in $M$ the empty $B$ parameter still has an orthogonal line. Its two ordered signatures and final determinant choices match the two empty $B$ painting labels and the new primitive selection. Treating the second row as absent for the primitive test would lose that selection.
* For $(1,1,1)$ in $C$ the orthogonal precursor is the zero orbit at $(1,1)$ as a **dual list**, with all ordered signatures of total size two available. At $(2,0)$ the untwisted positive cut is possible. At $(1,1)$ it is possible for both allowed tail letters $c,d$. At $(0,2)$ the last letter is $s$, which is excluded. There are three labels, including one for which the two reflected cuts both survive.
* When $x=y$ in PC4 the column length is one. Its four letters have exponents $(2,0),(0,2),(1,1),(1,1)$. If the extra condition applies, only $s,c$ remain. Thus one gets two labels at $(1,1)$ including the outer bit, in agreement with the second line of (PC6). The argument allows further ties in $\delta'$.

For [#498](https://github.com/jiajunma/unipotentrepn/issues/498) use `BMSZ.AC.PacketDescent.symplectic_label_bound` with (PC4) in its conclusion, then `orthogonal_label_bound`, `good_packet_inequality` and `good_packet_exhaustion`. An induction proving only the cardinal inequality at each step would lose the information required by GD2. This proof covers the good packets used in the AC argument. Counting v4 also studies other infinitesimal characters, connected forms, and the structure of coherent continuation. Those are separate assertions.
