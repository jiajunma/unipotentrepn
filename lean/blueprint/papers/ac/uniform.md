# Descent data that are independent of a top term

[AC companion](README.md) · [#497](https://github.com/jiajunma/unipotentrepn/issues/497) · [#498](https://github.com/jiajunma/unipotentrepn/issues/498) · [JAMS 3.6 and 5.2](https://doi.org/10.1090/jams/1082)

For a parameter with balanced pairs one simple can have more than one signed term. We record how to use the same smaller label for a whole simple. There are two distinct questions. On the orthogonal target we must compare radial extensions across different frame opens. On the symplectic target we must read the character of the residual reflection after changing the filtration.

## GD1. A single transverse label for the orthogonal simple

Fix the dimensions $p,q,2m$ of GW1. Fix **one** ordered symplectic splitting $R\oplus R^*$, bases and the two opposite positions in GC1 for all modules in this comparison. For every contributing $F$ we may arrange $f(W_+)=R$ and $f(W_-)=R^*$ by the symplectic action on the joint top. The choice is possible since dual bases of any complementary pair give a symplectic basis. Thus the two matrices of position variables and their Gram rings are the same for all the open tests.

On a given coupled simple $N$, every two frame opens $\Omega,\widetilde\Omega$ used in GW1 have nonzero joint restriction. Indeed they are invariant under the full row group $K$. Their nonempty intersections with the coordinate support meet every ordinary irreducible support by OQ2, since the remaining group is connected and the row group permutes the ordinary isotypic parts transitively. The two opens in each such irreducible support intersect. Consequently the maximal ranks $s_i^*$ in GW3 are independent of the open. The bits of (GW2) are also independent. On the common dense rank locus they are the characters of the same stabilizer component groups, with zero by convention when the relevant group has dimension parameter zero.

After removing the same two bits, the two simple radial modules $R_{\rm rad}$ of GW5 agree on the intersection of the **base** opens $g\ne0,\tilde g\ne0$. Indeed the frame pullbacks are identified by the identity on $N^\circ$, and the equivariant graph descends by the submodule and section argument in GW2. Both projections of the descended graph are isomorphisms by faithfulness and flatness there. By ordinary simplicity and DL1 the global radial modules agree. Therefore the transformed simple $\mathcal F$, its nonzero transverse localization and its fibre at $o$ agree. On that fibre the underlying $B'$ action is intrinsic by evaluation in (GC9). The algebraic stabilizer action is determined by its differential since the group $\mathrm{GL}(R)$ is connected, using its finite algebraic spans. After (GC10) the kernel action is the prescribed one. This shows independence of the smaller pair $T$ from $F$, all generating spaces, and the chosen frame pivots.

Conversely let two simple pair modules at the fixed target signature give the same $T$ and the same bits, possibly using **different** signed orbits. By GC4 their simple radial modules agree. The ordinary coordinate support of this simple is irreducible and meets both base opens $g\ne0,\tilde g\ne0$. Hence it meets their intersection. The full frame space above it is nonempty and detects the module by GW2, since one valid Gram open already supplies the section. On the intersection we therefore have a nonzero equivariant identification of the two twisted coupled modules by (GW3). Undoing the same twists and extending by DL1 gives an isomorphism of the two coupled modules with the row actions. The symplectic action is automatic as in GW1. Taking invariants as in (OQ3) gives an isomorphism of the original modules.

In summary we have an injection on isomorphism classes
$$
                          M\longmapsto (T,e_1,e_2).
 \tag{GD1}
$$
In particular it is unnecessary to multiply the bound by the number of signed orbits of the smaller simple.

## GD2. Uniform bounds for the two bits

Let $K_+,K_-$ be the maximal ranks of the two positions of the **coupled module for $T$** in SC1. If the smaller defining space is zero set both bounds equal to zero. With the sign convention of GW1 the upper right block of the compact slice acts from $R^*$ of positive sign and the lower left block from $R$ of negative sign. The rank bounds on these two blocks throughout $\operatorname{Supp}\operatorname{gr}T$ are respectively $K_+,K_-$. Indeed the entire proof of (GZ1) up to the final identification of the ranks with their **top values** only uses the two maxima, and the projection in either polarization is bounded by its own maximum. In particular it applies also when the next step is balanced.

For any nonnegative upper bounds $u_+\ge K_+,u_-\ge K_-$ put
$$
                a=p-2m+u_+,\qquad b=q-2m+u_- .
$$
At a contributing $F$, formula (GC5) gives $s_1\le K_+$ and $s_2\le K_-$. Thus $a,b\ge0$ by (GW1). If $a=0$, then $w_1=0$ and $s_1=u_+=K_+$. The whole smaller symbol therefore satisfies (GZ1) in this block, regardless of the number of terms in its cycle. Apply GZ2–GZ4 **in this block alone** to get $s_1^*=s_1$. This forces $e_1=0$ in GW3. The same argument works for $b=0$. Consequently the number of possible original modules over a fixed $T$ is at most
$$
             \begin{cases}
              0 & \min(a,b)<0,\\
              2^{[a>0]+[b>0]} & a,b\ge0 .
             \end{cases}
 \tag{GD2}
$$
No quasi-distinguished assumption occurs in this implication. We can improve either bound separately by improving the corresponding upper rank on $T$.

## GD3. Reading the surviving reflection in the other direction

Return to a symplectic target, including its genuine variant. Suppose $d=1$ and the polarization $X_\epsilon$ in SC1 has the full coordinate rank at the selected top point $f$. Let $T$ be the smaller orthogonal module of SC2. The reflection in the unused line acts trivially on the unique top line of $T$ at the shortened diagram with that line added. In the notation of [M4](marks.md#m4-which-character-occurs), the cut in coordinate $\epsilon$ is positive.

Here one needs the stabilizer action through the symbol calculation. We give the details. On the rank open of SC2 the filtration used in DL4 is equivariant. In fact the normal kernel $J$ has the filtration transported from an invariant filtration on $T_0$ at the base point, and on every chart the displayed normal derivative filtration equals
$$
                       \sum_{i+j\le h} A_i^{\rm ord}\,J_j
$$
in degree $h$, with $A_i^{\rm ord}$ the operators of order at most $i$ including the coefficient filtration. One inclusion is compatibility in DL4 and the other follows by taking just normal derivative monomials. Thus the construction glues and is preserved by the full row and column groups. The shifted generating filtration in DL5 is also invariant since the column dilation is central for those groups. All group actions on vectors are retained in both comparisons.

The equivariant class over the joint orbit is therefore unchanged. Explicitly the bounded inclusions between the two order lattices on the position open can be taken with common shifts by a finite cover. Their quotient is killed by a power of the parameter and the intersection calculation of OQ4 gives equal ungraded classes. Restriction to the joint top uses the common rank open in symbol coordinates. There the symbols are supported on the single reduced orbit locally and the class is read by the finite ideal filtration and evaluation in [B3–B4](cycles.md#b3-orbits-and-their-equivariant-bundles). If a power occurs in comparing the lattices, the same ideal filtration counts all its layers by intersection refinement. The order and Bernstein identification in DL5 preserves the action on weight spaces.

Over the joint point the map from the fibre of $\operatorname{gr}J$ given by normal degree zero is an isomorphism onto the symbol fibre. Indeed the other normal monomials give its free polynomial variables before evaluation by (DL1), and the tangential symbols are on the graph (DL6). This identification is equivariant for the simultaneous stabilizer since the map itself is inclusion of the intrinsic normal kernel. In particular for a reflection fixing $f$ the column element is $1$, the character of (SC2) contributes no scalar and the action on the symbol fibre is exactly its action on the line of $T$. The complement is in the primitive length-one factor of sign $\epsilon$ by SC3. By (OQ5) the dimension of the invariant part is the given positive coefficient. By [OD1](ordinary.md#od1-multiplicities-including-repeated-pairs) the smaller fibre is one-dimensional. Its reflection must act by $+1$. This proves the claim, including on the full disconnected group.

For [#497](https://github.com/jiajunma/unipotentrepn/issues/497) use `BMSZ.AC.PacketDescent.radial_label_independent` and `dense_bits_from_ranks`. For [#498](https://github.com/jiajunma/unipotentrepn/issues/498) include `residual_character` before applying the painted cut test. All three arguments concern an actual simple module, and require no choice of an ordering of its different top terms.
