# The mixed and general linear PBW ideals by parabolic flags

[AC companion](README.md) · [#539](https://github.com/jiajunma/unipotentrepn/issues/539) · [#542](https://github.com/jiajunma/unipotentrepn/issues/542) · [#222](https://github.com/jiajunma/unipotentrepn/issues/222) · [#223](https://github.com/jiajunma/unipotentrepn/issues/223) · [JAMS 4.6](https://doi.org/10.1090/jams/1082) · [Counting v4 §§2.4 and 2.6](https://arxiv.org/abs/2205.05266v4) · [Good input](single-reduction.md) · [The flag calculation](parabolic-core.md)

At the half-neutral character let $I_\lambda$ be the greatest proper stable ideal of [Z1](trace.md#z1-central-projection-and-the-correct-ideal). Use the full matrix group for stability. For a classical mixed parameter use the full BV orbit $\mathcal O$ and for a general linear partition use the transpose orbit. For a product take the product orbit and character. We prove
$$
 \begin{aligned}
       V(\operatorname{gr} I_\lambda)&=\overline{\mathcal O},\\
       (\operatorname{gr} I_\lambda)_e&= I(\overline{\mathcal O})_e
                                                &&(e\in\mathcal O).
 \end{aligned}
 \tag{PB}
$$
The first equality includes the cases beyond good parity of the ideal formula. The second concerns the scheme in the ambient space near the top. It allows arbitrary boundary phenomena. We do not use any smooth induction in this chapter. In particular the compact-picture witnesses in [W3–W6](witness.md) and [A5](linear.md#a5-scalar-induction-gives-the-opposite-bound-for-the-ideal) can be omitted for this computation.

## PB1. The central scalar on a parabolic quotient

Use the left ideal of [PJ1](parabolic-core.md#pj1-a-left-ideal-at-each-flag) with a block Cartan, positive roots including the radical roots and the shifted convention of [Z2](trace.md#z2-roots-and-finite-test-modules). The Cartan is unchanged on passing to the Levi. Write
$$
 \rho_{\mathfrak g}=\rho_{\mathfrak l}+\rho_{\mathfrak n},\qquad
 \rho_{\mathfrak n}(A)=\tfrac12\operatorname{tr}_{\mathfrak n}
                                                     (\operatorname{ad}A).
$$
Indeed each radical root contributes half its value. Choose a block scalar grading positive on the radical, negative on the opposite and zero on the Levi. For a full invariant $c\in U(\mathfrak g)^G$ order the words as in PJ1 and denote the pure Levi term by $c_{\mathfrak l}$. The other terms have a radical letter at the right end, by total grading zero. The projection intertwines Levi conjugation since the three spaces are Levi-stable and the multiplication decomposition is equivariant. Thus $c_{\mathfrak l}\in U(\mathfrak l)^L$.

For every Levi parameter $\nu$ the two shifted evaluations satisfy
$$
 \chi^{\mathfrak l}_{\nu}(c_{\mathfrak l})
       =\chi^{\mathfrak g}_{\nu+\rho_{\mathfrak n}}(c).
 \tag{PB1}
$$
In both evaluations discard the positive letters at the right and use the common highest weight $\nu-\rho_{\mathfrak l}$. The Levi highest weight calculation is the restriction of the ambient PBW evaluation to words in the Levi. If the Levi quotient has this invariant character, then $c-\chi^{\mathfrak g}_{\nu+\rho_{\mathfrak n}}(c)$ belongs to $L_0$ of (PJ1). It belongs to every conjugate by invariance. Consequently
$$
        K(J)\subseteq I_{\nu+\rho_{\mathfrak n}} .
 \tag{PB2}
$$
This uses properness from the free parabolic expansion and maximality in Z1, with the relevant full-group action.

We will use the **negative** scalar $-\rho_{\mathfrak n}$ on each linear block. The trace character on a residual skew block is zero, even in orthogonal dimension two. In the radical its matrix action is on the cross blocks and has trace a multiple of its original matrix trace, which vanishes. On the other radical blocks it acts trivially. For a full linear flag the character is scalar on each block by its trace definition. Hence if the linear blocks have sizes $h$, this choice contributes the strings
$$
     \rho_h=((h+1)/2-i)_{1\le i\le h}
$$
in the ambient parameter. In (PB1) their original Levi parameters are $\rho_h-\rho_{\mathfrak n}|_{\mathfrak{gl}_h}$. This is the normalization in (PJ9) for trivial linear input, where the antipode acts **before** taking the parabolic left ideal. The computation here only uses the left ideal and works without a group character integrating the scalar. For products of Levi factors one can evaluate the invariant tensor factorwise. Taking simultaneous invariants of two tensor factors for their separate groups gives the tensor of their invariants, by expanding a finite sum in linearly independent coefficients.

## PB2. One flag for each added bad pair

Use the ordinary complex forms also for the two starred types. In $C,D$ the bad lengths are even, in $B,M$ they are odd. They occur in pairs by the dual partition condition. Among all strings of half the weights of a row and its identical partner, one ambient Cartan coordinate is retained from each opposite pair, with a zero from the two zeros if present. Thus adjoining two rows of length $\kappa$ adds $\rho_\kappa$ up to signed permutation. We use the full invariant center, whose evaluations are symmetric in the squares [Z4](trace.md#z4-singular-rows-and-an-optional-center-check). This covers either orientation of type $D$.

Start with the list obtained by removing all bad pairs. This is a valid input to [SR5](single-reduction.md#sr5-recovering-the-local-ideal), including the empty list when allowed. For the induction step let $B'$ be the preceding maximal quotient with the two properties (PB). Use the parabolic of an isotropic $\kappa$-plane, with residual complex form from the preceding step. Its dimensions differ by $2\kappa$. On the Levi take the tensor of the scalar line in PB1 with $B'$, the latter as the actual quotient algebra. Take $J$ to be the kernel of the quotient map. Its symbol algebra is $\operatorname{gr} B'$ with the entire linear symbol zero. Indeed substituting the scalars for the linear letters does not raise the word length and the residual letters lift without change of length. Formula (PB2) thus gives a strict surjection in ordinary quotient filtrations
$$
                    U/K(J)\longrightarrow U/I_\lambda .
$$

The [proved mixed diagram rule](../../../CombUnipotent/Orbit/BVFull.lean) gives the new columns by sorting the two heights $\kappa,\kappa$ into the old columns $c'$. Apply `bvFull_mixed` to the good list with the previous and enlarged lists of bad pairs. This works in any insertion order and with repetitions by equality of the padded entries. In the notation of [I1](insertion.md#i1-the-insertion-rule), $q=\#\{j:c'_j>\kappa\}$ and $b=\kappa-c'_{q+1}$. Here the exception $e_{\rm exc}$ of (I) is **zero**. Otherwise the target multiplicity of length $q+2$ in the sorted merge would be $b$, odd, and the form on that primitive space would be alternating since $\epsilon=(-1)^q$. This contradicts validity of the merged shape. This parity test also works at $q=0$ and at $b=0$.

By [the closure calculation (HF4a)](frame-filtration.md#hf4-the-filtration-on-the-common-quotient) and [I2](insertion.md#i2-complex-bounds-and-attainment) the support of $U/K(J)$ is precisely the closure of this shape. At a top matrix $x$ every flag has the required middle top by I2. This gives reducedness in the fixed Levi algebra near every relevant point by the second assertion for $B'$. By [I3](insertion.md#i3-one-power-forces-all-flags-and-kills-their-vertical-tangent) the flag is
$$
                    E=\ker x\cap x^q V ,
$$
of dimension $\kappa$. Therefore [HF6](frame-filtration.md#hf6-what-one-flag-gives) gives length one at each generic top prime. This uses only the point calculation of I3. For the projective alternative [PJ3](parabolic-core.md#pj3-a-local-length-bound-for-the-ideal), the larger minors of the middle powers vanish in the local ring by the induction hypothesis, so the same argument of I3 works on a first-order thickening with $x$ fixed and gives zero vertical tangent.

The maximal quotient just obtained has support inside this closure. Its dimension is at least that of the orbit by the mixed estimate [L5](order.md#l5-conclusion-and-numerical-checks). Strict dimension drop [P3](annihilator.md#p3-dimensions-and-the-maximal-stratum) forces it to meet the top. Full-group stability gives equality of supports. Now HF6 gives the second line of (PB) for this quotient as well. This closes the induction, including the metaplectic parameter. In type $D$ the group, throughout the induction, contains both components. For example with dual rows $(2,2)$ the ambient dimension is four and $x^2=0$ with rank two on the top. The unique flag is $\ker x=\operatorname{im}x$. It belongs to the appropriate component over each $x$, and no doubling occurs at a point of either component. In type $M$ the first bad pair $(1,1)$ uses a zero middle space, the string $(0)$ and the unique kernel line over a regular nilpotent in dimension two.

## PB3. The kernel flag in type A

For a route through power minors with no projective calculation see [AM1–AM3](type-a-minors.md). Here we retain the flag proof as an application of PJ3.

For $\mathfrak{gl}_n$ let the dual rows be $c_1\ge\cdots\ge c_s>0$, $\sum c_i=n$, with no parity restriction. Use the ordinary flag with these successive block dimensions and the scalar quotient of PB1 on all blocks. The indicated parameter is the entire multiset $\coprod_i\rho_{c_i}$. It is already the required half-neutral parameter. No formula for the antipode on a general linear center is required on this side of the calculation.

The incidence consists of flags
$$
  0=E_0\subset E_1\subset\cdots\subset E_s=V,\qquad
             xE_j\subset E_{j-1},\quad
             \dim E_j=\sum_{i\le j}c_i .
$$
On each flag chart the strict triangular entries are free, so the incidence is reduced. Since $E_j\subseteq\ker x^j$, the ranks are bounded by those for columns $c$. A matrix with those exact ranks exists by the chain model. For each such matrix the only possibility is $E_j=\ker x^j$, and these kernels do give a flag with the required containments. Over a base with fixed top matrix the inclusion in the constant kernel of the same rank gives equality by the invertible minor at the closed point, including over the dual numbers. With $x$ varying on the top, the formula is regular, by solving for the kernel on charts of fixed nonzero maximal minors. Thus the top flags have zero vertical tangent. If $n=0$ all rings in question are just scalars, with the empty flag.

The [type A closure and lower estimates](linear.md#a4-the-two-comparisons-of-support) now give (PB) exactly as in PB2. To separate the dependencies, use only [A2](linear.md#a2-the-nilpotent-orbits-on-the-slice) for the closure, [the general linear count](order.md#l4-all-mixed-rows-and-the-general-linear-algebra) with the Euler and trace argument of L5 for the dimension, and strict dimension drop. For the last point each nontrivial elementary row move of A2 increases the sum of column squares. Indeed at lengths $a\ge b+2$ it takes one box from column $a$ to the weakly longer column $b+1$, increasing that sum by at least two. The orbit dimension is $n^2-\sum_i c_i^2$, by using the $\min(k,l)$ free coefficients in a map from a length-$k$ chain to a length-$l$ chain as in [L2](order.md#l2-column-dimensions-with-the-papers-normalization).

For the complex group regarded as real use the product flag. The two projection conditions, power tests and inverse kernel flags hold in both variables. The quotient of (PB2) has the prescribed **joint** central character. The product lower estimate [A4](linear.md#a4-the-two-comparisons-of-support) applies to this ideal itself. A strict drop in either component reduces the total dimension, and the product fibre over the top still has just one reduced point. This proves both assertions in the two-variable convention. For the real and quaternionic general linear groups and both unitary groups the single calculation suffices by [A1](linear.md#a1-the-four-matrix-pairs). A scalar cover changes the compact action and leaves the Lie ideal unchanged. In particular this argument makes no assumption about existence of a signed slice of a given shape.

The targets for [#539](https://github.com/jiajunma/unipotentrepn/issues/539) and [#542](https://github.com/jiajunma/unipotentrepn/issues/542) in `BMSZ.AC.ParabolicCore` are `add_bad_pair`, `mixed_top_reduced`, `kernel_flag` and `type_a_top_reduced`. For the first line of (PB) alone the proof may stop at (PJ5) plus the lower estimate and dimension drop, omitting every use of the vertical tangent. The second line is needed for the top fibre calculation. These are statements about the actual quotient and word filtration, independent of any choice of a good filtration on a representation.
