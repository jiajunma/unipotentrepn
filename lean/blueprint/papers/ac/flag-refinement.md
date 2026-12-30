# Changing the flag while keeping the same simple

[AC companion](README.md) · [#650](https://github.com/jiajunma/unipotentrepn/issues/650) · [#627](https://github.com/jiajunma/unipotentrepn/issues/627) · [#649](https://github.com/jiajunma/unipotentrepn/issues/649) · [Filtered lift](flag-lift.md) · [Counting v4 2.20 and §9](https://arxiv.org/abs/2205.05266v4)

We need two changes of a mixed isotropic flag. One forgets the cut between two consecutive bad blocks. The other keeps a prefix and puts all the remaining blocks into a single residual algebra. We give the arguments for the actual operator image on each fibre.

## FR1. There is no error ideal on the boundary

In [FL2](flag-lift.md#fl2-the-map-at-the-top) let $D$ be the image algebra with its **quotient word filtration**. Put $B_\lambda=U/I_\lambda$ for the greatest stable quotient. Use the full flag family with all components, arbitrary order of the bad insertions, and the good greatest quotient on the residual space. The same argument applies to the linear flag with scalar blocks. Then the map
$$
                               D\longrightarrow B_\lambda
$$
is an isomorphism.

Indeed the map is a filtered surjection, strict by the two quotient filtrations. By FL2 and [PB2–PB3](mixed-pbw.md#pb2-one-flag-for-each-added-bad-pair) both graded rings have the same support, and at all top primes the map is an isomorphism since both rings are the reduced local ring there. Let $J$ be its kernel with the subspace filtration. Its graded module is a submodule of $\operatorname{gr}D$, finite over the ambient polynomial ring, with support on the strict boundary. If $J\ne0$, take a finite list $w_1,\ldots,w_a$ generating it as a **right** ideal. This is possible by Noetherianity of $\operatorname{gr}D$. The map
$$
      U/\operatorname{Ann}_{\rm left} J\longrightarrow J^a,\qquad
                            u\longmapsto (u w_i)_i
$$
is injective and raises order by at most the largest order of these generators. Thus the image of words through order $n$ has dimension $O((n+1)^d)$ for $d$ the dimension of that boundary support, by [P6](annihilator.md#p6-growth-for-a-module-of-the-pair). But the left annihilator is a proper ideal over the same invariant central evaluation. Its word growth has lower exponent at least the dimension of the top by [N1](detection.md#n1-the-two-estimates), or the transpose bound of [A4](linear.md#a4-the-two-comparisons-of-support) for a linear flag. Strict dimension drop gives a contradiction.

In particular all these image algebras have the same filtration as their respective greatest quotients. One may retain the invariant convention at an orthogonal end even when the compact group is smaller. For a specified component in [FC2](flag-center.md#fc2-evaluation-on-a-flag-component) project by the central idempotent of FC1. The full-group calculation first made the map an isomorphism before any projection. This argument concerns the image algebra, without requiring that all global operators be words.

## FR2. Coarse and fine operator maps

Write $p:X\to Y$ for one of the two flag changes, from the fine space to the coarse one. On a chart of $Y$ use a frame $e(y)$. The fibre $X_0$ is either an ordinary Grassmannian for the merged block or an isotropic flag space in the residual quotient. The two operator algebras there have the forms
$$
 \begin{aligned}
   \mathcal A_Y &= D_Y\otimes B_1\otimes D_0,\\
   \mathcal A_X &= D_Y\otimes B_1\otimes \mathcal A_0 ,
 \end{aligned}
 \tag{FR1}
$$
where $B_1$ retains untouched coefficients and $D_0$ is the image of the enveloping algebra on $X_0$ with operator algebra $\mathcal A_0$. These formulas identify the coarse action on the fine space by the map of (FL3) on the last factor. In the second line the chart is a product, with the last factor still allowed its own finite chart cover.

For verification take a Levi frame $v(z)$ for the fibre. The product frame $e(y)v(z)$ transports an ambient infinitesimal change first to $v_Y$ and the outer compensator of (FL1). The radical of the coarse parabolic acts trivially on the fibre and is still in the radical of the refined parabolic. Split the Levi part of the compensator by the inner frame. This gives the fibre derivative and its own compensator, with the coefficients on the left. The scalar traces add because the coarse radical is an invariant subspace in the refined radical with quotient the inner one. Equivalently use the two applications of the first-order frame identity preceding (FL2). On an overlap an outer parabolic change acts on the fibre by its Levi action. Its logarithmic derivative in (FL2) is represented on the fibre by just the inner operator of (FL1) plus the outer scalar term. This proves (FR1), intertwining the global Lie letters and the compact action, including on sheets.

On the coarse flag use the greatest quotient on the merged or residual factor by FR1. Its top incidence has one flag over the ambient top and the required reducedness. For the cut, refine the linear transformation by its kernel flag as in [LA2–LA3](levi.md#la2-a-linear-flag-with-a-specified-list-of-dimensions), using decreasing order for the two linear heights. A rank drop would give a projective line of refinements, impossible at a unique fine flag. For a prefix the middle top is forced at each insertion by [I2](insertion.md#i2-complex-bounds-and-attainment). Conversely every coarse top has such refinements, using the mixed incidence for the omitted suffix. These statements give the same complex image and the regular inverse on the top by forgetting part of the fine flag. Reducedness follows from the chart rings with the actual Levi equations, then [HF6](frame-filtration.md#hf6-what-one-flag-gives) for the image algebra, just as in FL2. The scalar on the invariant center is unchanged by (FR1), or by the two ordered projections of [PB1](mixed-pbw.md#pb1-the-central-scalar-on-a-parabolic-quotient). Thus FL3 and FL5 apply on $Y$. In fact the two global image algebras agree since on each chart the last-factor map in (FR1) is injective on the family of all fibre charts. This checks also the case of an entirely bad even orthogonal suffix when its two components are needed in the coefficient algebra.

## FR3. Equality of position supports

Let $M$ be a simple pair module for the greatest quotient. Denote by $\mathcal S_X$ and $\mathcal S_Y$ the two unique simple equivariant flag quotients of [FL5](flag-lift.md#fl5-recovering-the-original-simple). We claim equality on the spaces of **position** variables,
$$
             p(\operatorname{Supp}_X \mathcal S_X)
                  =\operatorname{Supp}_Y \mathcal S_Y .
 \tag{FR2}
$$
The projection of a closed position support is closed by projectivity of the fibre, or the homogeneous elimination of [G2](eigenflags.md#g2-the-family-before-any-rank-cutoff).

First the global generators $M=\Gamma(X,\mathcal S_X)$ give a nonzero map
$$
             \mathcal L_Y(M)\longrightarrow p_*\mathcal S_X
$$
using (FR1) on sections over inverse images of charts. This direct image commutes with base localization by the finite kernel diagram on the fibre charts. Its displayed image is coherent since the source is. That image has a simple equivariant quotient, necessarily $\mathcal S_Y$. Thus the right side of (FR2) is contained in the left.

For the other inclusion, on the product charts extend $\mathcal S_Y$ by the balanced tensor over the first algebra of (FR1) with the second. This construction glues by the indicated transitions. Its position support lies above the right side of (FR2). It is generated by the original global $M$, hence a quotient of $\mathcal L_X(M)$. It is nonzero. Indeed take a top prime where the graded module of $\mathcal S_Y$ is nonzero by FL5. Its corresponding fine flag is unique. At that prime the two graded operator algebras agree with the same local ring of the ambient top by FL2 and FR2. To make the comparison in a single pair of charts choose the coarse chart through the point and a standard fibre chart through the unique refinement. The map on the two graded rings over the ambient polynomial algebra is necessarily the identity under these identifications. Apply the argument of [FL3](flag-lift.md#fl3-a-filtered-tensor-at-a-top-point) to the two chart algebras and $\mathcal S_Y$. The proof with the two free covers and the relation module only needs Noetherian graded rings, strict presentations and the local ring identification, all of which hold on the charts of (FR1). The tensor has nonzero graded module there. A simple equivariant quotient is now $\mathcal S_X$ by uniqueness. This proves (FR2).

In particular the dense full orbit on the left projects onto the dense full orbit on the right. The image of a dense set under a continuous map is dense in the image and the image of one orbit is one orbit. In the uses here the finite orbit charts on the base are given by [FO1–FO2](flag-orbits.md#fo1-three-pieces-of-the-last-plane). This argument is independent of whether the direct image is a simple module on the base.

## FR4. A nonzero section on the fibre

More generally let $p:X\to Y$ be a projection to an earlier position flag with the product description (FR1), and let a simple equivariant $\mathcal S$ on $X$ have nonzero global generators. Over a base open meeting the projected position support just on its dense orbit, take the base normal kernel and evaluate at a base point $y$ of that orbit. This gives an equivariantly simple module $\mathcal T$ on $X_0$ for the stabilizer, with untouched coefficients $B_1$ in (FR1). Its position support is the fibre of the original support there. The dense orbit in it is the corresponding refined flag orbit under the stabilizer. Indeed the product transport of [DL3](differential.md#dl3-fibre-over-a-transitive-orbit) works chart by chart on the fibre. For changes of the base transporter use the stabilizer action on the **whole fibre**. The proof by transporting invariant submodules and taking all normal derivatives works on overlapping charts and contracts on the base as in FO2. The normal derivative expansion and faithful transport detect exactly where the module is nonzero. On the dense base orbit, the part of a full orbit over $y$ is a single stabilizer orbit. It is dense in the fibre of the support by the local product transport.

We need the stronger conclusion
$$
                       \Gamma(X_0,\mathcal T)\ne0 .
 \tag{FR3}
$$
Take a global section whose restriction to a base product chart is nonzero, using generation. In that chart take its largest base normal order, finite by the finite fibre cover and local nilpotence of the base normal equations. Multiply by a product of that many base normal variables giving a nonzero section in the base normal kernel. Such a product exists by [DL2](differential.md#dl2-normal-derivatives) and remains a section on the entire restricted product. Now work on a transitive base chart, making the transporter changes including on $X_0$. On the base normal kernel this gives ordinary sections with coefficients in $\mathcal T$ by the transported isomorphism (DL5). Taking global sections in the fibre commutes with tensoring the base coordinate ring over the field, by the finite kernel diagram. The nonzero section remains nonzero on some such chart, using the faithful root extensions when needed. This proves (FR3). No ordinary fibre of a delta module before taking the normal kernel was used.

These sections form a finite module over $B_1\otimes D_0$. For the filtration needed to apply [FL4](flag-lift.md#fl4-global-sections-see-exactly-the-top), use the following elementary construction without any strictness assumption on evaluation.

Every finitely generated module with compatible localizations for the fibre algebras is generated by a coherent module of functions. On standard projective charts take finitely many local algebra generators. Extend each chosen generator with a projective twist by clearing denominators and overlap differences as in FL4. This uses only localization of the module of functions. The sum of the image modules of the corresponding finite number of line shifts generates and is coherent over chart functions. From it use the order filtration on the algebra. This gives finite levels, compatible on overlaps and good in each chart. Thus the finiteness argument of FL4 applies, since on the product with the untouched coefficient symbols the incidence is still projective over the affine symbol base. The action of the stabilizer on the sections is algebraic by the transport and the kernel diagram of FL4. This last argument can use the full section space before choosing a filtration.

After dividing by the normal determinant of the base orbit the differential on the fibre is the residual operator in (FR1) plus the scalar half traces of the outer steps. For a prefix of scalar bad blocks use (FO2) on the prefix, with the entire remaining algebra acting on the sections. In particular [PH3](triangular-detection.md#ph3-detection-for-a-relative-module) detects their relative mixed top. At a merged linear cut the two inner scalar traces differ from the total ones by the **same** outer trace on the two subquotients. This distinction determines which determinant characters have to be removed before applying a rectangular rank test.

For [#650](https://github.com/jiajunma/unipotentrepn/issues/650) use `BMSZ.AC.FlagLift.coarse_lift`, `project_support` and `fibre_sections`. The projective argument in FR4 only needs finiteness of the graded sections, not the equality over the top in FL4.
