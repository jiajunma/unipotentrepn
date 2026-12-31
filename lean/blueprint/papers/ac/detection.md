# The central lower bound and the nonzero cycle in 10.8

[AC companion](README.md) · [#386](https://github.com/jiajunma/unipotentrepn/issues/386) · [#316](https://github.com/jiajunma/unipotentrepn/issues/316) · [JAMS 10.8–10.9](https://doi.org/10.1090/jams/1082) · [Project growth estimates](../../../CombUnipotent/Theory/MixedBoundGeometryEstimates.lean)

**The short route.** Given the upper orbit bound in Lemma 10.8, one needs only a **dimension lower bound** at the specified infinitesimal character. We prove this using [Z1–Z4](trace.md), [Q1–Q4](shift.md), [U1–U4](euler.md) and [L1–L5](order.md). The second half of the proof is growth and additivity on the actual pair. No identification of the variety of the maximal ideal or classification of primitive ideals is required in this direction.

## N1. The two estimates

Write $U_j$ for PBW order at most $j$ and $H_J(j)=\dim\operatorname{im}(U_j\to U/J)$. In [the project convention](../../../CombUnipotent/Theory/MixedBoundGrowthSteps.lean) `Growth J a` bounds the images of powers of **every** finite-dimensional subspace containing $1$ by $C(j+1)^a$. This is equivalent to the bound for $H_J$ alone. Use $U_1$ for necessity and include a given finite test in $U_c$ to replace $j$ by $cj$ for sufficiency. See [`growth_iff`](../../../CombUnipotent/Theory/MixedBoundFilteredGrowth.lean).

**Lower estimate.** Let $\lambda$ be the half-neutral parameter of an allowed ordinary or metaplectic dual partition and $\mathcal O$ the prescribed full BV shape. For **any** proper ideal $J$ containing the kernel of the corresponding invariant character,
$$
 \dim V(\operatorname{gr}J)\ge b:=\dim\mathcal O,\qquad
 H_J(j)\ge c(j+1)^b
 \tag{N1}
$$
for a positive constant $c$. To see this even if $J$ is not stable, take its stable core
$$
 J^{\rm st}=\bigcap_{g\in G}\operatorname{Ad}(g)J .
$$
There are at most two distinct ideals in this intersection. The path argument of [P2](annihilator.md#p2-the-actual-special-fibre) applies to every two-sided ideal, and the generations in U1 identify the connected subgroup. A finite intersection gives the union of the PBW varieties, by the leading product proof of [P7](annihilator.md#p7-passage-to-a-full-pair-and-to-extensions). Hence the dimension is unchanged. The core is proper and still contains the given invariant kernel. Apply [L5](order.md#l5-conclusion-and-numerical-checks) to this core. Independent linear coordinates on a component of dimension at least $b$ have linearly independent monomials in the associated graded quotient. There are $\binom{j+b}{b}$ of degree at most $j$, giving the growth inequality by telescoping. One can choose the independent coordinates by taking a maximal independent subset of a finite list of affine coordinate generators of the function field.

In particular for any chosen full central extension and its maximal ideal `P.left`, `Growth P.left a` implies $b\le a$. In [`MixedBound.dimension`](../../../CombUnipotent/Theory/MixedBoundGeometryRanks.lean) the target integer is **twice** $b$ by [L2](order.md#l2-column-dimensions-with-the-papers-normalization). Thus this gives exactly the required inequality $\text{dimension}\le 2a$ in `Lower`. The sign of a possible Pfaffian value is immaterial here.

**Upper estimate.** Let $M\ne0$ have a good filtration on the classical compact-finite module, and suppose the invariant center acts by the indicated scalars. Put $J=\operatorname{Ann}_U M$. Its graded support $S(M)$ is nonempty and nilpotent by [B1–B2](cycles.md#b2-good-filtrations-and-the-symbol-module). Choose $x$ on a compact-complex orbit of largest dimension in that support. Write $a=\dim Gx$. By [P3](annihilator.md#p3-dimensions-and-the-maximal-stratum), $a=2\dim S(M)$. The word-count proof of [P6](annihilator.md#p6-growth-for-a-module-of-the-pair) gives
$$
 H_J(j)\le C(j+1)^a .
$$
This is `Upper` on that same point. If $y$ lists the columns of $x$, the project integer for $y$ is $2a$. This proof of the upper estimate uses no a priori column bound. The Noetherian requirement in `Estimates` holds by PBW and leading generator reduction.

**Actual smooth input.** On the actual Fréchet action use [V1–V2](passage.md) for the density of the compact-finite subspace, the derivative and the algebraic compact action. All derived operators are continuous. For the formulation using [specified paths](../../../CombUnipotent/Analysis/IntegralTenDirections.lean), the scalar derivative along each generating one-parameter group is unique by the separating dual. At any other point of the path apply the same formula after translation. The given operator is continuous by the uniform boundedness argument of [C8](compact.md#c8-analytic-and-covering-details) applied to its difference quotients. Iterating along products gives the ordinary differentiated action. Thus the annihilator on compact-finite vectors equals the annihilator on the whole space. The stages in [`Layers.Good`](../../../CombUnipotent/Analysis/IntegralGradedGood.lean) have union exactly these vectors, since every stage is finite and compact-stable and exhaustivity gives the reverse inclusion. Starting at the zero space just shifts the filtration index. The section quotient there is the direct sum of successive quotients, by lifting finitely many components. Its differential is the same on matrix directions by uniqueness, and the redundant-variable comparison of B1 identifies its support points with [`Weak.matrices`](../../../CombUnipotent/Analysis/IntegralCycleFamilyParabolicSupport.lean). This checks both estimates for the actual matrix PBW and path presentations. For a new abstract registration the comparisons with those presentations must be supplied.

## N2. Detecting any nonzero bounded module

Suppose now that $S(M)\subseteq\overline{\mathcal O}\cap\mathfrak p$. This follows from the annihilator upper bound of 10.8 by taking symbols. Then with the previous choice of $x$ we have
$$
 b\le a\le b .
$$
The first inequality follows by comparing the growth bounds for the **same** $J$, and the second by the orbit dimension bound. Strict boundary drop in P3 forces $x\in\mathcal O$. If only the power rank inequalities are known, use the project proof [`exact_shape`](../../../CombUnipotent/Theory/MixedBoundGeometryRanks.lean) instead. It uses the actual parity restrictions on the ranks, so requires no assertion about the closure order beyond these inequalities.

By [B4–B5](cycles.md#b5-length-and-detection) the orbit of $x$ has strictly positive weak coefficient and its full class is nonzero. In the setting of the marked assignment, [`marked_nonzero`](../../../CombUnipotent/Theory/MixedBoundSupportVisible.lean) reads precisely this conclusion from the support of every good filtration. The existence of a marked realization is only needed for that reading. The cycle of an arbitrary bounded module is defined before imposing any admissibility of its fibres.

This implication does not require irreducibility. It also works if a common power of the invariant central kernel acts by zero on a finite-length module. Apply the scalar version to a nonzero simple factor, on which the kernel acts by zero since its powers eventually vanish. Use exactness and nonnegativity on the graded factors. In particular $\mathcal O=0$ and $\mathfrak g=0$ require no exception.

## N3. A strict growth argument with a finite group of components

Here is an elementary version convenient for the full orthogonal group. For the proof of Theorem 2.1 the shorter route in [chapter 41, (NR8a)](../../src/chapters/written_rankclosure.tex) uses the [verified prime-ideal growth drop](../../../CombUnipotent/Theory/MixedBoundGrowthDrop.lean) on ordinary prime ideals above the annihilator and [the power lemma](../../../CombUnipotent/Theory/MixedBoundPower.lean). It requires no choice of a simple constituent on restriction. The following proof handles the stable core at once.

Assume a right Noetherian algebra $R$ has a group of automorphisms acting through finitely many permutations on ideals, and products of nonzero **stable** ideals are nonzero. Then every nonzero stable ideal $I$ contains an element $c$ with $\ker(c:R\to R)=0$, using left multiplication.

* First $R$ has no nonzero nilpotent two-sided ideal. The sum of its finitely many translates would be stable and nilpotent. In a product of sufficiently many factors one ideal occurs at least as many times as its nilpotence index, and the intervening factors are absorbed by two-sidedness. Thus $aRa\ne0$ for $a\ne0$.
* Every nonzero right ideal $L$ contains $b\ne0$ with $bR\cap\ker b=0$. Choose $a\in L$ nonzero with maximal right annihilator among nonzero elements of $L$, by the ascending chain condition. Choose $r$ with $ara\ne0$. Since $ara\in L$ and $\ker a\subseteq\ker(ara)$, they have equal right annihilators. For $b=ar$, $b^2x=0$ therefore implies $arx=0$, as required.
* Start with $K=R$. As long as $K\ne0$, $KI\ne0$ since the left annihilator of $I$ is stable and zero. Choose $b$ as above in the right ideal $KI$ and replace $K$ by $K\cap\ker b$. The successive nonzero right ideals $bR$ are in direct sum. In a finite relation all terms after the first belong to the first kernel, so its first term vanishes, and continue. The ascending chain condition forces termination with $K=0$. The sum $c$ of the selected $b$ lies in $I$ and $cx=0$ implies each $bx=0$ by directness. Thus $x=0$.

For a word filtration on $R$ write $H_R(j)$ for its cumulative dimension. If $c$ has order at most $l$, $l\ge1$, left multiplication injects the order-$j$ space into $I$ at order $j+l$. Hence
$$
 H_{R/I}(j+l)\le H_R(j+l)-H_R(j).
$$
In particular $H_R(j)\le C(j+1)^b$ and $H_{R/I}(j)\ge c_0(j+1)^b$ with $c_0>0$ cannot both hold. Sum for $j=0,l,\ldots,(m-1)l$. The last half of the left-hand terms give growth at least a constant times $m^{b+1}$, while the right side telescopes to $O((m+1)^b)$. This works also for $b=0$.

## N4. Maximal ideal annihilation

Now assume irreducibility as in JAMS 10.8, either for the pair or topologically for the smooth representation. Let $J$ be its annihilator, $J^{\rm st}$ the stable core, and $I_\lambda$ the greatest proper stable ideal from Z1. We have $J^{\rm st}\subseteq I_\lambda$. Set $R=U/J^{\rm st}$. It is right Noetherian and has the required finite action on ideals by N1.

To check the stable product condition, a stable ideal of $U$ not contained in $J^{\rm st}$ acts nontrivially, since containment in $J$ would imply containment in the core. Its image span on the module is stable for the pair by covariance, so is the entire module under pair irreducibility. For topological irreducibility take instead the span on the smooth space. Its closure is nonzero and invariant under the real action by differentiated covariance and stability under **all** complex isometries. It is therefore dense. A nonzero continuous operator cannot kill a dense subspace. In either case a second stable ideal acting nontrivially cannot kill the first image. This verifies the product condition without asserting that restriction to the Lie algebra preserves irreducibility.

The bound $H_R(j)\le C'(j+1)^b$ follows from N1–N2 by embedding into the direct sum of the at most two conjugate quotients $U/J$ with their original word filtrations. If $I_\lambda/J^{\rm st}$ were nonzero, apply N3 to it. The lower bound on $U/I_\lambda$ is exactly (N1), a contradiction. Thus
$$
 J^{\rm st}=I_\lambda,\qquad I_\lambda M=0.
$$
For a good-parity parameter of positive even orthogonal rank, the odd dual rows occur in an even number of rows, at least two. Therefore at least one Cartan entry is zero. The last sign change preserves the central character, by ordering the zero last and using the Borel transporter in Z4. In all other good cases the group already acts trivially on the center, including zero rank. In the good cases the greatest full-center ideal of Z1 is thus stable and equals $I_\lambda$. Indeed it is contained in the latter by stability, and is maximal among all proper ideals since it contains the full kernel. Consequently $J=I_\lambda$ in those cases. The inclusion alone is the required assertion in the mixed situation.

Together N2 and N4 prove Lemma **10.8** and the good and mixed implications with the actual growth convention. The ingredients are the central input of that lemma and the upper bound. Neither is being inferred from the conclusion about $M$.

## N5. Application to a projection

Suppose $X\twoheadrightarrow Y$ is the actual quotient of finite-length compact-finite modules, $X$ is bounded by $\mathcal O$, and the relevant scalar central action holds on $X$ or its simple kernel factors. It is enough for each such factor to have its own parameter with the **same** BV shape. If their weak top cycles agree, [B6](cycles.md#b6-independence-and-exact-sequences-for-pair-modules) makes the kernel's weak top cycle zero. A nonzero kernel would have a nonzero simple factor. Its inherited symbol support is bounded, hence N2 gives a strictly positive coefficient. The sum of the coefficients on the other factors is nonnegative. This is a contradiction. On a closed smooth kernel its compact-finite vectors are dense by V1, so zero compact-finite kernel also means zero smooth kernel. A bijective continuous linear map between Fréchet spaces has continuous inverse by the open mapping theorem. Alternatively the projections in the paper have the quotient topology already.

In applying this test to the projection of 10.9, the comparisons in [E6](equality.md) and [H5](histories.md#h5-integral-and-full-histories) give the cycle premise in their ranges. The central action must be established on the **source of the projection**, since a scalar action on the quotient alone gives no information on the kernel. This is the role of the oscillator comparison in [#173](https://github.com/jiajunma/unipotentrepn/issues/173). The claim that the image is the simple head is another assertion in [#316](https://github.com/jiajunma/unipotentrepn/issues/316).

For [#386](https://github.com/jiajunma/unipotentrepn/issues/386) the proposed targets are `BMSZ.Theory.CentralTrace.dimension_lower`, `mixed_lower` and `lemma_10_8`. In the existing project route use the [support conclusion](../../../CombUnipotent/Theory/MixedBoundSupportOpen.lean) and the [tower criterion](../../../CombUnipotent/Howe/ProjectionDetection.lean) with the two estimates proved above. A direct proof can instead use N3–N5. Do not change the status of the general maximal-ideal orbit identities in [#222](https://github.com/jiajunma/unipotentrepn/issues/222) or [#223](https://github.com/jiajunma/unipotentrepn/issues/223) on the strength of (N1) alone.
