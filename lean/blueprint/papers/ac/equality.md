# From the normalized sections to the three equal cycles

[AC companion](README.md) · [#3](https://github.com/jiajunma/unipotentrepn/issues/3) · [#16](https://github.com/jiajunma/unipotentrepn/issues/16) · [#17](https://github.com/jiajunma/unipotentrepn/issues/17) · [JAMS 7.11–7.12 and 10.1–10.6](https://doi.org/10.1090/jams/1082) · [A03 and A04](../../../../papers/BMSZ_estimates.tex)

**Theorem 10.2.** Let $\mathcal O$ be good for the descent from $s$ to $s'$ in Definition 10.1, $\mathcal O'$ its descent, and $\pi'$ an $\mathcal O'$-bounded Casselman–Wallach representation of $G_{s'}$. Assume Definition 6.5 for some $\mu>-\kappa-1$, using $\kappa$ of [T3](doubling.md#t3-dimensions-and-the-second-descent). The integral, full smooth and full algebraic lifts to $s$ are $\mathcal O$-bounded, and their associated cycles all equal
$$
 \vartheta^{s,\mathcal O}_{s',\mathcal O'}
      \left(\operatorname{AC}_{\mathcal O'}(\pi')\right).
$$
This is equality in the complex group (4.9) with its cone of actual classes. It does not require that $\pi'$ be simple, unitary or have a cycle made of admissible lines. The proof below uses the existing project proofs of the analytic comparison of §7. We indicate precisely which of their conclusions enter. No representation classification or assertion of irreducibility of a theta lift enters the argument.

## E1. The input pair, the two covers and the simultaneous tests

Keep $W,V,N,n,p,q,d$ as in [T1–T3](doubling.md). For $N\le1$ apply [T7](doubling.md#t7-sizes-below-the-doubling-range), so assume $N\ge2$. The boundedness premise of Definition 6.5 is on a paired representation. It gives a smooth contragredient $\sigma'$ with invariant nondegenerate continuous pairing $B$ and the estimate
$$
 |B(\pi'(g)v,w)|\le p_0(v)q_0(w)\Phi(g)
$$
on **all** vectors in the two smooth spaces. Here $p_0,q_0$ are continuous seminorms and $\Phi$ is bounded by a radial polynomial times $\Psi_{s'}^\mu\Xi_{s'}$. Use this given pair in [`Contragredient`](../../../CombUnipotent/Analysis/NativeCategory.lean) and this very estimate in [`Bounded`](../../../CombUnipotent/Analysis/QuotientDualBound.lean). There is no need to construct a globalization of the dual of a separately specified algebraic module.

For $s'$ of type $M$ split $\pi'$ by $(1\pm z)/2$ for the deck element $z$. These are continuous equivariant projections giving a finite direct sum of closed summands. The dual splits the same way. Cross pairings vanish by invariance, the restricted pairings are nondegenerate and the same estimate restricts. The finite-length and orbit bounds descend by subquotients. The oscillator acts by $-1$ there. On the nongenuine summand every tensor lies in the compact differences, and in the smooth differences as well. Thus all three lifts vanish on it, as does the prediction by [T2](doubling.md#t2-the-bottom-rule-and-the-two-possible-kernels). This holds also when the whole matching summand is zero. Work with the genuine summand henceforth. On linear sources this reduction is unnecessary.

The finite index set of tests depends on the **intermediate type** and $N$ alone. Let $\pi'_i$ be the source of the first lift for a test $i$, and $\lambda_i$ the character applied on the **outside** of its second integral lift in 7.12. The number of normalized induced terms on the other side is $r$.

| Intermediate type | Intermediate signatures | $(\pi'_i,\lambda_i)$ | $r$ |
|---|---|---|---:|
| $B,D$ | all of size $N$ | $(\pi',1)$ | $2$ |
| $C,M$ | the balanced signature twice | $(\pi',1)$ and $(\pi'\otimes\det,\det)$ | $1$ |
| $D^*$ | the balanced signature | $(\pi',1)$ | $1$ |
| $C^*$ | all of size $N$, each coordinate even | $(\pi',1)$ | $1$ |

The source determinant and the outer determinant act on **different** spaces. On the block sum the determinant is their product, even with the sign reversal of the first form, by determinant of a block diagonal matrix. This is [the restriction calculation](../../../CombUnipotent/Analysis/IntegralCycleFamilyTwist.lean). The two twists of the input pair use a character and its inverse, keeping the bound since its modulus is one. Use the untwisted second integral for the chain of strong inequalities. Apply $\lambda_i$ only for comparison of weak cycles since twisting preserves ranks.

## E2. Corrected analytic estimates

Write $m=n+2\kappa$ for the doubled target dimension. Use [the constants of (6.4)](../../../CombUnipotent/Analysis/Parameters.lean), with $\nu=\nu_s$ and $\nu'=\nu_{s'}$. Write $\delta_{\rm est}=2$ over the real groups and $4$ in quaternionic type, and put
$$
 D=\mu+N-\nu',\qquad E=n+m-2\nu,\qquad
 L(D)=\max(\delta_{\rm est}-D,0).
$$
The symbol $E$ on this page is a real number in the estimate. The intermediate signatures of a fixed size have the same constants. The table follows by substitution with $n+\kappa=N-1,N+1,N$ in the three respective families.

| Intermediate type | $(\nu,\nu')$ | $D$ | $E$ | Test |
|---|---|---|---:|---|
| $B,D$ | $(N-2,n)$ | $\mu+\kappa+1$ | $2$ | $D>0$ |
| $C,M$ | $(N,n-2)$ | $\mu+\kappa+1$ | $2$ | $D>0$ |
| $D^*$ | $(N-3,n-1)$ | $\mu+\kappa+1$ | $6$ | $D>0$ |
| $C^*$ | $(N-1,n-3)$ | $\mu+\kappa+3$ | $2$ | $D>2$ |

Hence $D>0$ and $E>L(D)$ in every row. For the smaller $C^*$ row of size $N-2$ the same $n,m$ give $D-2>0$ and $E+4=6$, also when $N=2$. These are [the split margins](../../../CombUnipotent/Analysis/ActualMarginsSplit.lean). In particular they imply $D+E>\delta_{\rm est}$ when both orders of integration are used.

By [the proved corrected Proposition 6.12](../../../CombUnipotent/Analysis/NativeFirstLift.lean), each first matrix integral exists. Its radical quotient comes with a contragredient pairing, an actual projection from the full lift and a bound of exponent
$$
 n-\nu-L(D).
$$
Thus its margin in the **second** integral is $n-\nu-L(D)+m-\nu=E-L(D)>0$. This proves the ordinary convergence required before (10.4), with the actual quotient pairing, by Definition 6.9. We have not increased this threshold to overconvergence. For example in the $B$ row $0<D<1$ gives $E-L(D)=D$, insufficient for the extra unit of that test. The full smooth lifts of the smaller $C^*$ terms in 7.12(d) exist for all the sources here by [smooth closure](../../../CombUnipotent/Analysis/NativeClosure.lean).

## E3. The analytic result used from the project

Use the [prescribed-block theorem `RallisRange.theorem_7_12_all`](../../../CombUnipotent/Analysis/NativeRallisAllBlocks.lean), or its [fixed-system form](../../../CombUnipotent/Analysis/NativeRallisFixedNative.lean). This result of the project is used at its representation-theoretic level, before taking **any** cycles. Here is the specialization.

1. Set $s''=(\star',p'+\kappa,q'+\kappa)$ and take the ambient orthogonal sum of the sign-reversed $s'$ and $s''$. Its balanced signature is $(n+\kappa,n+\kappa)$, with type $D$ if $\star'=B$ and type $\star'$ otherwise. The sign reversal negates the form and $L$ on the first summand as in (6.1). The residual split space has signature $(\kappa,\kappa)$, with even $\kappa$ in quaternionic type. These are the required assumptions of [`Block.System.from_sum`](../../../CombUnipotent/Analysis/IntegralFockBlockSystem.lean), giving the two commuting block embeddings on the prescribed covers. The five conditions after size in [`Split`](../../../CombUnipotent/Analysis/ActualMarginsSplit.lean) are the two dual kinds, the two signature increments and $n+\kappa$ as in E2. This holds for every occurring intermediate signature. T3 proves $\kappa>0$ here, though the analytic result also accommodates zero.
2. Apply the theorem with the system just chosen, the paired Fréchet spaces in E1, the matching deck character, the original seminorm estimate and $\mu>-\kappa-1$. The required topological properties are precisely completeness, separation, metrizability and local convexity of the smooth Fréchet spaces. If compact Hilbert norms are needed inside the proof, [`smooth_pair`](../../../CombUnipotent/Analysis/NativeRallisSourceSmooth.lean) constructs them for this very contragredient. No invariant positive form on $\pi'$ is assumed.
3. The [auxiliary partition](../../../CombUnipotent/Analysis/NativeRallisFixed.lean) returned in the statement is only known to have sum $N$. Its [case index](../../../CombUnipotent/Analysis/IntegralTenth.lean) is a pair of a signature and a Boolean. Substituting that sum gives exactly E1. This reindexes by the identity on such pairs. The number of [scalar factors](../../../CombUnipotent/Analysis/OpenCellRallisFactors.lean) is $r$. The [fixed family](../../../CombUnipotent/Analysis/NativeRallisFixedFamily.lean) has precisely the original embeddings. Its [two characters](../../../CombUnipotent/Analysis/IntegralCycleFamilyWeakDiagrams.lean) are the determinant choices of E1. Only the **actions and maps** in this theorem are used. The orbits for the proof below are the given $\mathcal O,\mathcal O'$ and the actual $\mathcal O''$ of T3. Replacing them by the auxiliary partition and its orbit assignments would not be justified.
4. Each intermediate space can be identified with the chosen one of its signature by the basis construction of [C1](compact.md#c1-the-actual-groups). On the compact square-root cover keep the same root under conjugation. Extend over polar factors by the covering identification of C8. On the oscillator use the unique normalized extension in [V3](passage.md#v3-the-polynomial-image-in-the-actual-oscillator). These isometries carry the two moments, the target and source compact actions, and the relations into one another. For integrals, transport the paired vectors and Haar measure. Rescaling Haar only multiplies the form by a nonzero constant. Equivalent oscillator models carry the chosen nondegenerate paired form by using the inverse transpose on the dual, so the radicals agree. In particular when the two tests use the same signature one may take the same oscillator. The displayed analytic conclusion is for **every** simultaneous choice of the two integrals with the specified data.
5. Call the integral lifts at the second step $I_i^{(2),\infty}$, and the normalized sections returned by the theorem $Y_j$, $1\le j\le r$. The [section charts](../../../CombUnipotent/Analysis/NativeRallisBlockCharts.lean) are for the given $\pi'$ and the scalar characters $\chi_{0,j}$ on the linear factor obtained from (7.12). On the diagonal block (7.13) is trivial by [`natural_restriction`](../../../CombUnipotent/Analysis/NativeRallisOpen.lean) for these natural characters. In the metaplectic case the common deck element of the Levi product acts by $(-1)(-1)=1$. The unipotent action is trivial and the [positive normalization](../../../CombUnipotent/Analysis/OpenCellCompactCharacterSmallValues.lean) is the square root of the modulus, also on the reciprocal chart. Therefore [C3](compact.md#c3-compact-finite-normalized-sections) identifies the compact-finite part of each $Y_j$ with the normalized induction used in D5.

With these identifications the project result gives in the first three rows of E1 the [equivariant topological isomorphism](../../../CombUnipotent/Analysis/NativeRallisInduced.lean)
$$
 \bigoplus_i I_i^{(2),\infty}\otimes\lambda_i
 \ \simeq\ \bigoplus_{j=1}^r Y_j .
 \tag{E3}
$$
For $C^*$ the proved conclusion is the [strict comparison](../../../CombUnipotent/Analysis/StarCompactThird.lean)
$$
 0\longrightarrow\bigoplus_i I_i^{(2),\infty}
 \longrightarrow Y_1\longrightarrow J\longrightarrow0,
 \qquad
 \bigoplus_{|b|=N-2}
       \Theta_{\rm sm}^{s''}\!\left(\Theta_{\rm sm}^{b}(\pi')\right)
 \twoheadrightarrow J ,
 \tag{E3*}
$$
where $b$ ranges over the [smaller $C^*$ signatures](../../../CombUnipotent/Analysis/NativeRallisFixedLower.lean). The injection is a closed embedding, the arrows onto the Hausdorff cokernel are open surjections, and the source of the last arrow uses **full smooth** lifts. These precise descriptions matter for passage to compact-finite vectors.

## E4. The smaller quotient has zero top class

Apply [V6](passage.md#v6-the-analytic-projections) to all the arrows in (E3*) and write $J_0$ for the compact-finite part of $J$. The restricted sequence is exact by projecting arbitrary lifts to a finite list of compact types. In particular $J_0$ is a quotient of the compact-finite sections of $Y_1$, hence is of finite length and bounded by $\mathcal O''$ by [9.5](signed.md#d5-the-complete-formula). We will prove
$$
 \operatorname{AC}_{\mathcal O''}(J_0)=0 .
$$

For each $b$ of size $N-2$, the moment in the **last** full lift is $z^* z$ for a map from the final defining space into a space of dimension $N-2$. Every minor of size $N-1$ pulls back to the zero polynomial on that joint space by expansion of minors of a product. These minors therefore annihilate the commutative lift of any source symbol module. By V7 they annihilate the graded full algebraic and smooth outputs for the chosen image filtrations. Here the input to this last lift is itself the smooth full lift through $b$, which is Casselman–Wallach by [#26](https://github.com/jiajunma/unipotentrepn/issues/26). This calculation needs no regularity of the two smaller descents and no special orbit bound on their intermediate module.

Use the direct sum filtration and then the image filtration under the last arrow of (E3*). This proves the same minor test on $\operatorname{gr}J_0$. On the other hand $c_1(\mathcal O'')=p$ by T3 and $m=n+2p=N+p$, so the rank of every top point is $m-p=N$. Some $(N-1)$-minor is a unit there and the localization of the symbol of $J_0$ vanishes. The claim follows by filtration independence. When $N=2$ this uses ordinary entries against a top point of rank two. The proof gives the precise vanishing required for the argument even if the smaller support has several maximal orbits. Compare [the section weight lemma](../../../CombUnipotent/LeviExtension/SmallerSectionWeight.lean) of [#341](https://github.com/jiajunma/unipotentrepn/issues/341).

## E5. Two sums in a single weak cycle group

Return to all rows. For test $i$ let $D_i,L_i$ be the first and second geometric maps. Let $I_i,S_i,A_i$ stand for the full associated cycles of the integral, smooth and algebraic first lifts, in that order. Write $P_i=D_i(\operatorname{AC}_{\mathcal O'}\pi'_i)$. A superscript $(2)$ indicates actual lifts from the first **integral** representation, before the outside twist. All indices use the same final group. By [J6](regular.md#j6-the-two-kernels-of-the-upper-bound), V7 and E2,
$$
 \begin{aligned}
  0&\preceq I_i\preceq S_i\preceq A_i\preceq P_i,\\
  0&\preceq I_i^{(2)}\preceq S_i^{(2)}
         \preceq A_i^{(2)}\preceq L_i I_i\preceq L_i P_i .
 \end{aligned}
 \tag{E5}
$$
The second application is legitimate because the first integral is a bounded Casselman–Wallach representation with the specified dual, and T3 proves the doubled descent is good. Positivity of $L_i$ is exactness in T1. In particular the weaker theorem 8.17 suffices here. [The algebraic equality at small excess](strictness.md) is a separate strengthening.

Let $Y$ denote the signed induction of the source weak cycle. Both computations below take place in the free complex space on the signed top orbits of the single final bound $\mathcal O''$.

* By (E3) or (E3*), V6, additivity of cycles, E4 and the fact that the outside twists preserve ranks,
  $$
    \sum_i\operatorname{wk} I_i^{(2)}
       =\sum_{j=1}^r\operatorname{wk}\operatorname{AC}_{\mathcal O''}(Y_j)
       = rY .
  $$
  The last equality uses D5 on **each** actual Levi extension, with the orbit bound of T3. In $B,D$ the two linear-factor characters may be different. Coincidence of the two weak cycles follows from D5.
* By the full stabilizer calculation [T6](doubling.md#t6-from-the-table-to-proposition-105),
  $$
    \sum_i\operatorname{wk} L_i P_i = rY .
  $$
  The two $C,M$ terms use the two complementary reflection quotients at excess one. Omitting the second term here or on the analytic side can change the answer even at rank one.

This proves the **summed** equality, including both terms of corrected 10.5(b). For $C,M$ the displayed single-input identity of 10.6 follows only after the next step.

## E6. Removing the sums

Each $\Delta_i=L_i P_i-I_i^{(2)}$ is an actual class by (E5), so its weak coordinates are nonnegative integers. The weak sum is zero by E5. For every doubled orbit each of the finitely many nonnegative coordinates must vanish. An actual class of rank zero on each orbit is zero, since every bundle representing it has all fibres zero. Hence $\Delta_i=0$ for each $i$. This proves 10.6, with the individual identity also in $C,M$, and gives equality at every step of the second chain in (E5). Indeed all consecutive differences are actual and sum to zero. This proves (10.6) in the full group without assuming injectivity of the rank map on virtual classes.

In particular $L_i(P_i-I_i)=0$. Now $0\preceq P_i-I_i\preceq P_i$, so [T5](doubling.md#t5-the-second-kernel-and-detection) gives $P_i=I_i$. Applying the same positivity argument to the first chain yields
$$
 I_i=S_i=A_i=P_i .
$$
Take the untwisted input and the desired signature. The bounds are already part of J1 and V7. This proves Theorem 10.2, including the zero prediction and, by E1 and T7, both central sectors and every size.

As a shorter implementation one can sum all weak coordinates with any strictly positive weights **after** obtaining a lower estimate for the same measured terms, and use [the checked order argument](../../../CombUnipotent/AC/Second.lean) and [#307](https://github.com/jiajunma/unipotentrepn/issues/307). The direct coefficient calculation in E5 proves that lower estimate with equality for every choice of weights. The order argument cannot supply an independent lower estimate.

## Dependency checks for the next implementation

| Required conclusion | Source of the data | What to verify when joining the models |
|---|---|---|
| Geometric upper bound | [J1–J6](regular.md), [V1–V7](passage.md), [IT1–IT4](ideal-transfer.md) | Compact-finite action on the actual covers, same good filtration or comparison of classes, both projections and the annihilator version of the bound. |
| Matching indices | [T3–T6](doubling.md), [the actual tests](../../../CombUnipotent/Analysis/IntegralTenth.lean) | Reindex by size alone. Evaluate the orbit assignments using the prescribed target shape. Include the outside determinant only on the analytic comparison side. |
| Analytic sections | [E2–E3](#e2-corrected-analytic-estimates), [C3](compact.md#c3-compact-finite-normalized-sections) | Check the common dual pair and Haar measures, the embedding of each block, the normalized scalar and the full space of compact-finite sections. |
| Vanishing on $J$ | [E4](#e4-the-smaller-quotient-has-zero-top-class) | Restrict all maps to compact-finite vectors, then use the size of the very last moment. |
| Independent lower bound | [D5](signed.md#d5-the-complete-formula), [E5](#e5-two-sums-in-a-single-weak-cycle-group) | Apply the signed induction formula to each $Y_j$. A bound on its support alone cannot determine the ranks. |
| Strong conclusion | [E6](#e6-removing-the-sums), [the actual second comparison](../../../CombUnipotent/Homogeneous/DoublingStep.lean) | Use effectivity of every difference, then detection on the interval below each first prediction. |

These entries describe the mathematical argument and its interfaces. The [concordance](../entries.tsv) and [ledger](../VERIFICATION.md) separately record the verified parts and the formal comparison tasks.
