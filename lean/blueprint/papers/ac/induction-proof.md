# What remains in JAMS Proposition 9.5

[Paper status](../README.md) · [A06](../README.md#correction-index) · [Proof obligation #689](https://github.com/jiajunma/unipotentrepn/issues/689) · [Proposition 9.5, p. 69](https://doi.org/10.1090/jams/1082)

**Conditional in Lean.** The [published application in the library](../../../CombUnipotent/LeviExtension/Registered.lean) uses a support inclusion and two registered character results. The argument below follows the separate specialization proof in the companion. The class comparison and several local computations have Lean proofs. The comparisons linking them on the same induced module are open.

## Exact target

Use the groups of §9.6, with the full compact cover. Let $X$ be the compact-finite module of the bounded smaller representation, with the given continuous extension to the Levi and trivial unipotent radical. Put $I=(\operatorname{Ind}^{\rm norm}_{P_{\mathbf R}} X^\infty)_{K_0\text{-fin}}$. Write $c'_i$ for the source columns, $u=c'_1$ and $k$ for the **complex** dimension of the isotropic subspace. Missing columns are zero. Assume $k>0$, $k\ge c'_2$, and even $k$ for the quaternionic groups. Keep genuineness in type $M$. The linear factor can act on a multiplicity space.

The claims are the induced orbit bound and the following equality on **each** signed top orbit $D$ of the induced shape.
$$
   m_D(I)=\sum_E m_E(X)
       \sum_{c\in\mathcal C(E)}
           {\bf1}_{D=T(E,c)}\,d(E),\qquad
   d(E)=
   \begin{cases}
     2 & B,D\ \text{with }k-u\ge0\text{ odd},\\
     2 & C,M\ \text{with }k-u<0\text{ odd},\\
     1 & \text{otherwise}.
   \end{cases}
$$
Here $\mathcal C(E)$ and $T(E,c)$ are precisely the permitted choices and output in [the six rows of D5](signed.md#d5-the-complete-formula). Each permitted split gives a separate output. In the last row put $r=(1-k+u)/2$ and use $[(r-1,r-1),(1,1)\mid(r,r)]_E$. The inverse rule recovers the unique source when it exists. No inverse gives coefficient zero. The cover itself introduces no extra factor. A strict source bound can give the zero cycle at the specified target bound. The multiplicities are sums of the fibre dimensions of the successive reduced layers, with the filtration taken before evaluation, as in [B4](cycles.md#b4-the-associated-cycle-and-its-additivity). This is the weak cycle of (9.38). The stabilizer classes in [R1–R5](stabilizer.md) require additional equivariance.

## Proof in dependency order

1. **Form the actual family.** [C1–C4 and C8](compact.md) use restriction of normalized sections to $K_0$ and extension of compact coefficients to $K$. The compact Levi is $H=Z_K(a)$ on the cover. The common finite isotypic filtration in [the zero section argument](../../../CombUnipotent/LeviExtension/ZeroSection.lean) makes the commuting linear action filtration preserving. The infinitesimal twist has trace coefficient $\operatorname{tr}(aU)$ on the Levi. Thus the constant part of the affine derivative raises the source filtration by at most one, while its slope preserves that filtration. With $s=tz$, the scaled operators have the form $tA+sB$. The symbol has matrix $\operatorname{Ad}(g)(sa+y)$, with $g\in K$ and $y$ the embedded middle symbol. This identity is required on modules, including their nilpotent thickenings.
2. **Use one lattice for both axes.** [CF1–CF3](compact-generation.md) prove finite generation on the punctured symbol. [C6–C7](compact.md#c6-finite-generation-at-a-possibly-singular-parameter) select columns and enlarge the finite lattice. A pole bound for each compact type alone is insufficient. The descending submodules of the auxiliary fibre stabilize by finite length, giving a common stage. Homogeneous lifts of generators of the full fibre then recover $I[t,t^{-1}]$ at $s=0$ after inverting $t$, even at reducibility. On $t=0$ after inverting $s$ one needs precisely $P^\times=(\mathbb C[K]\otimes\operatorname{gr}X)^H[s,s^{-1}]$ with the action computed above.
3. **Compare classes.** Let $L$ be that lattice, $C=L/(t,s)L$, $P$ the quotient of $L/tL$ by $s$-power torsion and $Q$ the quotient of $L/sL$ by $t$-power torsion. By [S2–S4](specialization.md#s2-specialization-in-one-parameter),
   $$
     [P/sP]=[C]-[(sL\cap tL)/stL]=[Q/tQ].
   $$
   Each axis kernel is the same intersection quotient by separate injectivity. On bounded torsion, filtering by powers gives zero cokernel-minus-kernel class. The equality therefore accounts for the torsion removed on both sides. Recognizing the localized axes yields $[\operatorname{gr}I]=\partial_s[P^\times]$. [S1](specialization.md#s1-what-a-class-remembers) allows restriction to each open orbit of the common bound.
4. **Bound the support.** Use [G2–G4](eigenflags.md) for the image and for exclusion of a strict middle boundary over a top point. The special support lies in the induced shape. For the annihilator formulation one must also supply the reverse passage in [P1–P7](annihilator.md) or the independent [parabolic ideal argument](parabolic-core.md). A support inclusion does not determine any positive value of $m_D$.
5. **Measure the lattice at a signed top point.** Use exactness of averaging and specialization to work on one reduced source layer $N$. [G5–G7](eigenflags.md#g5-elementary-local-algebra-for-the-projection) and [D1–D3](signed.md) identify the fixed completed graphs and the signed residual orbit of each surviving graph. [D4](signed.md#d4-why-a-surviving-graph-contributes-its-source-length-once) filters the actual completed central module by the orbit ideal before taking the fibre. Local freeness on the reduced top orbit identifies the sum of layer ranks with the transverse dimension. The graph quotient is the tensor fibre. [CF4](compact-generation.md#cf4-what-happens-to-the-actual-fibres) evaluates it on the covering stabilizer and gives $N/\mathfrak m_yN$. Summing first over the source layers and then over the graphs gives the displayed integer formula, including the two cases with two distinct graphs. This finishes the written reduction without using a character or a wavefront formula.

## Lean evidence and missing comparisons

| Step | Proved scope | Obligation on the application |
|---|---|---|
| Compact realization | [Zero section](../../../CombUnipotent/LeviExtension/ZeroSection.lean) and [line operators](../../../CombUnipotent/LeviExtension/LineActions.lean) with [compact division](../../../CombUnipotent/LeviExtension/LineCompact.lean) | [#335](https://github.com/jiajunma/unipotentrepn/issues/335) must realize the local family, full constant sections, shifted block rows and symbol readings on the specified normalized representation. |
| Two axes | [Cycle comparison from the line](../../../CombUnipotent/LeviExtension/CycleOfLineActions.lean) constructs a lattice with both block conditions and compares every good filtration of the local fibre. [The comparison](../../../CombUnipotent/AC/ReesCycleOperators.lean) retains the coordinate action and both cover conventions. | [#336](https://github.com/jiajunma/unipotentrepn/issues/336) and #335 must identify the punctured symbol with the displayed module and transfer the conclusion to the desired weak reading. Proving finite generation of an image does not prove equality with all regular covariants. |
| Branch algebra | [Geometric length and integer multiplier](../../../CombUnipotent/Orbit/Eigenflag/SignedGeometricLength.lean) and [field-valued Cartan slice](../../../CombUnipotent/Orbit/Eigenflag/SymmetricGraphSlice.lean) | [#338](https://github.com/jiajunma/unipotentrepn/issues/338) must link the residual **signed** orbit and the completed action on the actual inducing module to the same evaluations. |
| Module lengths | [Transverse rank](../../../CombUnipotent/Orbit/Eigenflag/TransverseLayerRank.lean) uses regularity and free layers on the actual scalar quotient. [Graph dimensions](../../../CombUnipotent/Orbit/Eigenflag/GraphSliceRank.lean) sum the quotient ranks of the idempotent actions. | Prove regularity, the orbit comparison, freeness of these layers, the identification with their weak lengths and the graph fibre computation for the lattice just constructed. A length of the closure ring alone would give the wrong answer for arbitrary coefficients. |
| Public theorem | [Registered comparison](../../../CombUnipotent/LeviExtension/Registered.lean) and [doubling](../../../CombUnipotent/LeviExtension/Doubling.lean) | [#689](https://github.com/jiajunma/unipotentrepn/issues/689) must construct the actual target action or prove its identification with normalized sections, prove the bound, and apply the direct result at both sites. |

The current target action $\rho$ is a variable. [SupportInclusion](../../../CombUnipotent/LeviExtension/InducedBound.lean) only constrains its support. Agreement with the induced module does not follow from that inclusion, smoothness, genuineness and a good filtration. The two registrations supply mathematical information through `LocalAssumptions.familySchmidVilonen` and `LocalAssumptions.topWavefront`. Dropping them from the signature while leaving $\rho$ unrelated to the source would change the mathematical problem. The comparison needed here is an identification of representations and actions prior to taking associated cycles.

## Scope beyond (9.38)

The [insertion argument](insertion.md) handles other insertion depths. [LA1–LA7](levi.md) treat a general finite-length Levi module using its **joint** symbol. A linear block can now carry its own nonzero orbit. For the full isometry groups, read the concatenated column lists in reverse order and invert the signed steps on the candidate target. A failed inverse contributes zero. On success multiply the joint input coefficient by $\prod_j(1+e_j)$ with the exceptional indicators of [I1](insertion.md#i1-the-insertion-rule). The determinant-one comparison requires LA7. These extensions are separate from the verified scope of A-9.5. The distributional induction theorem A-A.3 remains a separate proof obligation.
