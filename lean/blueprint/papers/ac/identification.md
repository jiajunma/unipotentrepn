# From the equality of cycles to the actual packet map

[AC companion](README.md) · [#19](https://github.com/jiajunma/unipotentrepn/issues/19) · [#315](https://github.com/jiajunma/unipotentrepn/issues/315) · [#316](https://github.com/jiajunma/unipotentrepn/issues/316) · [#368](https://github.com/jiajunma/unipotentrepn/issues/368) · [JAMS (2.2), (3.16), 5.1–5.3 and 10.7–10.10](https://doi.org/10.1090/jams/1082) · [Corrected analytic margins](../../../../papers/BMSZ_estimates.tex)

We use the actual six classical groups, with the full orthogonal group and the genuine sector on the metaplectic cover. Fix a good-parity parameter and the signature. The map in (5.1) or (5.2) takes values in (2.2), is injective, and has exactly the computed cycles on its image. We give a proof, two cases of exhaustion and the precise extra inequality needed in the remaining cases. The analytic theorems used here have proofs in this project. All the cycle arguments preceding this chapter are independent of exhaustion.

## HC1. All projections at a painted row

Use the notation of [H1–H5](histories.md). Work first without the final determinant of (5.1). Use [the standard choice](../../../CombUnipotent/Howe/SmoothTower.lean) of normalized Schrödinger pairs and any Haar measures. The same argument applies to each normalized choice. At a nonempty step, the source has type $s'$, the target has type $s$, and the two dimensions are $n,N$. By [O6](oscillator.md#o6-scalar-action-on-all-three-lifts), the invariant center acts at the half-neutral parameter on the **whole** algebraic history $A_\tau$. Its symbol is bounded by the BV shape by H5. By that same result the surjections
$$
             A_\tau\longrightarrow (S_\tau)_K
                         \longrightarrow (I_\tau)_K
$$
have equal weak top cycles. Apply [N5](detection.md#n5-application-to-a-projection) to their composite. Its kernel is zero, so both maps are isomorphisms of pair modules. Indeed the cycle of the kernel is zero by additivity, whereas [N2](detection.md#n2-detecting-any-nonzero-bounded-module) applies to the kernel itself. This also proves that any intermediate pair quotient with these maps is the full lift.

For the actual smooth statement, start with the identity at the seed. At the next step transport the preceding isomorphism to the twisted source. Its completed tensor with the identity on the oscillator has continuous inverse given by the tensor of the inverse. It identifies the closed relation spaces. Project from this Hausdorff quotient to the integral quotient, and apply the post-twist. This gives a continuous open surjection $S_\tau\to I_\tau$ inducing the second arrow above, see [the class formula](../../../CombUnipotent/Howe/StepComparison.lean). A closed invariant kernel has dense compact-finite vectors by V1. It vanishes. This proves by induction that this precise map is a topological isomorphism. In particular one can prescribe the integral at the current step on the **full** preceding action by transport, and its [projection](../../../CombUnipotent/Howe/ProjectionRow.lean) has zero kernel.

## HC2. Positivity, simplicity and the exact exponent

At an empty diagram the allowed actions are the indicated [one-dimensional characters](../../../CombUnipotent/Howe/SmoothLine.lean), including the genuine character in dimension zero. They are unitary and simple. On the finite groups every exponent is valid. At a nonempty diagram put $\nu'=\nu_{s'}(n)$ and $\epsilon'=\nu^+_{s'}-\nu'$. Set $x=r_1$, $y=r_2$ when there is a second row. The size and strict inequalities for [positivity](../../../CombUnipotent/Analysis/NativePositive.lean) are
$$
              N-\nu'-\epsilon'\ge0,\qquad
              \mu+N-\nu'-\epsilon'>0 ,
 \tag{HC2}
$$
where $\mu$ is an available coefficient exponent at the source. The first inequality and the extra cost are as follows, from the [actual constants](../../../CombUnipotent/Analysis/Parameters.lean).

| Target | Source | $N-n$ | $\epsilon'$ | $N-\nu'-\epsilon'$ |
|---|---|---|---|---|
| $B$ | $M$ | $x+1$ | $0$ | $x+1$ |
| $D$ | $C$ | $x+1$ | $0$ | $x+1$ |
| $C$ | $D$ | $x-1$ | $0$ | $x+1$ |
| $M$ | $B$ | $x-1$ | $1$ | $x$ |
| $D^*$ | $C^*$ | $x+1$ | $1$ | $x+1$ |
| $C^*$ | $D^*$ | $x-1$ | $1$ | $x+1$ |

For two or more rows the exponent of H5 gives $\mu+N-\nu'=x-y+\delta_{\rm est}$, at least $2$ in ordinary type and at least $4$ in starred type. Thus (HC2) holds even at a tie. For one row use $\mu=0$ and the last column of the table for the strict inequality. The exact exponent on the output in this last case follows from H5 with the arbitrarily large available exponent on the finite source. Different exponents can be used for positivity and growth of the same quotient. In particular the overconvergence condition here is imposed only at the *first* lift of a painting. The second lift in the doubling test of E2 requires just the corrected convergence conditions.

Suppose the preceding action is simple and admits a continuous invariant positive definite Hermitian form. Both properties survive the input twist since its values have absolute value one and it acts by scalars. By (HC2), the project's [unitary comparison](../../../CombUnipotent/Howe/StepPositive.lean) gives such a form on the integral lift. It applies to the given dual pairing by equality of radicals, so the new form is on the very space of HC1. H4–H5 prove that this space is nonzero since its cycle is nonzero. The quotient from the completed tensor product is an open joint quotient with this positive form by the invariant integral and the quotient topology. The [positive quotient theorem](../../../CombUnipotent/Howe/Consequences.lean) for a simple source now gives simplicity. Its smooth finite-length hypothesis holds by [the native closure theorem](../../../CombUnipotent/Analysis/NativeClosure.lean) on the chosen pair and passage to an open quotient. Equivalently apply [`step_unitary` and `step_simple`](../../../CombUnipotent/Howe/StepRow.lean) including the output twist. This argument does not require a splitting of an arbitrary smooth quotient.

Pull the form and the contragredient pairing back along HC1. On each nonempty row the resulting exponent is exactly the asserted bound $n-\nu_s(N)$ by H5, in the sense that the bound at that exponent holds. No optimality claim is involved. This proves **10.9**, including the cycle assertion. At the empty seeds the exponent in any choice of the predecessor convention holds by finiteness.

## HC3. Membership and separation

The half-neutral character in O6 is the one at the prescribed dual diagram by O5, in the same trace coordinates. Apply [N4](detection.md#n4-maximal-ideal-annihilation) with the bound of H5 and the simplicity of HC2. The entire maximal stable ideal kills the representation. The central kernel on the metaplectic target acts by the genuine scalar on the normalized oscillator and therefore on its quotient, including at rank zero. The determinant twists have zero differential and leave these conclusions unchanged. This proves **5.1(a)** as well as the required membership for both maps. Alternatively [AS3](smooth.md#as3-closures-subquotients-and-the-graph) transfers simplicity to the pair module before N4, then its ideal acts by zero on the dense subspace and hence everywhere. In neither version does one have to forget the compact action on a simple pair module.

Write $L_s$ for the finite set of labels at this fixed parameter and signature. It includes the final determinant bit exactly in $B$ and nonempty $D$. Let $f_s$ be the just constructed packet map. Suppose two images are isomorphic.

* In the starred types a painting exists only in the quasi-distinguished case. There the weak diagrams already separate by [H7](histories.md#h7-what-the-cycle-determines) and uniqueness of the line in M1.
* In the ordinary types equality of the representations gives equality of the full marked classes by B6 and M1. Recover the final determinant bit by H7 and untwist. In the empty cases the label is then fixed by the signature, including the distinction between the two orthogonal line signatures. At a nonempty $B,D$ row the same calculation gives the post-twist and the source signature is the unique balanced one. At a nonempty $C,M$ row H7 gives the ordered source signature and the pre-twist. These statements use the full marked cycles. Weak ranks alone would lose, for example, the two characters on an orthogonal line.
* Cancel equal post-twists. Both joint maps now have the **same** source group and target group and a common simple target. Use [independence of choices](../../../CombUnipotent/Howe/SmoothRows.lean) or transport to the standard normalized oscillator. Both twisted sources are simple by HC2. Each joint map is nonzero by H4. The [source direction](../../../CombUnipotent/Howe/SmoothDuality.lean) of smooth Howe duality identifies the twisted sources. Cancel the pre-twists. Induction identifies the preceding labels with final bit zero. The [corrected finite recovery](../../../CombUnipotent/Construction/Recovery.lean) identifies the current label from this predecessor, the signature and the recovered bits. In particular the $C,M$ selection remembers position $(1,2)$ separately, and in $B,D$ the signature and the painting bit enter [the inverse](../../../CombUnipotent/MYD/BDInverse.lean). A positively balanced $C,M$ pair has first selection bit zero. One need not deduce the preceding cycle just from the current one at a tie.

This gives injectivity in (5.1)–(5.2). Compare [the proved ordinary implication](../../../CombUnipotent/Howe/SmoothClassification.lean). By H3–H5, **5.3(a)** holds on its image. For a quasi-distinguished diagram the map from this image to the admissible data is bijective by [the fixed-signature bijection](../../../CombUnipotent/Homogeneous/Proposition411.lean). In particular the existence of a packet member for each such datum is proved without any upper bound.

## HC4. Unconditional tests for arbitrary members

Let $X$ be *any* member of (2.2). In this paragraph the parameter may even be mixed. Its annihilator contains the prescribed ideal. For good parity [SR4](single-reduction.md#sr4-central-action-quotient-and-support) gives the required bound directly. For arbitrary parity use [PB2](mixed-pbw.md#pb2-one-flag-for-each-added-bad-pair), or the witness proof in [W6](witness.md#w6-equality-including-both-components). Now N2 gives a nonzero AC at the specified BV shape. The same applies to any nonzero finite pair module killed by that ideal. More generally for a bounded finite-length module with the given scalar central action,
$$
       \operatorname{length}_{(\mathfrak g,K)} X
          \ \le\ \sum_F \operatorname{rk}_F \operatorname{AC}(X),
$$
where $F$ runs over the signed fibre. Apply N2 to each simple factor, and add by B6. For a module given by the annihilator condition, each factor is bounded because the ideal kills it too. Thus a weak rank sum of one proves simplicity in all six types, and by AS3 this also tests simplicity on the given smooth modules. This proves neither the converse nor a rank bound for arbitrary simple factors.

Two complete cases of **5.2–5.3** follow immediately in good parity.

1. If the signed fibre is empty then the packet is empty, and so is $L_s$ by H4. In particular, a starred dual diagram with a positive equal designated pair has empty packet. The pair gives two **odd** columns by the rule of H2, which computes the BV columns independently of existence of a painting. But every chain multiplicity in a signed quaternionic shape is even, since the two signs pair perfectly or each is symplectic. Every column must then be even. This proves the emptiness assertion of the remark after 5.3, including its geometric part.
2. If the BV orbit is zero then the only positive column can be the first. H2 shows that the good parameters are empty where allowed, a single positive row for $B,C,C^*$, or $(x,1)$ for $D,D^*$, subject to the given parities. Indeed a single positive even row in $M$ retains a second column, and any positive pair at the start for $C,C^*,M$ does so too. In an orthogonal type a nonempty tail can give zero size only at the singleton $1$ for $D,D^*$. All the listed parameters are quasi-distinguished. The half-neutral list is $\rho$ up to the invariant Weyl action. For $B$ with dimension $2r+1$ the positive entries are $r-\tfrac12,\ldots,\tfrac12$. For symplectic dimension $2r$ the entries are $r,\ldots,1$. For even orthogonal dimension $2r$ they are $r-1,\ldots,0$, with empty lists at rank zero. Thus the trivial Lie algebra action has the required character by Z1. Its annihilator, the augmentation ideal, is stable and maximal, so it is the prescribed ideal. Consequently every member has trivial Lie algebra action. Its simple pair module is an irreducible compact representation with zero differential, genuine where required. It is finite dimensional by compact local finiteness and simplicity. This is exactly an admissible datum at zero by (M1), since the whole compact Lie algebra has zero adjoint trace. At zero the cycle is the module itself. It determines the pair isomorphism class, hence the given smooth class by AS6. HC3 realizes every such datum, proving exhaustion and the AC bijection. For $D$ of dimension two this argument uses the full compact stabilizer, even when both signature entries are one.

## HC5. What remains of a counting argument

For the rest of **5.2–5.3**, it suffices to prove the following finite-list inequality at the same parameter and signature.
$$
 \begin{gathered}
 X_1,\ldots,X_m\text{ pairwise nonisomorphic simple pair modules},\\
 I_\lambda X_i=0,\qquad X_i\text{ genuine when required}
               \quad\Longrightarrow\quad m\le |L_s| .
 \tag{HC5}
 \end{gathered}
$$
It is enough even to restrict this test to the compact-finite modules of actual smooth actions. The entire list $f_s(L_s)$ passes the hypotheses by HC2–HC3 and AS3–AS6. Any omitted smooth class adjoined to this list would contradict the inequality. Thus there is no a priori finiteness requirement on the packet. Once the inequality holds, HC3 gives the two AC conclusions at once, including the individual coefficient one over each signed orbit in the support. The finite argument compares the *full* orthogonal packet, with determinant twists present exactly as in HC3.

The inequality (HC5) is proved in [OS3](divisors.md#os3-exhaustion-in-the-stated-ranges) for the two starred types and in [PC1–PC6](exhaustion.md) for all ordinary types. In particular [PC3](exhaustion.md#pc3-symplectic-target-with-a-balanced-first-pair) uses the construction of the **shorter** orthogonal precursor only. The [individual multiplicity argument](ordinary.md#od1-multiplicities-including-repeated-pairs) also works before this count.

For [#19](https://github.com/jiajunma/unipotentrepn/issues/19) the proposed applications are `BMSZ.Theory.Paper.Howe.painted_identification`, `constructed_packet_injective` and `empty_signed_packet`. The natural-language argument uses the integral results of [#2](https://github.com/jiajunma/unipotentrepn/issues/2), the actual joint quotient results of [#26](https://github.com/jiajunma/unipotentrepn/issues/26) and [#27](https://github.com/jiajunma/unipotentrepn/issues/27), and the finite corrected descent. The [counting program](../issues.md) of [#14](https://github.com/jiajunma/unipotentrepn/issues/14) is one route to (HC5). Injectivity, detection and existence of every admissible datum in the quasi-distinguished case by themselves do not prove uniqueness for an arbitrary extra packet member.
