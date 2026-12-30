# Theta lifting of annihilator bounds

[AC companion](README.md) · [#543](https://github.com/jiajunma/unipotentrepn/issues/543) · [#469](https://github.com/jiajunma/unipotentrepn/issues/469) · [JAMS 8.5, 8.8, 8.17 and 10.2](https://doi.org/10.1090/jams/1082) · [Protsak, Definition 1.1](https://arxiv.org/pdf/0802.1952#page=2) · [The three quotients](passage.md)

In 8.5 the hypothesis uses the moments on **all** of $E=\operatorname{Hom}(W,V)$, with $W$ the target and $V$ the source. The orbit cutoffs are full isometry orbits in trace coordinates. The condition is
$$
         ff^*\in\overline{\mathcal O'}
             \ \Longrightarrow\ f^*f\in\overline{\mathcal O}
                   \qquad(f\in E).
 \tag{IT}
$$
We prove the annihilator conclusion directly from the input annihilator, without a reverse support theorem, stable range, regularity or a nonvanishing hypothesis. Regularity supplies (IT) by [J1](regular.md#j1-rank-transport-on-points). The construction uses the right ideal in the transfer of ideals with the antipode dictated by the **tensor coinvariants** in this paper. We give the whole argument, including the comparison of filtered degrees. It makes no claim that transfer gives the entire annihilator of a lift.

The formal proof is split by the algebraic operations used below.

* [#593](https://github.com/jiajunma/unipotentrepn/issues/593) moves a word in the Lie quotient, constructs the right ideal and proves that its inverse image kills every equivariant quotient. [#596](https://github.com/jiajunma/unipotentrepn/issues/596) compares the two filtered presentations of the same right module.
* [#597](https://github.com/jiajunma/unipotentrepn/issues/597) keeps the **length** of the target word in the invariant generation argument. [#599](https://github.com/jiajunma/unipotentrepn/issues/599) uses that length to pass from a relation among symbols to a relation in the target enveloping algebra.
* [#600](https://github.com/jiajunma/unipotentrepn/issues/600) verifies the full group, signs and pure tensor formulas in the given model and applies the bound to the three representations. This is the application to 8.5 and the upper comparison in 8.17. The lower comparison of the integral classes in 10.2 still requires [#17](https://github.com/jiajunma/unipotentrepn/issues/17).

## IT1. Which right ideal acts by relations

Write $G,G'$ for the full complex groups, $U,U'$ for their enveloping algebras and $\mathcal W$ for the Weyl algebra of $E$ in unit commutator coordinates. The maps $\mu:U\to\mathcal W$ and $\mu':U'\to\mathcal W$ of [O1](oscillator.md#o1-the-algebra-on-which-to-compare-operators) have commuting images. Give $\mathcal W$ degree one on letters. The two maps use twice the ordinary PBW degrees. Their paired symbols in trace coordinates are pullbacks by
$$
             X(f)=f^*f/2,\qquad -Y(f)=-ff^*/2.
$$
**Coordinate convention.** In [the project pairing](../../../CombUnipotent/Classical/HoweTrace.lean) on the joint space,
$$
 B(f_0,g)=d_P\operatorname{tr}(f_0^*g),\qquad d_P^2=1
$$
where $P$ is the target. If a character on the special fibre reads a linear generator $g$ as $B(f_0,g)$, use
$f=\operatorname{phase}(d_P)f_0$ in **both** moments above. Indeed the commutator symbol of an infinitesimal action $T$ is $-B(f_0,Tf_0)/2$. Precomposition acts by $-f_0 Z$, so the target symbol is $d_P\operatorname{tr}(f_0^*f_0 Z)/2$. Postcomposition acts by $Z'f_0$, so the source symbol is $-d_P\operatorname{tr}(f_0 f_0^* Z')/2$. The adjoint is bilinear over $\mathbf C$. The [phase square and nonvanishing](../../../CombUnipotent/Classical/Basic.lean) therefore give the two formulas by a single bijective change of joint vector. The antipode then cancels the source minus sign. This calculation uses no scaling-invariance hypothesis on a source variety.

Let $M$ be a $U'$-module and $J$ any $G'$-stable two-sided ideal killing it. With $S$ the antipode on $U'$ set
$$
      H_J=\mu'(S J)\mathcal W,\qquad
      I_J=\mu^{-1}(H_J)\subseteq U .
 \tag{IT1}
$$
Sums of products are understood. The first space is a right ideal. Left multiplication by $\mu(U)$ preserves it by commutation. Thus $I_J$ is a two-sided ideal and it is $G$-stable since $G$ fixes the incoming operators.

Take any left Weyl module $P$ with the two Lie actions given by the quadratic maps. In Lie coinvariants of $P\otimes M$ for the diagonal source,
$$
       [\mu'(u)p\otimes m]=[p\otimes S(u)m]
                                   \qquad(u\in U').
$$
Indeed move the leftmost Lie letter first and continue with the remaining word. Hence a product $\mu'(S j)w$ annihilates every such tensor class after its action on the representative, for $j\in J$, since the moved word is $j$. The element $w$ need not descend to coinvariants. The operators from $U$ do descend and therefore $I_J$ kills the Lie coinvariants and every further $U$-quotient.

**Lean proof for arbitrary Lie algebras.** The [word identity](../../../CombUnipotent/AC/TransferDiagonal.lean) uses a bilinear map with the diagonal relation. The [incoming ideal](../../../CombUnipotent/AC/TransferIdeals.lean) is a submodule over the opposite algebra. [Equivariance](../../../CombUnipotent/AC/TransferStability.lean) is proved even for endomorphisms preserving the Lie letters and carrying one ideal into another. [Annihilation](../../../CombUnipotent/AC/TransferRelations.lean) requires only that the bilinear values span the target module and give the indicated action. In particular no Weyl action on the quotient occurs among the hypotheses.

One can implement the same calculation with a tensor algebra as in [SR1](single-reduction.md#sr1-the-step-and-its-classical-equations). Put $B'=U'/J$, $A=\mathcal W\otimes B'$ and $j(Z)=\mu'(Z)\otimes1+1\otimes[Z]$. There are inverse filtered right $\mathcal W$-module maps
$$
 \begin{aligned}
 A/\textstyle\sum_Z j(Z)A&\longrightarrow \mathcal W/H_J,&
     [w\otimes [u]]&\longmapsto [\mu'(S u)w],\\
 \mathcal W/H_J&\longrightarrow A/\textstyle\sum_Z j(Z)A,&
     [w]&\longmapsto [w\otimes1].
 \end{aligned}
 \tag{IT2}
$$
In the first line $S(Zu)=-S(u)Z$ cancels the Weyl term. A change of $u$ by $J$ has zero image. In the other direction $[\mu'(u)w\otimes1]=[w\otimes[S u]]$ by moving the leftmost letter, so the map kills $H_J$ and the composites are the identity. Give $B'$ doubled PBW degree. Both maps preserve levels by the quadratic formula and filtered lifts in the quotient. In [SR2](single-reduction.md#sr2-the-unit-survives-the-left-ideal) the ideal was on the opposite side, since there one constructs a **left module** for recovery. This distinction determines which end of a word to move first.

**Verification of (IT2).** The [elimination formula](../../../CombUnipotent/AC/TensorFold.lean) is independent of the auxiliary linear section. The two [inverse maps](../../../CombUnipotent/AC/TensorEquiv.lean) intertwine right multiplication on representatives. To check [the filtration](../../../CombUnipotent/AC/TensorFiltration.lean) take a PBW lift of each individual class at its claimed length. The reversed word costs at most twice that length by [induction on the word power](../../../CombUnipotent/AC/TensorLength.lean). The inverse uses the zeroth PBW piece. This gives equality also at odd levels, without choosing a filtered section.

## IT2. A bound on the ordinary PBW kernel

Give $D=(\mathcal W/H_J)^{G'}$ the induced filtration and let $q$ denote the quotient projection. Every invariant class has an invariant lift of the same degree by compact averaging [C2](compact.md#c2-compact-coefficients-multiplicities-and-the-levi), since $H_J$ is $G'$-stable. Invariant operators commute with the source Lie action. Therefore their left multiplication preserves $H_J$, and replacing an invariant lift by a member of $H_J$ on the left of any product changes it by a member of that right ideal. This defines the multiplication on $D$. Taking symbols is exact on invariant parts at each finite stage. We have
$$
 \left(\mathbf C[E]/(Y^*\operatorname{gr}J)\right)^{G'}
      \ \twoheadrightarrow\
       \big(\mathbf C[E]/\operatorname{gr}H_J\big)^{G'}
         =\operatorname{gr}D .
 \tag{IT3}
$$
Here the pullbacks in the denominator generate an ideal. Indeed for $j\in F_iU'$ its class in degree $i$ changes by $(-1)^i$ under $S$. The incoming symbol pulls back by $-Y$, canceling this sign. Thus the degree-$2i$ symbol of $\mu'(S j)$ is exactly $Y^*(\sigma_i j)$, even when this is zero. The symbol of the right ideal is an ideal in the commutative polynomial ring. Products on invariant symbols are those of their invariant lifts. This proves (IT3) with just one inclusion of ideals.

The polynomial invariants are generated by the entries of $X$ by the contraction argument in [OC2](isometry-chain.md#oc2-central-action-and-invariant-generation), averaged over permutations to treat symmetric tensors. Their images generate the left side of (IT3) by the same exactness. Consequently
$$
            q\mu(U_{\le i})=F_{2i}D=F_{2i+1}D .
$$
Given a class on the right, lift its degree-$2i$ symbol by a word polynomial of length at most $i$. Subtract and proceed in decreasing degrees. Odd layers vanish and constants lift. The proof includes $D=0$. Thus the ordinary quotient PBW filtration on $U/I_J$ gives $\operatorname{gr}D$ after doubling degrees. In particular a symbol $a$ killed by the composite to $\operatorname{gr}D$ really belongs to $\operatorname{gr}I_J$. For a homogeneous $a$ of degree $i$ lift it to $u\in U_{\le i}$. Its image now has a lift $v$ of length at most $i-1$ by the preceding equality, so $u-v\in I_J$ has that symbol. At $i=0$ take $v=0$.

**The Lean strictness argument.** In [#597](https://github.com/jiajunma/unipotentrepn/issues/597) use only the vector space projection. A [fixed class](../../../CombUnipotent/AC/PairedQuotient.lean) has an orbit with constant image. [Averaging](../../../CombUnipotent/AC/PairedAverage.lean) this orbit inside the given degree works also for disconnected groups. Each invariant quadratic has a [one-letter lift](../../../CombUnipotent/AC/PairedQuadratics.lean) fixed by the full group. Subtraction of a product lift gives the [length formula](../../../CombUnipotent/AC/PairedStrict.lean) for any such projection. For the [incoming kernel](../../../CombUnipotent/AC/PairedIncoming.lean) stability then permits replacing an invariant representative by a smaller representative of the same class.

It follows that
$$
 V(\operatorname{gr}I_J)
   \ \subseteq\
 \overline{\{X(f):Y(f)\in V(\operatorname{gr}J)\}} .
 \tag{IT4}
$$
For if $a$ vanishes on the displayed set then $a(X)$ is nilpotent in the left-hand ring of (IT3) by the Nullstellensatz. Its image in the associated graded quotient is nilpotent too. The strictness just proved identifies that quotient in actual PBW degrees. No equality between the symbol of a generated ideal and the ideal of its generators' symbols has been assumed.

### IT2a. Coefficient proof of the two inclusions

The verification uses only right multiplication before taking symbols. For [#635](https://github.com/jiajunma/unipotentrepn/issues/635), in the commutative special fibre $A$ of the Weyl algebra put
$$
  K=\{\bar b: b=\sum b_jt^j,\quad b_j\in H_J\cap F_j\mathcal W\}.
$$
To multiply an element of $K$ lift the other factor and put it on the **right**. This makes $K$ an ideal since $A$ is commutative. For any Rees polynomial $b$ its class belongs to $K$ exactly when
$$
 b_0\in H_J,\qquad b_{j+1}\in H_J+F_j\mathcal W\quad(j\ge0).
$$
For the reverse implication choose representatives on the finite support of $b$. The difference is a multiple of the parameter, including the condition on the constant coefficient.

This [coefficient criterion](../../../CombUnipotent/AC/RightMembership.lean) is verified for every increasing multiplicative filtration with commutative special fibre. The [ideal construction](../../../CombUnipotent/AC/RightSymbols.lean) uses right multiplication on representatives throughout.

For [#636](https://github.com/jiajunma/unipotentrepn/issues/636) lift an arbitrary polynomial in Lie generators in two ways at once. Write $a=\sum a_it^i$ for a word polynomial in the enveloping Rees algebra and $b=\sum\phi(a_i)t^{2i}$ in the Weyl Rees algebra, with $\phi=\mu$ on the target and $\phi=\mu' S$ on the source. Their reductions evaluate the same polynomial on the corresponding principal generators. Prove this by multiplication by one Lie letter at a time. In the second case place the new Weyl factor on the opposite side. Equation transport has two distinct directions.

* On the source suppose the reduction of $a$ in the PBW fibre of $U'/J$ is zero. Then $a_0\in J$, and $a_{i+1}$ is the sum of a member of $J$ and a word of length at most $i$. The latter maps into order at most $2i$. The former maps into $H_J$. Hence $\bar b\in K$.
* On the target suppose $\bar b\in K$. The coefficient test gives a representative of $\mu(a_{i+1})$ modulo $H_J$ of order at most $2i+1$. Use [#597](https://github.com/jiajunma/unipotentrepn/issues/597) to lower the word length to $i$ modulo $I_J$. The constant term is already in $I_J$. Thus $a$ reduces to zero in the PBW fibre of $U/I_J$.

For [#637](https://github.com/jiajunma/unipotentrepn/issues/637) the values of a character of $A$ on the linear generators are $B(f_0,-)$ for a unique joint vector $f_0$, by nondegeneracy. Use the simultaneous change of coordinates in IT1 to obtain $f$. Induction on words identifies evaluation of the other symbols with the commutator formulas. In particular the source and target generators give the two half moments in (IT3). The source implication just proved and the character formula of [#576](https://github.com/jiajunma/unipotentrepn/issues/576) place $Y(f)$ in the source variety whenever the character kills $K$.

Finally, for [#638](https://github.com/jiajunma/unipotentrepn/issues/638) the algebra $A$ is of finite type. If the pullback of a target polynomial vanishes at all characters killing $K$, it lies in every maximal ideal containing $K$, hence in its radical. A power then belongs to $K$. The target implication gives vanishing at each target PBW point, since a complex scalar with zero power vanishes. This proves (IT4) for arbitrary polynomials, even when $K=A$.

The [character radical test](../../../CombUnipotent/AC/CharacterRadical.lean) is proved in Lean using the existing residue-field calculation. [The image theorem](../../../CombUnipotent/AC/CharacterImage.lean) applies it to an arbitrary common parameter space. Its hypotheses separate the simultaneous evaluation by a single joint vector, the source point test, and the target kernel implication.

In Lean, [the common word lifts](../../../CombUnipotent/AC/QuadraticRepresentatives.lean) allow the second map to reverse products. The [two equation tests](../../../CombUnipotent/AC/QuadraticEquations.lean) compare coefficients in degrees $i$ and $2i$ before [restriction to Lie coordinates](../../../CombUnipotent/AC/QuadraticPoints.lean). For a [Weyl fibre character](../../../CombUnipotent/AC/WeylCharacters.lean) the unique linear representative determines every homogeneous evaluation. In the [two degree-two evaluations](../../../CombUnipotent/AC/MomentCharacters.lean), precomposition differentiates to $-fZ$ and the antipode negates the source derivative $Yf$. The common signed trace contributes the same factor to both. A single phase with square equal to the target sign therefore gives both half moments.

[The PBW image bound](../../../CombUnipotent/AC/MomentBound.lean) now uses all three hypotheses of the image theorem. For [the closure comparison](../../../CombUnipotent/AC/MomentClosure.lean) take $b^2=1/2$ and $g=bf$. Both ordinary moments of $g$ equal the corresponding half moments of $f$. Recovery from the trace pairing on skew matrices puts $gg^*$ in the prescribed source closure. Apply (IT) to $g$, then use the linear recovery map to pass to the closure on the target. This step requires neither conicality of an auxiliary source subset nor a dense target orbit. The resulting bound concerns the transferred ideal of a full-group-stable source ideal. Its action on the specified quotient is the next step.

## IT3. Specialization to the given algebraic lift

For a nonzero $\mathcal O'$-bounded source take $J$ equal to the intersection of the full translates of $\operatorname{Ann}_{U'}M$. The connected part fixes this two-sided ideal by [the rational curve argument](annihilator.md#p2-the-actual-special-fibre). This gives at most two ideals even in the orthogonal case. The PBW variety of a finite intersection is the union of their varieties by the initial-product argument in [P7](annihilator.md#p7-passage-to-a-full-pair-and-to-extensions). Here only this elementary assertion about ideals is needed. Hence $V(\operatorname{gr}J)\subseteq\overline{\mathcal O'}$. If the source is zero the assertion is immediate. Nilpotent full orbit closures are unchanged by a nonzero scalar, by the power ranks or conjugation by chain dilations. Thus (IT) and (IT4) give
$$
      V(\operatorname{gr} I_J)\subseteq\overline{\mathcal O}.
$$

Use [V3–V5](passage.md#v3-the-polynomial-image-in-the-actual-oscillator) with the polynomial Gaussian subspace in the given Schrödinger pair for $P$. This is a module for the **whole** complex Weyl algebra, since multiplications and derivatives preserve polynomial Gaussians. In the corrected convention the commutator is $2i\eta_W\operatorname{tr}(f^*b)$. Divide each generating operator by a fixed square root of $2i\eta_W$ to obtain the unit commutator above. In the normalized quadratic operators the reciprocal commutator coefficient cancels exactly that change. Hence the Lie operators are precisely $\mu,\mu'$. For the precise symbol change take $c^2=i\eta_W$ in V3 and use the root $\sqrt2\,c$. For a creation direction $v$, the normalized leading multiplier is $\sqrt2\,\omega(z,v)=\omega(v,-\sqrt2\,z)$ with $\omega(f,b)=\operatorname{tr}(f^*b)$. For an annihilation direction both the leading multiplier and that pairing are zero. Thus the full symbol is evaluated at $f=-\sqrt2\,z$ for the highest multiplication term, giving $z^*z$ and $-zz^*$ exactly as in V7. Only the full Weyl symbols are used in (IT4).

In particular the [source and target Lie operators](../../../CombUnipotent/Howe/VacuumQuotient.lean) restrict the two quadratics on this very vacuum subspace. Their comparison with the actual derivatives uses the two families in [the vacuum comparison](../../../CombUnipotent/Howe/VacuumComparison.lean), where the coordinate directions span and continuous functionals separate. The [native relations](../../../CombUnipotent/Howe/VacuumPresentation.lean) impose all diagonal Lie images and compact differences. Equivalently take the two successive quotients of V5. In particular they contain the diagonal Lie images used in IT1, including the compact Lie directions obtained by differentiating on finite compact spans. For any target action with the stated pure tensor formula in [`Native.Action`](../../../CombUnipotent/AC/NativeSymbols.lean), its word actions on these classes agree by induction. Since pure tensor classes span, (IT1) gives annihilation of this very action. The deck characters are retained in the compact quotient. Even when a character kills the entire quotient or $I_J=U$ the implication still holds. We have proved the second assertion of JAMS **8.5**. Finite length is supplied by V5, independently of this bound.

## IT4. The remaining bounds and the comparison to formal statements

For the first assertion of 8.5 restrict (IT) to the polarization. On that slice a power of the pulled-back target ideal lies in the extended source ideal by the generator calculation in [J1](regular.md#j1-rank-transport-on-points). If the source module is killed by power $c$ of its bound, multiply that exponent by $c$, then take the compact quotient with its vacuum line. The argument includes modules with nilpotent layers. For the third assertion use the [actual projections](passage.md#v6-the-analytic-projections). Each is an intertwiner onto the compact-finite module in question. Thus $I_J$ kills both the smooth full lift and, in its domain, the integral quotient on these vectors. A fixed word acts continuously and the compact-finite part is dense, giving annihilation on the smooth spaces. With the full inclusion of J1 this proves the bounds of 8.8. Combine IT3 with [J6](regular.md#j6-the-two-kernels-of-the-upper-bound) for **8.17** or [K4](strictness.md#k4-three-terms-suffice-for-the-full-algebraic-lift) for the stronger algebraic equality when the excess is at most one. The two successive analytic losses still have to be accounted for in 10.2.

The [current native comparison](../../../CombUnipotent/AC/NativeBounds.lean) separates `symbols` from `annihilator`. Its abstract argument `comparisons` takes an implication about *all* finite-length target modules. That implication can be proved by [P7](annihilator.md#p7-passage-to-a-full-pair-and-to-extensions). The present proof works directly on the actions in `Native.Action` that occur in the conclusion. The [native proof](../../../CombUnipotent/AC/NativeBounds.lean) reuses the existential data and the symbol comparisons of `symbols`. For each quantified source $M$, target action $T$ and pair of shapes satisfying the given inclusion, apply IT3 to that $M,T$. In the last clause use [the full regular moment inclusion](regular.md#j1-rank-transport-on-points) at the descended shape. Conjoin the resulting bound with the same support or estimate, keeping all witnesses fixed. This constructs the required specialization of `Comparisons` without providing the unrestricted implication. The existing entry point `Native.annihilator` now uses this specialization.

For [#543](https://github.com/jiajunma/unipotentrepn/issues/543) use the [stable source intersection](../../../CombUnipotent/AC/StableSource.lean), [restriction to the vacuum](../../../CombUnipotent/AC/VacuumRestriction.lean), [word comparison](../../../CombUnipotent/AC/VacuumAnnihilator.lean) and [both pure-class actions](../../../CombUnipotent/AC/NativeTransfer.lean). The [smooth projection](../../../CombUnipotent/AC/NativeSmooth.lean) and [two projections for a fixed integral](../../../CombUnipotent/AC/IntegralCycles.lean) use the same bound. This proves [#600](https://github.com/jiajunma/unipotentrepn/issues/600) for the full Hom inclusion. The reverse direction of 8.2 on arbitrary target modules remains separate. An inclusion known only on polarized moment points would need a further argument.
