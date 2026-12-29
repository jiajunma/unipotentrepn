# Equality for the full algebraic lift at small excess

[AC companion](README.md) · [#363](https://github.com/jiajunma/unipotentrepn/issues/363) · [#364](https://github.com/jiajunma/unipotentrepn/issues/364) · [JAMS 8.4, 8.16, 8.17 and 10.2](https://doi.org/10.1090/jams/1082) · [Loss identity J6](regular.md#j6-the-two-kernels-of-the-upper-bound)

**Claim.** Keep the regularity assumption in 8.6 and assume $d=\dim V-\operatorname{rank} x\le1$ at the target top. This includes every good descent. For all finite equivariant source symbol modules $M$ bounded by $\mathcal O'$ and all finite-length algebraic source modules $E$ bounded by $\mathcal O'$,
$$
 \begin{aligned}
 \operatorname{AC}_{\mathcal O}(C(M))
   &=\vartheta\operatorname{AC}_{\mathcal O'}(M),\\
 \operatorname{AC}_{\mathcal O}(A(E))
   &=\vartheta\operatorname{AC}_{\mathcal O'}(E).
 \end{aligned}
 \tag{K}
$$
These are **full** classes. Here $C$ is the commutative lift of J5 and $A(E)$ the full algebraic quotient of V5. We make no coefficient or globalization hypothesis on $E$. The claim strengthens the upper bounds in this range. Neither statement identifies a global symbol module with its quotient, and passing to the two analytic quotients still requires control of their kernels. We can prove Theorem 10.2 independently of (K) by using just J6.

## K1. Why excess one is allowed

At a joint point $f$ of [J1](regular.md#j1-rank-transport-on-points), put $U=\operatorname{im}f$, $D=U^\perp$ in $V$. The derivative of the **source** moment $y$ on full Hom is
$$
 b\longmapsto b f^*+f b^*=T-T^*,\qquad T=b f^* .
$$
Here the adjoint of the product uses $(f^*)^*=-f$. Since $\ker f^*=D$, the operators $T$ are exactly those vanishing on $D$. Indeed factor an arbitrary such map through $f^*$ and extend from its image by a vector-space complement. The image of the derivative comprises all skew block matrices with zero $D,D$ block. For a desired skew matrix take half its $U,U$ block and its entire $D,U$ block as the first block column of $T$, and zero as the second. If $d=0$ this gives everything. If $d=1$ the nondegenerate line is symmetric and has zero skew algebra. Thus again the derivative is onto. The full derivative has no other cokernel.

For the polarization use the involutions $b\mapsto i\eta_W L_V b L_W^{-1}$ and $Z\mapsto -L_V Z L_V^{-1}$. The moment $y$ intertwines them since $(i\eta_W)^2=-1$ and the $L$'s are isometries. At a fixed $f$ the differential intertwines too. Average any preimage of a fixed vector with its transform. This proves surjectivity of
$$
 d y_f:X\longrightarrow\mathfrak p_V .
$$
The argument works more generally if $\mathfrak p_D=0$ at all relevant joint points, since the only missing skew block is then zero in the required grading. We use only $d\le1$ in (K).

The Lean proof of [#390](https://github.com/jiajunma/unipotentrepn/issues/390) gives a criterion even without a nondegenerate image. For $g=f^*$ choose an inner inverse $q$ satisfying $gqg=g$ and write $r=qg$. For every skew $A$ put $b=Aq-\frac12 r^*Aq$. Then
$$
 Q(z,dy_f(b)y)=Q(z,Ay)-Q((1-r)z,A(1-r)y).
$$
Thus [the exact obstruction](../../../CombUnipotent/AC/DifferentialImage.lean) is the restriction of $(z,y)\mapsto Q(z,Ay)$ to $D\times D$. In normalized gradings the [averaging operator](../../../CombUnipotent/AC/PolarDifferential.lean) sends $b$ to $(b-S_VbS_W)/2$. For [small excess](../../../CombUnipotent/AC/SmallExcess.lean), the target shape and just the **upper** rank inequalities on the source imply the direct sum $V=\operatorname{im} f\oplus D$. If $D=\mathbf C u$, write $Au=fx+cu$. Then $Q(Au,u)=Q(u,Au)=cQ(u,u)$, so both terms vanish by skewness. This proof includes $u=0$. The formal surjectivity result ends at the differential. K2 still requires the local algebra on modules.

## K2. Exactness at the top for arbitrary nilpotent layers

Fix a point $x_0$ of the target top and choose a product $q$ of minors of the powers of $x$ nonzero there, certifying every required lower bound $r_j$. Use $q=1$ for a vacuous list. In the inverse image of $\{q\ne0\}$ the condition $y\in\overline{\mathcal O'}$ forces the exact target shape by J1. All closed points there with $y$ in the source support satisfy K1. If there are none, every module below supported on that inverse image vanishes there by the maximal ideal test.

Write $R',R,A$ for the three rings of J1. The following two calculations use the same coordinates. At a point $f$ just described, the entries $u_j=y_j-y_j(f)$ for linear coordinates $y_j$ on $\mathfrak p_V$ have independent linear terms. Complete them by linear coordinates $w$ to an invertible linear part. By [formal substitution G5.4](eigenflags.md#g5-elementary-local-algebra-for-the-projection) the completed local map is
$$
 \mathbf C[[u]]\longrightarrow \mathbf C[[u,w]] .
$$
All completions here are of Noetherian algebras at closed points, exact on finite modules by G5.2. Vanishing of a finite module can be checked after completion there by reduction modulo the maximal ideal and Nakayama.

**Exactness of the tensor product over $R'$.** For an injection $M_1\hookrightarrow M_2$ of finite bounded modules, the completed pullbacks have the form $\widehat M_i[[w]]$, where the coefficients are the source completions at $y(f)$. To see this use a finite presentation on the source and take series coefficientwise in $w$. Relations are given by the same finite matrix in $u$ at every coefficient, and a family of preimages can be chosen one coefficient at a time. The source injection stays injective on completions and then coefficientwise, proving the assertion locally. The kernel before completion is finite over $A$. It vanishes on the indicated open by testing closed points, including those outside the support. Thus $A\otimes_{R'}-$ preserves these injections after inverting $q(x)$. This is a local assertion on the support and does not require a flatness theorem on the whole joint space.

**The first relations on the graph.** Let $M$ be any such finite bounded module and take $\mathcal B=A\otimes_{\mathbf C}R'$. Over this ring consider $A\otimes_{\mathbf C}M$ and the list
$$
 a_j=1\otimes y_j - y_j(ff^*)\otimes1 .
$$
For this list consider the three terms of the Koszul complex in degrees $2,1,0$. The first differential sends $(m_j)$ to $\sum a_j m_j$, and the preceding image is generated by the pair relations $a_k e_j m-a_j e_k m$. Its homology in degree one is finite over $\mathcal B$. Away from the graph, one $a_j$ is a unit so every relation is a sum of the indicated pairs. The zero list has no degree-one term. On the graph we need only the points over the support of $M$ with $q(x)\ne0$. At each use the preceding completed coordinates and let $u'$ be the independent source coordinates on the second factor of $\mathcal B$. Replace $u$ by $a=u'-u$. The completed module becomes
$$
 \widehat M[[a,w]]
$$
with coefficients in the source variables $u'$. In particular each $a_j$ acts injectively after setting earlier $a_i$ to zero, even when $\widehat M$ has nilpotent annihilators. If $\sum_{j=1}^l a_j m_j=0$, reduce modulo $a_1,\ldots,a_{l-1}$ to find $m_l$ in the span of the earlier variables. Subtract pair relations to make $m_l=0$ and induct on $l$. This proves vanishing of first homology on the completion. Exactness of completion on finite modules gives the same conclusion before completion. Testing at closed points now gives vanishing after inverting $q(x)$.

Both arguments pass to the vacuum twist and compact coinvariants. The averaging functor is exact on locally algebraic actions by finite spans. Homology commutes with it, and localization at the $K_V$-invariant $q(x)$ commutes with compact coinvariants by the cokernel formula. Thus the images $U_i$ of J6 have their expected successive quotients there. All $D_i$ vanish after this localization. By varying $x_0$ this proves the first equality in (K).

### K2a. Local algebra for the Lean proof

The following argument uses square-zero lifting and a presentation of the first homology. It gives a second way to verify the assertions of K2. Throughout this calculation the variables $t_i$ are linear coordinates of a **basis** on the source slice. The trace pairing identifies this basis with directions. Redundant ambient matrix variables must be restricted to the slice first.

**The principal open in [#421](https://github.com/jiajunma/unipotentrepn/issues/421).** Write $R'=k[t_i]$ and write $f_i$ for the images of the coordinates in the polynomial ring $A$. At the point of K1 choose constant directional derivatives $\partial_j$ lifting the coordinate vectors. Then $J=(\partial_j f_i)_{ij}$ evaluates to the identity. With $s=\det J$, the localization $B=A[1/s]$ has derivations $D_j$ with $D_j f_i=\delta_{ij}$, by the quotient rule and multiplication by $J^{-1}$. If the index set is empty use $s=1$.

Suppose an $R'$-map $B\to T/I$ is given with $I^2=0$. Lift it to a $k$-map $v:B\to T$ by smoothness over $k$. Let $e_i$ be the prescribed value of $t_i$ in $T$ minus $v(f_i)$. Then
$$
 b\longmapsto v(b)+\sum_i e_i v(D_i b)
$$
is multiplicative by the Leibniz rule and $e_i e_j=0$. It lifts the original map, agrees with the base on each $t_j$ and hence on all of $R'$. Thus $B$ is formally smooth over $R'$. It is of finite type and the base is Noetherian, so it is smooth and flat. This argument uses no hypothesis on the annihilators of the modules.

The first step is proved in [SquareCorrection](../../../CombUnipotent/AC/SquareCorrection.lean) through [PrincipalFlat](../../../CombUnipotent/AC/PrincipalFlat.lean). In Lean, `Submersion.neighbourhood` takes the derivative equations at the point as hypotheses. Localization extends each derivation by the universal property of the module of differentials for a formally étale map. The inverse Jacobian produces dual derivations on that localization. Finite presentation upgrades formal smoothness to smoothness and hence flatness. Applying the criterion to the smaller source slice still requires the choice of coordinates and verification of these derivative equations in #423.

**The graph in [#422](https://github.com/jiajunma/unipotentrepn/issues/422).** First take $U=R'\otimes_k M$. Use $D_i(r\otimes m)=r\otimes t_i m-t_i r\otimes m$ for the graph operators in this paragraph. Let $P$ be the direct sum of copies of $U$ indexed by $i$, with inclusions $E_i$. Divide $P$ by the submodule generated by $E_i D_j u-E_j D_i u$ and denote this quotient by $Q$. On $M\oplus Q$ the operators
$$
 T_i(m,z)=(t_i m,[E_i(1\otimes m)]+t_i z)
$$
commute. The second coordinate of their commutator is precisely a pair relation. Therefore $r(T)$ is defined for every polynomial $r$. Let $\delta(r\otimes m)$ be the second coordinate of $r(T)(m,0)$. Comparing $r(T)T_i(m,0)$ with $r(T)(t_i m,0)$ gives
$$
 \delta(D_i(r\otimes m))=-[E_i(r\otimes m)].
$$
Consequently a relation maps to zero in $Q$. The reverse inclusion follows from commutativity of the $D_i$. Evaluation at the action of the variables gives the cokernel $M$ by the balancing relations. Tensor this exact presentation over the first $R'$ with the flat algebra $B$. It remains exact on $B\otimes_k M$.

The [universal graph theorem](../../../CombUnipotent/AC/GraphExact.lean) and its [flat extension](../../../CombUnipotent/AC/GraphFlat.lean) hold for any index set and any coefficient module, including an empty family of variables. The [cokernel isomorphism](../../../CombUnipotent/AC/GraphCokernel.lean) sends the class of $a\otimes_k m$ to $a\otimes_{R'} m$ over any target algebra. Only the first homology assertion uses flatness.

The application splits into three steps. [#450](https://github.com/jiajunma/unipotentrepn/issues/450) supplies the point test below. [#451](https://github.com/jiajunma/unipotentrepn/issues/451) proves the local flatness assertion below. [#452](https://github.com/jiajunma/unipotentrepn/issues/452) supplies the normalized power minors for a target test. The combination belongs to #423.

**Testing one vector.** Let $\varphi:R'\to A$ be the algebra map and take $D(q)$ in the joint chart. For the [balanced tensor](../../../CombUnipotent/AC/GraphTensor.lean), $\varphi(\operatorname{Ann}_{R'} M)$ kills every element. For a first graph cycle this follows by a [homotopy](../../../CombUnipotent/AC/GraphHomotopy.lean). Write $B_i u=[E_i u]$ in $Q=\operatorname{coker} b_2$. For every polynomial $p$ one map $h_p$ works at all positions,
$$
 B_i(a\otimes pm)=\varphi(p) B_i(a\otimes m)+h_p D_i(a\otimes m).
$$
Use $h_c=0$ for scalars and $h_{t_j}=B_j$ by the pair relation. Add the corrections for sums. For $pt_j$ take $\varphi(p)B_j+h_p(D_j+\varphi(t_j))$. This works since all the $D_i$ commute. On a cycle the sum of the correction terms is zero.

Now take one tensor kernel vector or the class of one first cycle. At each point of $D(q)$ where the source annihilator vanishes, use the flat open and the graph calculation above. In both cases a power of its defining polynomial kills the chosen element. At any other point an element of the source annihilator is already nonzero. The [closed point test](../../../CombUnipotent/AC/GraphSupport.lean) therefore puts $q$ in the radical of the annihilator of the element. The exponent may depend on the element. [Clearing denominators](../../../CombUnipotent/AC/GraphLocalization.lean) gives injectivity after tensoring with $A_q$ and [exactness of the first graph relations](../../../CombUnipotent/AC/GraphAlong.lean) over $A_q$. The argument covers nonreduced modules and a vacuous support condition.

**The actual substitution.** Choose a basis $b_i$ of the noncompact source slice and extend the coordinate functionals to $\ell_i$ on the endomorphism space. The [slice isomorphism](../../../CombUnipotent/AC/SliceBasis.lean) sends $t_i$ to the restriction of $\ell_i$. A different extension gives the same restriction. The trace direction attached to $u$ is the sum of the directions attached to $\ell_i$ with coefficients $u(b_i)$. The [substitution](../../../CombUnipotent/AC/SourceSubstitution.lean) agrees with the original map on every ambient polynomial. Its derivative on $t_i$ is $\ell_i$ applied to the sum of the two cross terms, with the sign determined by the original adjoint. At the point of K1 lift each $b_j$ through the polarized derivative, then through the chart. The constant vector fields in these lifted directions give the identity matrix on the $t_i$ at the point. Apply AC45 to obtain [an actual flat principal neighborhood](../../../CombUnipotent/AC/SourceFlat.lean) with defining polynomial of value one. The empty basis requires no exception.

**Choosing the test.** At the specified point $x_0$ take $U_i=\operatorname{im}(x_0^i)$ and use a section $s_i$ of $x_0^i$ onto this image and a retraction $p_i$ of the image inclusion. Use the [ambient polynomial](../../../CombUnipotent/AC/RankPolynomial.lean) representing $\det(p_i x^i s_i)$. At $x_0$ its value is one. A smaller rank forces determinant zero by factorization through $\operatorname{im}(x^i)$. Multiply over the positive powers of positive prescribed rank. The product is one at the zero orbit and the family is empty if the shape does not occur. The closure gives the opposite rank bounds for the full isometry group. The [pullback](../../../CombUnipotent/AC/TargetOpens.lean) evaluates on the left moment of the original chart.

**The rank open is proved in [#423](https://github.com/jiajunma/unipotentrepn/issues/423).** At any chart character above the source support, Lemma 8.7 bounds the target shape from above. The minors bound its ranks from below wherever the chosen product $q$ is nonzero. The split derivative now gives a flat neighborhood at this character. This gives the [point test](../../../CombUnipotent/AC/TopMoment.lean) with no reducedness hypothesis on the source. Elsewhere choose an element of the source annihilator whose value on the moment is nonzero. Its action on graph homology is zero. Indeed, for a cycle $(u_i)$ the tuple $(D_j u_i)$ is a sum of pair relations since $\sum_i D_i u_i=0$. Thus the two polynomial actions agree on homology. This also covers an empty joint fibre. The resulting [two kernel statements](../../../CombUnipotent/AC/TopGraph.lean) descend to [the ambient balanced tensor](../../../CombUnipotent/AC/TopTensor.lean) by the slice equations and to [the complex graph](../../../CombUnipotent/AC/TopSymbols.lean) by restriction of scalars on single tuples. The directions in the latter are the trace duals of the chosen basis. At each top point the product $q$ works for every bounded module and every compatible good filtration. The exponent may vary with the cycle. These arguments take place before the compact quotient. The claims about compact coinvariants and the filtration in K4 require separate comparisons.

### What passes to the image of each power

Here the source algebra is the coordinate ring of the **slice**, as in [JAMS §8.2](https://doi.org/10.1090/jams/1082). In the ambient presentation [OnSlice](../../../CombUnipotent/AC/SliceAlgebra.lean) means the slice equations annihilate the module. Only a power of the smaller orbit ideal has to annihilate it. This distinction matters even at zero. Tensoring with a source moment that factors through the slice cannot preserve arbitrary injections of modules thickened off that slice.

For [#532](https://github.com/jiajunma/unipotentrepn/issues/532), let $f:M_1\to M_2$ be an equivariant injection and $F=1\otimes f$ over $R'$. Denote by $\Delta$ the span of the full compact differences. If $Fz$ lies in $\Delta$, exactness inside $\operatorname{im} F$ expresses $Fz$ as a sum of differences of vectors in that image. Lift each such vector. This gives $w\in\Delta$ with $Fw=Fz$. The rank-open test kills $z-w$ by a power of $q$. The same power kills the class of $z$. [Right exactness](../../../CombUnipotent/AC/ThetaExact.lean) holds globally by the tensor quotient and descent through differences. The [lift of compact differences](../../../CombUnipotent/AC/BalancedStrict.lean) takes place on the balanced tensor product. The resulting [kernel test](../../../CombUnipotent/AC/BalancedKernel.lean) is on the quotient by the entire compact group, on the same principal open.

For [#533](https://github.com/jiajunma/unipotentrepn/issues/533), put $M_i=(I')^i M$. Given a kernel vector in $C(M_i/M_{i+1})\to\operatorname{im} C(M_i)/\operatorname{im} C(M_{i+1})$, lift it to $C(M_i)$. By the definition of the image quotient, its value in $C(M)$ is the value of some vector of $C(M_{i+1})$. Subtract the image of that vector in $C(M_i)$. This leaves the layer class unchanged and places the difference in the kernel for $M_i\hookrightarrow M$. The same $q$ works on each power since the slice equations and the support bound restrict. Apply the injection test and then the [vanishing test](../../../CombUnipotent/AC/TopClass.lean) to the actual kernel of the layer surjection. In Lean the [maps from each power](../../../CombUnipotent/AC/PowerProjection.lean) commute with reduction on pure tensors. The [kernel formula](../../../CombUnipotent/AC/PowerKernel.lean) and [support restriction](../../../CombUnipotent/AC/PowerSupport.lean) give zero class for each kernel separately. The [commutative equality](../../../CombUnipotent/AC/LayerIdentity.lean) follows in the integral group, then by extension of scalars. The projection to the graded full algebraic quotient is a separate calculation in K4.

## K3. A filtered cokernel lemma

This is the algebraic step of [#363](https://github.com/jiajunma/unipotentrepn/issues/363). Let $C_2\to C_1\to C_0$ be a complex of modules with exhaustive increasing filtrations, compatible with an action of a filtered ring. Assume the differentials preserve the indicated levels and commute with that action. Write $B$ for the commutative associated graded ring. Give $H_0$ the image filtration. Then
$$
 H_1(\operatorname{gr}C_\bullet)_S=0
 \quad\Longrightarrow\quad
 H_0(\operatorname{gr}C_\bullet)_S
 \ \xrightarrow{\ \sim\ }\ (\operatorname{gr} H_0)_S
 \tag{K3}
$$
for every multiplicative subset $S$ of $B$. Subscripts in (K3) denote commutative localization. No finiteness of the $C_j$ is required.

Form the Rees terms $L_i=\sum_n F_nC_i\,t^n\subseteq C_i[t,t^{-1}]$, allowing all integers and only finite Laurent sums. Write $H=\operatorname{coker}(L_1\to L_0)$. The central parameter $t$ is injective on each $L_i$. Reduction modulo $t$ identifies $H/tH=H_0(\operatorname{gr} C_\bullet)$. There are two distinct statements to prove about torsion.

1. $H_1(\operatorname{gr} C_\bullet)$ maps onto $T_1=\ker(t:H\to H)$. For a lifted cycle $z\in L_1$ write $d z=t u$ with $u\in L_0$. Send the cycle to the class of $u$. Changing a lift by $t v$ adds $d v$. Adding a lifted boundary does not affect the value since $d^2=0$. Conversely any class killed by $t$ has such an expression. This is a $B$-linear map, with the evident degree shift, since the differentials commute with the filtered action.
2. Let $T_j=\ker(t^j:H\to H)$ and $T=\bigcup_j T_j$. The Rees module of $H_0$ with its image filtration is $H/T$. Indeed $H$ maps onto it by the filtration definition. A lifted element mapping to zero is a boundary after inverting $t$, since exhaustion recovers the original modules there. Clearing its finitely many denominators puts it in $T$. The converse holds by injectivity of $t$ on the image Rees module.

The kernel of the map in (K3) before localization is the image of $T$ in $H/tH$. The successive quotients $T_j/T_{j-1}$, $j\ge1$, embed in $T_1$ by multiplication by $t^{j-1}$. They are $B$-modules. Each successive quotient of the images of the $T_j$ in $H/tH$ is a quotient of the corresponding $T_j/T_{j-1}$. These quotients vanish upon localization by step 1. By finite induction the image of each $T_j$ vanishes there, and each element of the union belongs to one such image. This proves (K3) since the comparison is always onto. In particular the argument never localizes the noncommutative Rees ring and never assumes that a single power of $t$ kills $T$.

For a test of the hypothesis take two one-dimensional spaces and the identity differential, with source in filtration degree $1$ and target in degree $0$. Its symbol is zero. The symbol cokernel is a line while the filtered cokernel is zero. The first homology of the symbol complex with $C_2=0$ is precisely the missing line.

**Verified filtered statement.** [AC38](../VERIFICATION.md) implements this argument in [fourteen modules](../../src/chapters/ac_local_strictness.tex). The [filtration](../../../CombUnipotent/AC/LaurentLevels.lean) need not be bounded below. Its symbol quotient has the [coefficient test](../../../CombUnipotent/AC/LaurentSymbols.lean) $x_n\in F_{n-1}$ for vanishing. For the [projection](../../../CombUnipotent/AC/FilteredArrow.lean) we use the images of the original levels in the actual cokernel. [Its kernel on Rees terms](../../../CombUnipotent/AC/ImageSaturation.lean) is the saturation of the boundaries. The [connecting map](../../../CombUnipotent/AC/FirstSymbolHomology.lean) has image exactly $T_1$.

For [the local isomorphism](../../../CombUnipotent/AC/SymbolLocalization.lean) the input on symbols is linearity of the three induced maps, additive generation by symbols of [homogeneous operators](../../../CombUnipotent/AC/FilteredOperators.lean) and exactness in the middle after localization. Indeed a filtered representative of degree $r$ acts from the coefficient at $n-r$ to that at $n$ and commutes with $d$ by hypothesis. Every element of the associated graded ring is a finite sum of such symbols. The weaker version only needs lifts of elements in $S$. If $dz=t^{n+1}x$, choose $s$ killing the class of $z$ in symbol homology. Its lifted action sends $t^n x$ into the boundaries. Apply [induction](../../../CombUnipotent/AC/ShiftDenominators.lean) to the lifted translate of $x$ and multiply the symbol denominators. A lift of a class in the comparison kernel can first be adjusted by a multiple of $t$ so that it maps to zero in $L(Q)$. This uses the surjectivity just proved.

The result gives a linear equivalence over $S^{-1}B$ on the stated fractions. The [unlocalized map](../../../CombUnipotent/AC/SymbolCokernel.lean) is equivariant, also for operators changing the polynomial coordinates. The [offset calculation](../../../CombUnipotent/AC/DegreeShift.lean) applies to any two consecutive raising maps and to both Fock parities. In the [one-step test](../../../CombUnipotent/AC/ZeroPrincipal.lean), delay the source of the identity on a nonzero ring by one level. The original map is onto. Its symbol is zero and the image of the constant one represents a nonzero kernel class. Applying the criterion in K4 requires proving the actual symbol exactness of that complex.

## K4. Three terms suffice for the full algebraic lift

**Verified index comparison.** For a natural filtration $F_0=0$ define $D_i^{(j)}=F_{\max(0,i-j)}$ for all integers $i,j$. The [Laurent section isomorphism](../../../CombUnipotent/AC/LaurentSections.lean) restricts a finite Laurent sum $z$ to $w_n=z_{n+j}$. The inverse is $z_i=w_{\max(0,i-j)}$. The bound on the zero layer is essential here. Membership in $t\mathcal R(D^{(j)})$ means $z_i\in D^{(j)}_{i-1}$, which for $i=n+1+j$ says exactly $w_{n+1}\in F_n$. Thus the symbol quotient is the original graded space, with the class of an entry at $n+j$ sent to its original term at $n$. [The comparison for a raising map](../../../CombUnipotent/AC/NaturalShift.lean) applies with offset $j+1$ at the domain and $j$ at the codomain and gives exactly the degree-one map on symbols. [The tensor construction](../../../CombUnipotent/AC/TensorLevels.lean) uses the actual target Lie operators and gives these levels on the unquotiented polynomial tensor for every exhaustive source filtration. This proves [#392](https://github.com/jiajunma/unipotentrepn/issues/392).

**Verified tensor calculation.** The [coefficient map](../../../CombUnipotent/AC/TensorCoefficient.lean) in weight $n$ keeps each homogeneous polynomial of degree $l$ and takes the coefficient symbol in degree $n-\lfloor l/2\rfloor$, truncated at zero. Use an arbitrary linear extension of the source term map from that layer to the ambient space. It kills the preceding layer. Each input in the $n$th weighted layer only needs values on the prescribed source layers, so the choice disappears. This map kills lower sections and [inverts the tensor pairing](../../../CombUnipotent/AC/TensorEquivalence.lean). For a homogeneous tensor its value is exactly $p_l\otimes[x]_m$ when $n=\lfloor l/2\rfloor+m$. This proof includes odd degrees and $m=0$.

Under this isomorphism the [diagonal trace operator](../../../CombUnipotent/AC/TensorSource.lean) has symbol $1\otimes u-y^*(u)\otimes1$ and the target has $x^*(v)\otimes1$. The first identity holds [between every pair of adjacent offsets](../../../CombUnipotent/AC/TensorPrincipal.lean). The correction to the source oscillator is of the old weight. This calculation in [#404](https://github.com/jiajunma/unipotentrepn/issues/404) precedes the compact quotient.

**Verified relative complex.** In [#403](https://github.com/jiajunma/unipotentrepn/issues/403), the [three terms](../../../CombUnipotent/AC/RelativeChains.lean) take coinvariants for the diagonal compact action, with its adjoint action on both exterior factors. Covariance gives well-defined quotient maps. The composite on $(B\wedge C)\otimes u$ is the diagonal action of the commutator, with sign fixed by the order of the wedge. The [bracket](../../../CombUnipotent/AC/RelativeBracket.lean) lies in the compact Lie algebra. It acts by zero after taking compact coinvariants. Finally, the complete compact relations together with the trace directions generate exactly the defining relations of the full lift. Thus the maps between the two quotients are inverse on generators. The [cokernel isomorphism](../../../CombUnipotent/AC/RelativeModel.lean) sends the class of $p\otimes x$ to the original class of the oscillator tensor.

This argument identifies the unfiltered quotient. To use the tensor calculation in K2, the associated graded must still be compared with compact coinvariants in each of the three degrees.

For the second assertion in (K), put $M=\operatorname{gr} E$ for a good filtration of $E$, and let $P=\mathbf C[X]\otimes_{\mathbf C} E$ with the vacuum twist in its compact action. For $B\in\mathfrak p_V$ write $\partial_B$ for the **diagonal** Lie action on $P$ in V5. Use the three terms
$$
 C_j=(\bigwedge\nolimits^j\mathfrak p_V\otimes P)_{K_V},
 \qquad j=0,1,2 ,
$$
with
$$
 \begin{aligned}
 d_1(B\otimes v)&=\partial_B v,\\
 d_2(B\wedge D\otimes v)
      &=B\otimes\partial_D v-D\otimes\partial_B v .
 \end{aligned}
$$
The formulas are equivariant for the diagonal action by covariance, including the adjoint action on the exterior factors. Their composite before quotient is $\partial_{[B,D]}v$. It vanishes in $C_0$ because $[B,D]\in\mathfrak k_V$ and compact derivatives vanish there by V5. Thus this is a complex. Its cokernel is the full algebraic lift $A(E)$ because the missing compact Lie generators already vanish. No assertion about higher relative Lie homology is necessary.

An elementary tensor of polynomial degree $l$ and source filtration level $m$ in $C_j$ is assigned level
$$
 \lfloor l/2\rfloor+m+j .
$$
Use sums of terms of level at most $n$. Each differential preserves this filtration, and the image filtration on the cokernel is V7. The target Lie algebra commutes with both differentials. Its noncompact operators raise levels by at most one and the compact ones preserve levels. One can use the word filtration of the target enveloping algebra, whose graded ring is commutative since brackets lower word length. Its map from the symmetric algebra is onto. Equivalently in K3 use the symbols of the target Lie generators acting via the polynomial ring, which factors through the slice because the compact operators preserve levels. A polynomial $q$ on the slice lifts by extending linear functions via the trace projection. Only this action of the symbol ring is used for the localization.

Take associated gradeds. For the source factor and the polynomial grading the result before compact coinvariants is the direct sum of homogeneous polynomials tensored with the graded pieces of $E$, placed in the indicated weights. This follows by splitting the tensor sum by polynomial degree, with quotient $F_mE/F_{m-1}E$ in each component. Exactness of compact coinvariants gives the same expression with the compact quotient taken last. The terms of $\partial_B$ raising the original weight by one are precisely
$$
  1\otimes B_{\rm sym}-\operatorname{tr}(Bff^*)\otimes1,
$$
by [V4](passage.md#v4-the-two-actions-and-the-principal-symbols), where $B_{\rm sym}$ acts on $M$ by the source linear coordinate. This is true in **both** parities since $\lfloor(l+2)/2\rfloor=\lfloor l/2\rfloor+1$. The target symbol is $\operatorname{tr}(Af^*f)$ on every term. Thus the first two symbol differentials are exactly the two Koszul maps of K2, after the vacuum twist and compact coinvariants. Their zeroth homology is $C(M)$ by the balancing relations over $R'$.

K2 kills the first homology after localizing at any target test $q$ as there. By K3 the actual map $C(M)\to\operatorname{gr}A(E)$ is an isomorphism there. Indeed its zeroth map is induced by the same pure tensor class that defines the comparison in 8.4. Consequently $D$ in J6 has zero top class, and K2 has already given the corresponding result for every $D_i$. This proves (K) including the action on every stabilizer, without a choice of basis of that stabilizer's representations. A nonmatching central summand dies throughout the compact quotient by its deck differences, so mixed inputs are harmless. Empty top fibres give zero by the same argument.

The proposed formal targets are `BMSZ.AC.Filtered.symbol_cokernel_of_first_homology`, `BMSZ.AC.Commutative.exact_at_good_top`, `BMSZ.AC.Model.top_symbol_iso` and `BMSZ.AC.Model.algebraic_good_equality`. The proof separates ordinary module localization, grading, the rank test and the two exterior differentials. It requires no general spectral sequence package.

### K4a. Lifting the relation on representatives

The compact preimage formula in [#478](https://github.com/jiajunma/unipotentrepn/issues/478) and the division of a relation in [#479](https://github.com/jiajunma/unipotentrepn/issues/479) are proved on representatives. This section explains how the three terms of K4 enter. The application to the given operators is [#480](https://github.com/jiajunma/unipotentrepn/issues/480) and the two class equalities are [#481](https://github.com/jiajunma/unipotentrepn/issues/481).

Write $L$ for the Rees module of the weighted tensor before taking compact coinvariants, $t$ for its injective shift and $\pi:L\to U=L/tL$ for the symbol. Write $\Delta$ for the span of compact differences, separately in $L$ and $U$. For an invariant inclusion $A\subset B$ the equality
$$
  A\cap\Delta B=\Delta A
$$
follows by extending a linear functional on $A$ that kills differences to $B$ and applying the mean to the scalar coefficients. This argument uses the full compact cover. At $A=tL$ it gives $tL\cap\Delta L=t\Delta L$. At the image of the first symbol differential it allows a correction **before** division by $t$.

Choose the basis of noncompact directions dual to the slice coordinates under the trace form. Let $X_i$ be the lifted diagonal operators with the exterior offset included, $D_i$ their symbols, and $H=\Delta L+\sum_i X_i L$. Set $b(z)=\sum_i D_i z_i$. Suppose
$$
 tv=\sum_i X_i w_i+c,\qquad c\in\Delta L .
$$
Then $b(\pi w)$ belongs to $\operatorname{im} b\cap\Delta U$. Write it as a finite sum of compact differences of elements of $\operatorname{im} b$. For each element choose a representative $\sum_i X_i w'_i$ upstairs. Its compact translate is another such sum by the adjoint formula. Subtracting these lifted differences leaves a first graph cycle downstairs and only changes $c$ by a compact difference.

Let $Q$ lift the chosen target polynomial. It commutes with $t$, the $X_i$ and the compact action. By K2 a power of its symbol makes the corrected cycle a sum of pairs. Lift their coefficients to $L$. Each pair contributes $[X_i,X_j]u$, a compact difference by the second differential of K4. After subtracting them every remaining coefficient belongs to $tL$. The remaining compact difference then belongs to $tL$ as well. Divide it by $t$ inside $\Delta L$ and cancel the injective shift. This proves $Q^n v\in H$. Repeat for $t^r v\in H$, increasing the exponent as needed. Only a single operator $Q$ is used at a time, so there is no need to choose commuting lifts of different target coordinates.

The image filtration of the actual quotient has Rees kernel $H:t^\infty$ by exhaustion as in K3. Thus the preceding calculation kills each extra relation in the image of this saturation modulo $t$ after localization. The image of $H$ itself is precisely the compact and balancing relations on the graded tensor. The resulting map is identified by its pure-class formula. Finally apply the same compact preimage test to the inclusions of successive powers of the rank ideal in K2. Vanishing on the open orbit erases the two terms of J6 separately.

**Verification and remaining applications.** The [scalar mean](../../../CombUnipotent/AC/CompactMean.lean) kills differences by right invariance. For $x\in A\cap\Delta B$ a functional on $B/\Delta A$ has constant coefficient along the orbit of $x$. Its mean gives its value at $x$, so it vanishes there. This proves both the intersection and the elementwise torsion test. No semisimplicity of the stabilizer of a nilpotent point is used. For [tensor products](../../../CombUnipotent/AC/CompactOrbits.lean), the full dual of each orbit span injects by evaluation into the coordinate ring, which has countable dimension. An infinite-dimensional orbit span would have strictly larger dual, a contradiction.

The [presentation](../../../CombUnipotent/AC/RelativeLift.lean) specifies the maps before taking compact differences. The [correction subspace](../../../CombUnipotent/AC/RelativeCorrection.lean) consists of reductions of tuples with compact boundary upstairs. It contains the pairs, is preserved by $P=\operatorname{gr}Q$ and contains a tuple with the prescribed compact error as boundary. Subtract this tuple before using first homology. The [division lemma](../../../CombUnipotent/AC/RelativeDivision.lean) then yields the [kernel identity](../../../CombUnipotent/AC/RelativeKernel.lean).

**The mixed-degree kernel is proved in [#501](https://github.com/jiajunma/unipotentrepn/issues/501).** Write $H_0$ for the unfiltered relation space and $H$ for the span of its lifted generators. In [LaurentRelations](../../../CombUnipotent/AC/LaurentRelations.lean) the possible coefficients of one-term elements in $H$ form a submodule. Indeed two terms have a common degree after shifting. Exhaustion supplies a term for every difference and every Lie image, at their respective degrees. Conversely evaluation of any lifted relation has coefficients in $H_0$. Since a Laurent sum has finite support, finitely many shifts have a common upper bound. Hence
$$H:t^\infty = \{u\mid u_j\in H_0 \text{ for all } j\}.$$
For an actual image filtration, choose a preimage of each coefficient, choosing zero over zero. This proves surjectivity on Laurent sums. [LaurentProjection](../../../CombUnipotent/AC/LaurentProjection.lean) identifies the symbol kernel with the reduction of $H:t^\infty$ in any concrete model satisfying the reduction identities. No separation or uniform generation bound enters this argument.

**The degree of the bracket.** In [#502](https://github.com/jiajunma/unipotentrepn/issues/502) the compact action has degree zero and the trace operators have degree one. On a monomial of degree $i$, a bracket has coefficient in $F_{i+2}$. Its vanishing in the unfiltered coinvariants gives a priori a sum of differences in the entire space. Apply exactness to $F_{i+2}$ to express it using vectors of this very level, then embed the result as a [single Laurent term](../../../CombUnipotent/AC/LaurentBracket.lean). This retains the required degree for the division. [Ordered products](../../../CombUnipotent/AC/LiftProducts.lean) suffice to choose the target lift separately for each polynomial.

**Identification with 8.4.** The [weighted presentation](../../../CombUnipotent/AC/WeightedPresentation.lean) and [lifts of the target polynomials](../../../CombUnipotent/AC/TargetLift.lean) use the actual diagonal operators of the oscillator. The [kernel on Laurent sections](../../../CombUnipotent/AC/WeightedRelations.lean) is computed using the prescribed image levels. Put $p$ equal to the map from the raw tensor of symbols to the balanced tensor modulo compact differences. The [symbol on each pure term](../../../CombUnipotent/AC/WeightedCompare.lean) is exactly the comparison of 8.4 composed with $p$, in degree $\lfloor j/2\rfloor+m$. Hence [each kernel vector](../../../CombUnipotent/AC/GradedTorsion.lean) is killed by some power of the rank product chosen at the top point. This uses only boundedness of the source and no reverse implication of 8.2.

**Reading the two losses.** [#503](https://github.com/jiajunma/unipotentrepn/issues/503) proves a [test on every fibre](../../../CombUnipotent/AC/TopZero.lean). For any kernel $K$ in J6 and every point $x$ on the top slice, suppose each vector of $K$ is killed by a power of some $p$ with $p(x)\ne0$. Lift a vector of the fibre of $J^iK/J^{i+1}K$ to $J^iK$, where $J$ is the rank ideal. Its annihilator acts on the fibre as a nonzero scalar, so the vector is zero. This works for $i=0$ and for all positive powers. The [entire class](../../../CombUnipotent/AC/TopClass.lean) therefore vanishes with both central characters. The two applications in [#481](https://github.com/jiajunma/unipotentrepn/issues/481) require this test first for the kernel of the graded quotient from [#480](https://github.com/jiajunma/unipotentrepn/issues/480), then separately for each layer projection via the balanced tensor kernel of K2a.

To iterate this result the new module must also satisfy the annihilator bound. For that purpose (IT4) in [IT2](ideal-transfer.md#it2-a-bound-on-the-ordinary-pbw-kernel) applies to the source ideal on all of the complex joint space by J1. Use [IT3](ideal-transfer.md#it3-specialization-to-the-given-algebraic-lift) on the actual algebraic quotient. This is the argument indexed by K4d. The proof by J1 and the full comparison in 8.2 is also available.

## K5. A regular example with both possible sources of loss

Let the target be $C$ of size zero and the source $D$ with signature $(1,1)$. Both orbit bounds are zero. Here $c_1=c_2=0$ on the target and $d=2$, so 8.6 holds and 10.1 does not. The joint space is zero, and the source vacuum is trivial. The compact group is $\mathrm O(1)\times\mathrm O(1)$, with product character $\chi=\det$. The source noncompact space is spanned by
$$
 B=\begin{pmatrix}0&1\\1&0\end{pmatrix}
$$
in the form $\operatorname{diag}(1,-1)$. Its compact character is $\chi$. Take $E$ with basis $e_0,e_1$ of characters $\chi,1$ respectively and $D_B e_0=e_1$, $D_B e_1=0$. This is a module of the pair. Covariance holds since $\chi^2=1$, the Lie algebra is abelian and the compact Lie algebra is zero. It is finite dimensional, hence of finite length and bounded by zero. The algebraic lift vanishes since dividing by $D_BE$ leaves just $\chi$, whose compact coinvariants vanish. The geometric prediction is the line contributed by $e_1$ at the zero joint point.

Use the section indices of the Lean development, with $F_0=0$ in both examples. Thus the first nonzero piece $F_1$ represents degree zero.

* Take $F_1=\mathbf C e_0$, $F_2=E$ and saturate thereafter. The source graded module is $\mathbf C[u]/(u^2)$ with generator of character $\chi$ and $u$ of character $\chi$. Its reduction at zero has no compact coinvariants. The next layer is trivial and its commutative lift is a line. Thus the defect is in $D_1$, with $D=0$.
* Take $F_1=E$ and saturate thereafter. Now the source graded module is killed by $u$. There is only the reduced layer. Its commutative lift is a line and the map to the symbol of the full algebraic lift kills it. Now $D$ contributes this line and every $D_i$ vanishes.

In both filtrations the geometric class exceeds the algebraic class by the same line. This tests the strict inequality outside the stated range, the need for both kernel terms of J6, and the failure of the source submersion in K1. The unchanged total defect is independent of the chosen good filtration.
