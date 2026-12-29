# The geometric comparison for associated cycles

[Proof tasks](https://github.com/jiajunma/unipotentrepn/issues/16) · [Step index](ac_steps.tsv) · [Lean modules](../../CombUnipotent/AC) · [Concordance](entries.tsv) · [Verification ledger](VERIFICATION.md)

The comparison in [JAMS §§8 and 10](https://doi.org/10.1090/jams/1082) has three distinct maps. For a source Harish-Chandra module $M$ choose a good filtration $F$. In the algebraic polynomial realization construct the first arrow
$$
\Theta_c(\operatorname{gr}_F M)\twoheadrightarrow
\operatorname{gr}_T\Theta_{\rm alg}(M)
\twoheadrightarrow \operatorname{gr}\Theta_{\rm sm}(M)
\twoheadrightarrow \operatorname{gr}\bar\Theta(M).
$$
Here $\Theta_c$ is commutative algebraic lifting and the last two arrows concern the compact-finite vectors of the smooth and integral lifts. Each quotient takes the image filtration. The first arrow is the useful part of 8.4. Its direction explains the upper bound in 8.17. To get equality in 10.2 one must also control what the quotients lose on the top orbits.

The [step index](ac_steps.tsv) separates proved results in explicit models, deductions with inputs and remaining statements. A Lean definition of a proposition records a question. It supplies no witness. The arguments below include proof plans for those questions.

## Conventions

Use the published [article](https://doi.org/10.1090/jams/1082) with the [corrections](../../../papers/BMSZ_correction.pdf) and the sign conventions of the [paper index](README.md). Write $P$ on $W$ for the target with signature $s$ and $Q$ on $V$ for the source with signature $s'$. In Lean the small letters `s` and `t` in [Model](../../CombUnipotent/AC/Full.lean) denote **source and target covers** respectively. Use the full complex isometry groups and the actual compact covers. The following chart dictionary fixes the order of multiplication.

| Object | Formula | Lean |
|---|---|---|
| Joint space and polarization | $f:W\to V$, $f=\beta(z)$ on $X$, $\alpha(z)=f^*$ | `P.polarization Q`, `Chart` |
| Target and source moments | $M(f)=f^*f$, $M'(f)=ff^*$ | `P.momentLeft Q`, `P.momentRight Q` |
| Coordinate rings | $R=\mathbf C[\mathfrak p]$, $R'=\mathbf C[\mathfrak p']$, $A=\mathbf C[X]$ | `Poly W`, `Poly V` in ambient coordinates, `Pol ι` |
| Ring maps into $A$ | $v\mapsto\operatorname{tr}(v f^*f)$, $u\mapsto\operatorname{tr}(u ff^*)$ | `Z.tgt`, `Z.src` |
| Orbit ideal on the slice | functions vanishing on $\overline{\mathcal O}\cap\mathfrak p$ | `sliceIdeal P xs` |
| Rank presentation | functions vanishing on the slice satisfying all power bounds | `output P xs`, `input Q xs` |

An ambient polynomial presentation uses redundant generators. Relations in degree one act by zero on the symbols via projection to the noncompact summand and the trace form. Use finite linear generators of the actual image to prove Noetherianity of modules. The ambient ring with a variable for **every** linear form need not be Noetherian. For [Definition 8.1](https://github.com/jiajunma/unipotentrepn/issues/171), test local algebraicity on the actual coordinate ring. The permutation of the redundant variables by the compact group can have infinite orbit span before passage to this quotient.

## Good filtrations and the quotient map

### AC01. Source and symbols

For the increasing filtration in (8.1) use $\operatorname{gr}_i F=F_i/F_{i-1}$ and, eventually, $F_{i+1}=F_i+\mathfrak g' F_i$. These are editorial readings of the printed quotient and recurrence. For example a nonzero trivial module with its stationary filtration would fail the recurrence without $F_i$. Shift indices so that the layers at all nonpositive indices are zero. Lean uses `F.space 0 = ⊥`. Compact stability implies $\mathfrak k' F_i\subset F_i$ by differentiation against the annihilator of $F_i$. Thus the recurrence only needs $\mathfrak p'$ in the raising term. The bracket lowers the total order of two operators, so the degree-one symbols commute.

For the [algebraic module](../../CombUnipotent/AC/Module.lean), finite length means both chain conditions on simultaneous invariant subspaces. Local algebraicity puts the compact span of every finite set in a finite-dimensional subspace. By the ascending chain condition a finite set generates under the compact and Lie actions. Start with its compact span, then add the images under a basis of the Lie algebra at each step. Covariance gives compact stability, and generation gives exhaustivity. This proves [`HC.exists_good`](../../CombUnipotent/AC/Source.lean), including the zero module.

There is a useful converse. A bounded-below exhaustive filtration by finite-dimensional spaces with degree-one actions is good exactly when its graded module is finitely generated, given compact stability. For each $i$ project the graded module to
$$
F_{i+1}/(F_i+\textstyle\sum_u D(u) F_i).
$$
Every positive-degree multiple maps to zero. Finitely many module generators have components in finitely many degrees. Outside those degrees the projection is zero, hence so is the quotient by surjectivity. Conversely a finite sum of initial layers generates by the eventual recurrence. See [`Layers.finite_iff_recurrence`](../../CombUnipotent/AC/Filtration.lean). This converse is needed **after** lifting.

### AC02. Leading terms and the full quotient

On the Fock space put $\delta=P.d$, $\Omega(f,g)=\delta\operatorname{tr}(f^*g)$ and use $X=\ker(L_{\mathbb W}+i)$ with opposite summand $Y$. Thus $fL=i\delta L'f$ and $Lf^*=-i\delta f^*L'$. Fix the corrected vacuum character $\zeta$. Its square is the inverse determinant on the polynomial variable space $X$ in this convention. In the affected C, M and D* cases invert the printed **target** factor and leave the source factor unchanged.

With $c^2=i\delta$, the operators $c\partial_x$ and $2c\delta\Omega(z,y)$ have commutator $2i\Omega(x,y)$. The infinitesimal action of $(a,a')$ on the joint space is $Tf=a'f-fa$. In the quadratic quantization the creation term is $-\delta\Omega(f,Tf)$. Cyclicity of trace gives target symbol $+M^*v$ and source symbol $-M'^*u$. The constant, linear times derivative, and second derivative terms send $A_d$ into degrees at most $d$. This calculation fixes both signs in the balancing relation. Identifying the polynomial realization with the given real oscillator is a separate task [#7](https://github.com/jiajunma/unipotentrepn/issues/7).

Write $q(p,x)$ for the class of $p\otimes x$ modulo the span of
$$
\omega'(a')p\otimes x+p\otimes D(a')x,\qquad
\omega'(k')p\otimes K(k')x-p\otimes x.
$$
The compact action on polynomials here includes the vacuum character. All Lie directions occur. The module in the tensor product is $M$ itself. A convention labeling the quotient by its multiplicity space may instead put a contragredient in the label. Compare [Loke–Ma, §3.2, (16)](https://arxiv.org/pdf/1302.1031#page=11) for the filtered construction. We use no stable-range isomorphism. The Lie and compact actions on the target descend by commutation. The [quotient](../../CombUnipotent/AC/Full.lean) is independent of $F$.

### AC03. Lift every compatible good filtration

Define $T_{-1}=0$ and
$$
T_n=\sum_{\lfloor d/2\rfloor+m\le n}q(A_d,F_m).
$$
For fixed $n$ only degrees $d\le 2n+1$ and $m\le n$ occur. Hence $T_n$ is finite dimensional. The pure tensors span, so the filtration exhausts the quotient. The compact action preserves degree. Target Lie operators raise the level by at most one. Equivalently work with the two parity classes $d+2m=2n,2n+1$. The floor convention need not make the polynomial algebra graded by these levels.

For homogeneous $p\in A_d$, $x\in F_m$ put $n=\lfloor d/2\rfloor+m$. The linear map in level $n$ is
$$
p\otimes[x]_m\longmapsto[q(p,x)]_n .
$$
Changing $x$ by $F_{m-1}$ changes the answer by $T_{n-1}$. In the next level the source Lie relation and the two symbol computations give
$$
q((M'^*u)p,x)-q(p,D(u)x)\in T_n,\qquad
q((M^*v)p,x)-D_T(v)q(p,x)\in T_n .
$$
The first congruence gives $R'$-balance on generators, hence on the ring. The second gives $R$-linearity. The compact relation kills the diagonal differences, including the vacuum twist. The target action intertwines the map. Each class in $T_n/T_{n-1}$ is a sum of the images displayed above since all terms of smaller weight disappear. This proves a surjection
$$
(A\otimes_{R'}\operatorname{gr}_F M\otimes\zeta)_{K'_\mathbf C}
\longrightarrow \operatorname{gr}_T \Theta_{\rm alg}(M).
$$
The polynomial quotient uses the complex group. To compare with real compact relations, work on each finite-dimensional algebraic span. A functional annihilating the real differences annihilates all complex differences by Zariski density on every component. The annihilators determine the same subspace. No strictness assertion about the Lie relation complex, or equality of initial ideals, is needed. The implementation separates the [relations on a spanning bilinear map](../../CombUnipotent/AC/Quotient.lean) from their [realization on the full tensor quotient](../../CombUnipotent/AC/Full.lean).

### AC04. Why the image filtration is good

Let $N$ be a finite equivariant $R'$-module. Before coinvariants $A\otimes_{R'} N\otimes\zeta$ is finite over $A$. The covering kernel acts trivially on $A$. Its nonmatching summand vanishes in coinvariants. Indeed if the deck involution acts by $-1$ after twisting, its difference acts by $-2$. This also works for mixed and zero modules. On the quotient the twisted matrix coefficients descend to matrix polynomials by taking the even part. See [`lemma_8_3`](../../CombUnipotent/AC/Sheets.lean).

Here is the finiteness argument on that summand. The group is reductive, so averaging on finite-dimensional spans identifies invariants and coinvariants. In the polynomial ring the common zero set of the target quadrics is $f^*f=0$. Its points have totally isotropic graded image. Extend that image to a Witt decomposition compatible with the compact grading and scale it by $t$, the dual summand by $t^{-1}$. Every positive-degree homogeneous invariant vanishes there, by scaling and evaluation at zero. The Nullstellensatz puts a power of each such invariant in the ideal generated by the target quadrics. Reynolds projection gives an expression with invariant coefficients.

For clarity, finite generation enters twice. Choose homogeneous invariant generators for the ideal of positive invariants in $A$ by Noetherianity. Averaging the coefficients and inducting on degree prove finite generation of the invariant ring. Modulo the target quadrics its positive generators are nilpotent, so the quotient is finite dimensional. Lift a finite homogeneous basis and induct on degree to get finiteness over $R$. Similarly the $A$-span of invariant vectors in the finite module has finitely many invariant generators. Averaging the coefficients expresses every invariant as an invariant linear combination of them. Thus $\Theta_c(N)$ is finite over $R$.

Apply this to $N=\operatorname{gr}_F M$. The surjection gives finite generation on the target, and AC01 gives the eventual recurrence. This order of proof avoids assuming goodness of $T$. [`Model.lift_good`](../../CombUnipotent/AC/Full.lean) specifies the formula for **every** compatible $F$. `Model.lemma_8_4` also constructs the source filtration. Neither argument needs regular descent, a nonzero lift, irreducibility or a stable-range inequality.

## The cycle and its support

### AC05. The two support conditions

For an occurring orbit use the PBW filtration of the **two-sided** ideal $J=\operatorname{Ann}_{U(\mathfrak g)} M$. The annihilator variety is $V(\operatorname{gr}J)$, in the dual of the whole Lie algebra. Good filtration symbols instead give a module on the Cartan slice. The inclusion
$$
\operatorname{gr}J \ \subseteq\ \operatorname{Ann}_{S(\mathfrak g)}\operatorname{gr} M
$$
and the vanishing of compact symbols imply one direction of 8.2. If the annihilator variety is contained in $\overline{\mathcal O}$, the support of the symbol module is contained in $\overline{\mathcal O}\cap\mathfrak p$. For a finite module over the usual finite-dimensional affine coordinate ring, the Nullstellensatz and finite generation of the vanishing ideal give $I^m\operatorname{gr} M=0$ for some $m$. Pass to ambient coordinates by pullback along the surjection of rings. This last passage accounts for the redundant generators in Lean. The equality [`slice_rank`](../../CombUnipotent/AC/Regular.lean) identifies this slice ideal with the rank ideal for every occurring diagram by AC08–AC09. The forward comparison has no finite-length hypothesis.

**Forward implication ([#150](https://github.com/jiajunma/unipotentrepn/issues/150)).** The following construction also handles rank zero. Fix $F$ and require the specified trace directions for every linear form.

1. Choose a basis $b_i$ of $\mathfrak p$ and extend its dual basis to linear forms $\ell_i$ on the matrix space. Replace each variable $X_u$ by $\sum_i u(b_i)X_{\ell_i}$. By trace duality the resulting operator on every graded term is unchanged. Evaluation at arbitrary values $z$ now means evaluation on $\sum_i z(\ell_i)b_i$. Hence a polynomial vanishing on the slice becomes zero. This [proves descent](../../CombUnipotent/AC/SymbolSlice.lean) before using any orbit bound.
2. Index the length-$j$ words in $U(\mathfrak g)$ by $j+1$. For $v\in F_{k+1}$, [evaluation at $v$](../../CombUnipotent/AC/PBWEvaluation.lean) sends them to $F_{k+j+1}$. In degree one every representative is $c1+\iota(a)$. The scalar and compact summands preserve the filtration by compact stability and differentiation. The remaining operator raises filtration by at most one. Its coordinate $u$ evaluates on $x\in\mathfrak p$ to $\operatorname{tr}(x a)$. This is also the trace against $x$ in the defining representation of the whole word, by tracelessness and orthogonality of $\mathfrak k,\mathfrak p$. See [the trace functional](../../CombUnipotent/AC/PBWPoint.lean) and [the order-one calculation](../../CombUnipotent/AC/PBWDirection.lean).
3. On finite sequences send the degree-$n$ entry to degree $k+n$ and apply the linear map. [Lower sequences](../../CombUnipotent/AC/ShiftSections.lean) map to lower sequences, including at the initial zero layer. The degree-one calculation [intertwines the polynomial actions](../../CombUnipotent/AC/ShiftSymbols.lean) after the indicated substitution. The unit symbol maps to $[v]$. Every representative with entries in $J$ maps to zero. Thus every polynomial relation on the unit modulo $\operatorname{gr}J$ annihilates all graded terms after substitution. At a point of the support this gives [the PBW equations at the trace covector](../../CombUnipotent/AC/PBWSymbols.lean). The trace map on $\mathfrak g$ is injective by strict negativity of the real trace pairing with the Cartan conjugate. This proves the required containment of matrix points.
4. On the finite type slice ring, maximal ideals are evaluation kernels by AC06. Their intersection over the annihilator is its radical. The slice ideal maps into this radical, so its finitely many generators have powers in the annihilator. A single exponent suffices by counting multiplicities in each monomial. Pull back along the quotient as in AC06. In the other direction evaluate each power at a point of the support. The [closed point calculation](../../CombUnipotent/AC/SliceSupport.lean) compares this test with localization on both coordinate rings. It yields [`HC.power_of_bounded`](../../CombUnipotent/AC/PBWPower.lean) for every diagram.

The reverse direction needs [one support point](https://github.com/jiajunma/unipotentrepn/issues/151). For an irreducible module of a pair of Harish-Chandra class, [Vogan, Theorem 8.4(c)](https://math.mit.edu/~dav/assocvarunip.pdf#page=47) gives a compact-complex orbit in the graded support meeting the dense orbit of the annihilator variety. If a power of $I$ kills the graded module, its support point $e$ belongs to $\overline{\mathcal O}$. Every full isometry conjugate of $e$, hence the closure of their union, lies there. This gives the annihilator bound. The assertion does not require every compact-complex orbit in the intersection to occur.

[Vogan's Definition 5.21](https://math.mit.edu/~dav/assocvarunip.pdf#page=30) requires an inner adjoint action. A component reduction is needed for a disconnected classical group. The [dimension test](../../CombUnipotent/AC/WitnessDimension.lean) proves the witness from [three separate estimates](../../CombUnipotent/AC/DimensionInputs.lean). Dimensions refer throughout to independent linear projections on the same complex Lie dual.

1. In [#189](https://github.com/jiajunma/unipotentrepn/issues/189) take a [simple quotient](../../CombUnipotent/AC/SimpleGeneration.lean) $q:M\to E$ of the differentiated module. A finite-dimensional compact-stable space generates over $U(\mathfrak g)$ by simplicity and local finiteness. The kernels of all translates of the quotient map intersect in a proper subspace invariant under both actions, hence in zero. Write $T_k$ for the enveloping algebra automorphism induced by conjugation. [Covariance](../../CombUnipotent/AC/ActionCovariance.lean) gives $qK(k)u=T_k(u)qK(k)$ for every $u$. Surjectivity of $qK(k)$ gives one inclusion and separation gives the other in [the equality](../../CombUnipotent/AC/TranslateKernel.lean) $J_M=\bigcap_k T_k^{-1}J_E$. The following calculation [proves finiteness and the component formula](../../CombUnipotent/AC/FiniteTwists.lean). No compact action on $E$ enters it.

   * Let $H$ be the full isometry group. The functions $h\mapsto\det(h+g)$ for $g\in H$ have no common zero on $H$, since one can take $g=h$. Their ideal in the polynomial functions on the matrix space is finitely generated. Keep a finite subfamily generating it. Thus $H$ is covered by [finitely many translates of the Cayley chart](../../CombUnipotent/AC/FullChart.lean), given by $hg^{-1}$ having no eigenvalue $-1$.
   * For $u$ in a two-sided ideal $J$, test $T_{r(z)}u$ against a linear functional $\phi$ vanishing on $J$. Along the [rational Cayley path](../../CombUnipotent/AC/FullArc.lean) its initial value is zero. The derivative is $\phi(T_{r(z)}[\iota(r^{-1}r'),u])$. The [product calculation](../../CombUnipotent/AC/ArcDerivative.lean) only uses finite-dimensional spaces of operators of bounded order. In a Lie basis these derivatives are finite sums of functions of the same kind with coefficients analytic near zero. The new arguments are again in $J$. Induction gives [vanishing to every order](../../CombUnipotent/AC/RationalSystem.lean), simultaneously for all $u\in J$. Rationality gives vanishing at the endpoint. Linear separation and the inverse path give invariance. Thus on each translated chart $T_h^{-1}J=T_g^{-1}J$.
   * For a finite family the product argument below [identifies the variety of the intersection](../../CombUnipotent/AC/TranslateUnion.lean) with the union of the varieties of its members. Each $T_g$ preserves the PBW filtration. Under the degree-one substitution the unit symbol maps to itself. Equations therefore pull back under the dual of $\operatorname{Ad}(g)$. Applying the [same argument to the inverse](../../CombUnipotent/AC/TwistVariety.lean) gives equality. Thus $\operatorname{AV}(M)$ is the union of the images of $\operatorname{AV}(E)$ under $\xi\mapsto\xi\circ\operatorname{Ad}(k)$ with only finitely many distinct images.
2. The [top stratum for the full pair](../../CombUnipotent/AC/TopStratum.lean) in [#190](https://github.com/jiajunma/unipotentrepn/issues/190) follows from the [single-orbit theorem for primitive ideals](https://github.com/jiajunma/unipotentrepn/issues/140), still an input on this specific skew Lie algebra. Here are its hypotheses and the passage from a connected orbit to the required full stratum.

   * For [#203](https://github.com/jiajunma/unipotentrepn/issues/203) fix $0\ne v\in E$. The PBW spaces $U_n v$ are finite dimensional and cover $E$ by simplicity. A nonzero commuting operator is invertible by its kernel and image. If $T-a$ is invertible for every scalar $a$, write $w_a=(T-a)^{-1}v$. Fix $n$ and span the $w_a$ lying in $U_n v$. This span cannot contain $v$, since it would be a nonzero finite dimensional $T$-stable space, giving an eigenvalue of $T$. Project along $v$ fixing the span. The composite of $T$ followed by this projection has each such $a$ as an eigenvalue on the span. Thus each layer accounts for [only finitely many shifts](../../CombUnipotent/AC/ScalarShift.lean), contradicting uncountability. Some shift vanishes. Applied to the centre this gives [one algebra character and a primitive ideal over it](../../CombUnipotent/AC/CentralScalars.lean).
   * For [#204](https://github.com/jiajunma/unipotentrepn/issues/204) use $D(v,u)z=B(u,z)v-\epsilon B(v,z)u$. If a submodule of the defining representation contains $x\ne0$, it contains $x^\perp$. For dimension greater than two choose a nonzero vector perpendicular both to $x$ and to an arbitrary $y$. A second application includes $y$. In alternating type $D(y,y)x$ suffices when $B(y,x)\ne0$. A [faithful irreducible action](../../CombUnipotent/AC/NaturalAction.lean) gives central radical. For symmetric dimension at most two the elementary generators commute. This proves [reductivity](../../CombUnipotent/AC/ClassicalReductive.lean) including the zero space.
   * Apply #140 to obtain $\operatorname{AV}(E)=\overline O$ for a single inner nilpotent coadjoint orbit. For [#205](https://github.com/jiajunma/unipotentrepn/issues/205), identify the skew algebra with its dual by trace. On matrices, left multiplication by $X$ and right multiplication by $-X$ commute. The exponential of their sum acts by conjugation by $\exp X$. On the skew algebra the nilpotence of $\operatorname{ad}X$ truncates this series to the [finite exponential defining the inner group](../../CombUnipotent/AC/InnerMatrices.lean). Pullback on covectors is [inverse conjugation](../../CombUnipotent/AC/TraceIdentification.lean). Its output is skew by surjectivity of the restriction to the skew algebra.
   * Linear substitution [transports polynomial vanishing](../../CombUnipotent/AC/TraceClosure.lean). All characteristic polynomials on $O$ agree, and $0\in\overline O$ makes this common polynomial $t^{\dim V}$. By Cayley–Hamilton the matrices are nilpotent. The [saturation by the full isometry group](../../CombUnipotent/AC/OrbitMatrices.lean) is exactly the trace image of one Jordan stratum $P$, including both special orthogonal pieces when the partition is very even. Its closure contains $\operatorname{AV}(M)$ by step 1.
   * For [#206](https://github.com/jiajunma/unipotentrepn/issues/206), a linear pullback precomposes test coordinates. A finite union preserves a common upper bound on projection dimension by multiplying nonzero polynomial relations. Apply this to the [translates of the closed variety](../../CombUnipotent/AC/SaturatedVariety.lean) $\operatorname{AV}(E)$ under the full group. They have finite range by #189 and cover $P$ in trace coordinates. The surjection onto $E$ gives $\operatorname{Ann}(M)\subseteq\operatorname{Ann}(E)$. Thus $\dim P\le\dim\operatorname{AV}(E)\le\dim\operatorname{AV}(M)$.
3. Put $S=\operatorname{tr}(\operatorname{Supp}(\operatorname{gr}M)\,\cdot)$. It is [nonempty for a nonzero module](../../CombUnipotent/AC/SupportNonempty.lean). Indeed, if every graded term were zero, descent on the index would force every vector into $F_0=0$. On the finite type slice, absence of closed support would put $1$ in the radical of the annihilator of the nonzero graded module. The forward inclusion puts $S$ in the closure of $P$. The [growth estimate](https://github.com/jiajunma/unipotentrepn/issues/191) shows $\dim\operatorname{AV}(M)\le 2\dim S$ by [bounding each filtration piece](https://github.com/jiajunma/unipotentrepn/issues/195) and [detecting operators](https://github.com/jiajunma/unipotentrepn/issues/196) of PBW degree $n$ on a piece of index $an+b$. If $S$ misses $P$, the [strict boundary estimate](https://github.com/jiajunma/unipotentrepn/issues/192) gives $2\dim S<\dim P$. This contradicts the two weak inequalities. No estimate on the dimension of the empty set is needed.

**Growth for an arbitrary good filtration.** Fix the filtration used to define $S$ and let $d=\dim S$. Choose $b$ such that the generation recurrence holds for all indices at least $b$. Neither $d$ nor $b$ is imported from a different choice of filtration.

* For [#195](https://github.com/jiajunma/unipotentrepn/issues/195) let $L_n$ be the span of the first $n$ graded terms. Projection to the $(n+1)$st component modulo $F_n$ annihilates $L_n$ and detects the next homogeneous term. Thus [rank-nullity](../../CombUnipotent/AC/GradedTruncation.lean) gives $\dim L_n=\dim F_n$, starting at zero. Choose a basis of $L_b$. Polynomials of degree at most $n$ applied to this finite family [span a space containing $L_n$](../../CombUnipotent/AC/SymbolGeneration.lean). In the induction, vectors from the old layer give zero in the new term.
* Use the basis and extensions from the forward implication. The contraction of the graded annihilator to the finite polynomial ring cuts out [exactly the same support](../../CombUnipotent/AC/FiniteSupport.lean). Any $d+1$ distinct coordinates satisfy a nonzero polynomial equation there, since every one of these coordinates is a linear projection on the trace dual. Apply the [uniform monomial count](../../CombUnipotent/Annihilator/NormalImages.lean) from [#142](https://github.com/jiajunma/unipotentrepn/issues/142) with a common threshold for all the chosen basis vectors. This proves [$\dim F_n\le C(n+1)^d$](../../CombUnipotent/AC/HilbertGrowth.lean), even for the zero module.
* For [#196](https://github.com/jiajunma/unipotentrepn/issues/196) choose $r$ spanning letters of the skew algebra, each central or of cube zero in the defining representation. Indeed $D(v,w)z=B(w,z)v-\epsilon B(v,z)w$ [span by contraction](../../CombUnipotent/AC/SkewGenerators.lean). In alternating type polarize $D(v,v)$, which has square zero. In symmetric type use an orthogonal basis. With distinct indices $i,j$ and a [third index](../../CombUnipotent/AC/OrthogonalThird.lean) $k$, make $e_i\pm c e_k$ isotropic. Both are orthogonal to $e_j$, hence $D(e_i\pm c e_k,e_j)$ have cube zero. Average these two operators. If there is no third index the skew algebra is abelian.
* Each letter acts by a commutator with fifth power zero on Lie generators. The [product rule](../../CombUnipotent/Annihilator/IterDegree.lean) gives vanishing on $U_n$ after $4n+1$ repetitions of that letter. Different letters need not commute. [Interchanging neighbours](../../CombUnipotent/AC/CommutatorSwap.lean) changes an iterated commutator by a linear combination of shorter ones. By induction, tests on words of length at most $4rn$ suffice. Every longer word contains a letter more than $4n$ times, which can be [moved to the front](../../CombUnipotent/AC/RepeatedLetter.lean).
* Suppose $u\in U_n$ annihilates $F_{4rn+b}$. For $v\in F_b$ all commutators of $u$ of length at most $4rn$ kill $v$, by expansion. Use the preceding argument in the kernel of evaluation at $v$. Thus every iterated commutator kills $v$. Move $u$ across the letters of any word to see that $u$ kills the word applied to $v$. The [space of vectors passing all these tests](../../CombUnipotent/AC/AllWords.lean) is Lie stable and contains $F_b$, hence equals $M$. This [proves detection](../../CombUnipotent/AC/LinearDetection.lean).
* The image of $U_n$ in $U/J_M$ therefore has dimension at most $\dim F_{4rn+b}\dim F_{4rn+b+n}$. This gives growth of degree at most $2d$. The [PBW projection theorem](../../CombUnipotent/Annihilator/ActualProjection.lean) yields the [required dimension bound](../../CombUnipotent/AC/DimensionGrowth.lean).

**Strict inequality on a nonempty boundary subset.** [#192](https://github.com/jiajunma/unipotentrepn/issues/192) requires all components of a full stratum. Use [polynomial tests](../../CombUnipotent/AC/OrbitTests.lean) on matrices. A family of tests is dominant on a set if it satisfies no nonzero polynomial relation there. The test bound counts arbitrary polynomial tests, while dimension is defined with linear tests on the Lie dual. [The reduction](../../CombUnipotent/AC/CompactRank.lean) needs just the group test bound [#211](https://github.com/jiajunma/unipotentrepn/issues/211) and the tangent coordinate assertions [#212](https://github.com/jiajunma/unipotentrepn/issues/212), for the original grading and the trivial grading. [Both estimates are proved](../../CombUnipotent/AC/CartanEstimate.lean). In particular they apply to every component of the orthogonal group.

* For #211 [cover the group by finitely many translated Cayley charts](../../CombUnipotent/AC/CayleyParameters.lean). Around a fixed $t$ use $g=yt^{-1}$ with $1+g$ invertible. Then $u=(g-1)(1+g)^{-1}$ is skew, commutes with the grading and satisfies $(1-u)y=(1+u)t$. The adjugate expresses [every linear coordinate of $y$ as a ratio](../../CombUnipotent/AC/GroupBound.lean) in $k=\dim\mathfrak k$ parameters with nonzero denominator. The same holds for polynomial tests. Dominance holds on at least one chart since otherwise the product of finitely many nonzero relations would vanish everywhere. On this chart put the $n$ tests over a [common denominator](../../CombUnipotent/AC/RationalTests.lean) $q$ with numerators $p_i$. The polynomial map $(s,u)\mapsto(sq(u),s p_1(u),\ldots,s p_n(u))$ has dominant image. Indeed the image contains every $(r,r f(y))$. For each $r$ a relation vanishes at $(r,r w)$ for every $w$ by dominance of $f$. After multiplication by the first coordinate it vanishes everywhere, so the original relation is zero. [Transcendence degree](../../CombUnipotent/AC/IndependentTests.lean) gives $n+1\le k+1$, including the case of no tests.
* For #212 let all coordinate velocities at $b$ occur along actual curves. If $p$ is a nonzero relation then $p(b+t w)$ is nonzero as a polynomial in $(t,w)$ by evaluation at $t=1$. [Cancel the highest power of $t$](../../CombUnipotent/AC/VelocityTest.lean), leaving a polynomial whose specialization at $t=0$ is nonzero. Substitute $w=(f(c(t))-b)/t$ along a curve for $t\ne 0$. The result vanishes. Taking the limit gives zero at every velocity, a contradiction. For $gK_x$, [translate the stabilizer curves](../../CombUnipotent/AC/ActualCurves.lean) with velocities $a\in\mathfrak k_x$, obtaining $ga$. For $Kx$ use the stabilizer of zero. Inversion is the bilinear adjoint on the group, so velocity $-a$ gives $[x,a]$ under conjugation. [Extend coordinates](../../CombUnipotent/AC/TangentTests.lean) from the image of this commutator and represent them by the perfect trace pairing on $\mathfrak g$. Thus the required independent tests really are linear projections of the Lie dual.

1. Every boundary point is nilpotent with a uniform exponent given by the number of columns. For $x\in\mathfrak p$ record the dimensions in both gradings of $\ker x\cap\operatorname{im}x^j$ up to this exponent. Consecutive differences recover all row lengths and end signs. The [graded classification](../../CombUnipotent/Analysis/IntegralMarkOrbitClassify.lean) implies that equality of these tuples gives conjugacy by $K_{\mathbb C}$. For [#209](https://github.com/jiajunma/unipotentrepn/issues/209) [choose one representative](../../CombUnipotent/AC/FinitePieces.lean) of each attained array in the subset itself. No stability is required.
2. At such an $x$, the two blocks of $\operatorname{ad}x$ are negative transposes for the [perfect trace pairings](../../CombUnipotent/AC/TraceBlocks.lean). Their images are in complementary summands. Hence [the full tangent rank is twice the compact tangent rank](../../CombUnipotent/AC/TangentRank.lean), proving [#210](https://github.com/jiajunma/unipotentrepn/issues/210).
3. For [#213](https://github.com/jiajunma/unipotentrepn/issues/213) write $K=K_{\mathbb C}$ and let $U=\mathfrak k_x$. Pull dominant polynomial tests on $Kx$ back along [polynomial conjugation](../../CombUnipotent/AC/TestConjugate.lean). There is a [finite family](../../CombUnipotent/AC/FiniteCharts.lean) of projections $l$ from matrices to $U$ such that some $l$ restricts to an isomorphism on $gU$ for each $g\in K$. Indeed one can choose a left inverse to $u\mapsto gu$ at each $g$ and extract a finite cover by nonvanishing determinants. [Multiply relations](../../CombUnipotent/AC/JointTests.lean) to see that the orbit tests remain dominant on at least one piece of this cover. Each fibre over a value on this piece contains the translate $gK_x$. By #212 the coordinates of the chosen $l$ are dominant on that translate. A joint relation now vanishes for all values of the extra coordinates at each such base value, hence for every base value as well. By #211 the total number of coordinates is at most $\dim\mathfrak k$. [Subtract $\dim U$](../../CombUnipotent/AC/TestUpper.lean) by rank-nullity. The resulting test bound is the commutator rank. This bounds the projection dimension from above by [linear trace tests](../../CombUnipotent/AC/OrbitProjection.lean). The matching lower bound is the other part of #212. Changing to the trivial grading preserves the complex bilinear form and gives the full isometry orbit formula.
4. For [#214](https://github.com/jiajunma/unipotentrepn/issues/214) [cover the full orbit](../../CombUnipotent/AC/BoundaryCover.lean) $P$ by finitely many principal opens defined by products of maximal minors of powers. Each product vanishes on the entire boundary. Suppose $n\ge d=\dim P$ linear coordinates project a nonempty boundary subset densely. Adjoin one such product as a first coordinate. By step 3 there is a nonzero polynomial relation on $P$. [Cancel all powers](../../CombUnipotent/AC/CancelTest.lean) of the new variable, leaving a relation valid on that principal open with nonzero specialization at zero. [Multiply these new relations](../../CombUnipotent/AC/BoundaryRelation.lean) after substitution. The product vanishes on $P$, hence also on its closure. On the boundary this gives a nonzero polynomial relation on the original $n$ coordinates, a contradiction. Since the empty family is dominant on every nonempty subset, the argument also excludes $d=0$.
5. Each full orbit of a representative lies in the boundary by invariance and continuity of conjugation. Apply [strict drop](../../CombUnipotent/AC/DimensionDrop.lean) to each such orbit and steps 2 and 3 to the corresponding compact complex orbit. The [finite union bound](../../CombUnipotent/AC/DualUnions.lean) proves the [strict inequality for the subset](../../CombUnipotent/AC/HalfDimension.lean).

For an exact sequence with submodule $U$ and quotient $V$,
$$
J_U J_V\subseteq J_M\subseteq J_U\cap J_V.
$$
The product of the two symbol ideals lies in $\operatorname{gr}J_M$, by multiplicativity of the PBW filtration. The opposite inclusions into each symbol ideal follow by restriction of filtration. The [union formula](../../CombUnipotent/AC/HCAnnihilator.lean) follows without finite length. Indeed the arrows intertwine all enveloping operators by induction from the Lie generators. If a point fails the two outside systems, choose one nonvanishing leading symbol from each. Their product also fails the middle system. The corresponding calculation on the graded side needs a strict sequence.

**The induced filtrations ([#149](https://github.com/jiajunma/unipotentrepn/issues/149)).** Take any [short exact sequence](../../CombUnipotent/AC/HCSequence.lean) $0\to U\xrightarrow{j}M\xrightarrow{q}V\to0$ of algebraic modules for both actions. An invariant subspace gives such a sequence. For the [submodule](../../CombUnipotent/AC/HCSubmodule.lean) choose a linear retraction to restrict the two polynomial coefficient vectors and extend each scalar differential test. For the [quotient](../../CombUnipotent/AC/HCQuotient.lean) project the coefficient vectors and pull back a scalar test. In both cases use exactly the original compact paths. Images by $j$ and preimages by $q$ preserve strict inclusion, hence [both chain conditions pass to the outside terms](../../CombUnipotent/AC/HCInheritance.lean).

1. Put $A_i=j^{-1}F_i$ and $B_i=q(F_i)$. Each is an exhaustive compact-stable filtration by finite-dimensional spaces. The intertwining equalities for the Lie operators show that the induced maps on finite sequences of representatives commute with every symbol, hence are polynomial-linear. They commute with the entire compact cover.
2. A class represented by $x\in F_i$ mapping to zero has $q(x)=q(y)$ for some $y\in F_{i-1}$. Then $x-y$ is in $F_i\cap\ker q=j(A_i)$. This is the [kernel calculation](../../CombUnipotent/AC/HCStrict.lean). If $j(x)\in F_{i-1}$ then $x\in A_{i-1}$, proving injectivity. Lift a finite set of representatives degree by degree to prove surjectivity. The initial piece is zero.
3. The middle graded module is Noetherian by AC01 and the finite set of trace directions. The submodule and quotient in [the graded sequence](../../CombUnipotent/AC/HCSymbols.lean) are finitely generated. AC01 now proves [both eventual recurrences](../../CombUnipotent/AC/HCInduced.lean). In particular the induced filtrations are good even when there is no splitting for the actions.

Graded supports therefore take unions as well. In fact [the same power](../../CombUnipotent/AC/SupportSequence.lean) kills both outside terms. Use the ascending chain condition to choose a maximal proper submodule for **both** actions. The quotient is [simple for the full pair](../../CombUnipotent/AC/HCIrreducible.lean). Apply [the witness](../../CombUnipotent/AC/DenseWitness.lean) to that quotient with its image filtration. By the power bound its witness is in the proposed closure. Each rank on the entire witness stratum is attained there, so AC09 [places the stratum closure](../../CombUnipotent/AC/SimpleSupport.lean) inside the proposed closure. For the submodule apply the induction hypothesis with the intersection filtration. This [induction](../../CombUnipotent/AC/HCComposition.lean) terminates by strict descent of the images in the original module. In the zero case the unit kills the module and the PBW variety is empty. The union formula finishes [the reverse implication given the witness](../../CombUnipotent/AC/SupportInduction.lean).

[#49](https://github.com/jiajunma/unipotentrepn/issues/49) tracks the full comparison [`VoganComparison`](../../CombUnipotent/AC/Annihilator.lean). Once the power bound holds, the same exact sequence gives [additivity in the stabilizer and complex orbit bundle groups](../../CombUnipotent/AC/HCExactCycles.lean) by AC06. Apply AC07 separately to change either outer filtration. The [statement starting with the PBW bound](../../CombUnipotent/AC/HCBoundedCycles.lean) uses only the forward implication and the union formula. It needs no witness.

### AC06. Top fibres and additivity

**Which algebra acts in Definition 8.1 ([#171](https://github.com/jiajunma/unipotentrepn/issues/171)).** Write $P$ for the ambient polynomial ring and $R=P/I(\mathfrak p)$ for [the affine coordinate algebra](../../CombUnipotent/AC/SliceAlgebra.lean). A variable $X_u$ is indexed by an arbitrary linear form on the matrix space. Before passing to the quotient, distinct indices label independent variables. An infinite orbit of indices therefore spans an infinite-dimensional space of variables. In $R$ the map $u\mapsto [X_u]$ is linear by evaluation. A basis supplies finitely many generators. Conversely, composing a character of $R$ with this linear map gives a matrix by biduality. Linear forms vanishing on $\mathfrak p$ show that the matrix lies there. Agreement on the generators proves [the identification of all points](../../CombUnipotent/AC/SlicePoints.lean).

For the cover action use $(gf)(x)=f(g^{-1}xg)$. On a linear form, substitution is bilinear in the matrix of $g$ and its inverse, which is regular by the form. Passing through the linear map to $R$ and taking sums and products proves [local finiteness and regularity](../../CombUnipotent/AC/SliceRegular.lean). The [tensor condition](../../CombUnipotent/AC/Equivariant.lean) on $R\otimes_{\mathbf C}N\to N$ says precisely that $g(fv)=(gf)(gv)$, by linearity and pure tensors. Lift $f$ to $P$ to get [the polynomial compatibility condition](../../CombUnipotent/AC/SliceEquivariant.lean). Conversely $I(\mathfrak p)N=0$ makes each lift act independently of the representative. Generators are unchanged and the annihilator pulls back, so [each exponent](../../CombUnipotent/AC/SliceDescent.lean) gives the same test on either ring. For an occurring shape, AC08 identifies the orbit ideal in this calculation. Thus [the domain of the cycle construction](../../CombUnipotent/AC/AffineBound.lean) consists of precisely the finite equivariant $R$-modules satisfying the power bound.

For $N$ finite over $R$ with $I^m N=0$ write $N_i=I^i N/I^{i+1}N$. Use one representative $e$ of **each** $K_\mathbf C$-orbit in $\mathcal O\cap\mathfrak p$. The value in the direct sum of representation groups is
$$
\operatorname{AC}_{\mathcal O}(N)=
  \sum_{0\le i<m}\ \sum_e
   [\,\mathbf C_e\otimes_R N_i\,]_{K_{\mathbf C,e}}.
$$
The stabilizer includes the kernel of the cover. Only after taking this class may one forget the representation and keep its dimension. A zero module, an empty list of representatives and an exponent zero all give the zero class. The cyclic module $\mathbf C[x]/(x^2)$ at $x=0$ illustrates why taking just the first fibre gives the wrong multiplicity.

For a module killed by $I$, restriction to each open orbit is locally free. Indeed choose a nonempty open set of freeness on that orbit by generic freeness and translate it over the orbit. In an exact sequence the restricted quotient is locally free, so taking fibres there is exact. For a general bounded module, any finite filtration whose quotients are killed by $I$ gives the same sum. To compare two filtrations, refine by images of intersections. For decreasing filtrations $U_i,V_j$, the common pieces are
$$
(U_i\cap V_j)/((U_{i+1}\cap V_j)+(U_i\cap V_{j+1})).
$$
All are equivariant and killed by $I$. Use the reduced additivity on each refinement. Now induce a filtration on the submodule and on the quotient of the original exact sequence. Summing the exact sequences of pieces proves additivity. This proof does not require the $I$-adic graded functor to be exact. The [Lean induction](../../CombUnipotent/Analysis/IntegralCycleAdditive.lean) uses just the first step. For $0\to L\to N\to P\to 0$ put $U=L\cap IN$. The sequences for $IN\to IP$ and $N/IN\to P/IP$ have respective kernels $U$ and $L/U$. The discrepancy $U/IL$ between these terms and the ones used in computing the class of $L$ is killed by $I$. Additivity on reduced modules and induction on $m$ give
$$
C(U)=C(IL)+C(U/IL),\qquad
C(L/IL)=C(U/IL)+C(L/U).
$$
Thus $C(U)+C(L/U)=C(L)$, as needed. This accounts for the possibility $IL\subsetneq L\cap IN$.

For the whole classical cover, [`Mixed.local_iff`](../../CombUnipotent/AC/LocalAction.lean) proves the equivalence between a locally finite action with regular coefficients and the two polynomial vectors in AC04. In one direction the monomial expansion bounds the orbit span. In the other take a basis of this span, extend the coordinate forms to the whole space, multiply by the vacuum and use the even and odd expansion in AC16. Linear retractions and lifts pass the two polynomials to the [submodule and quotient](../../CombUnipotent/AC/Rational.lean). For [a finite module on the slice](../../CombUnipotent/AC/SliceModules.lean), the action of every formal variable reduces to a linear combination of a finite basis of variables. This supplies Noetherianity even in the redundant polynomial presentation. The [fibre actions](../../CombUnipotent/AC/Reduced.lean) give positive classes and satisfy the exact sequence relations in the full stabilizer group. Apply the induction above to obtain [`Mixed.classes`](../../CombUnipotent/AC/CycleData.lean). The [sum over all layers](../../CombUnipotent/AC/LayerReading.lean) computes its value for any killing exponent. On a matching module the two constructions agree layer by layer.

**Ordinary fibres as bundles.** Let $\Phi$ take the [class of an algebraic equivariant bundle](../../CombUnipotent/Homogeneous/ClassicalClasses.lean) on an orbit to its fibre representation at $e$. This is an ordered isomorphism on the integral groups by [#131](https://github.com/jiajunma/unipotentrepn/issues/131). To see what its inverse does here, write $r_y$ for a representative of a coset $y$ of the stabilizer. If $A$ is the fibre at $e$, the map
$$
N_{r_y e}\longrightarrow A,\qquad [x]\longmapsto[r_y^{-1}x]
$$
is defined by semilinearity and inverted by $r_y$. In these coordinates $g$ acts from $y$ to $gy$ by $r_{gy}^{-1}gr_y$ on $A$. This checks [the action at every point](../../CombUnipotent/AC/BundleFibre.lean). The associated bundle has algebraic local frames from the quotient construction. The $r_y$ only label fibres, and no algebraic section is presumed.

In the complex group of §4 write $j(x)=1\otimes\Phi^{-1}(x)$. Its positive monoid comprises images of actual integral classes. [Apply $j$](../../CombUnipotent/AC/BundleCycle.lean) to the formula above. It gives [the sum of the actual bundles](../../CombUnipotent/AC/BundleLayers.lean) over every layer and representative, with no choice of a distinguished character. Since $j$ is additive it also gives [additivity and independence](../../CombUnipotent/AC/BundleExact.lean) from AC06 and AC07, and carries the tensor identity in AC15 to the same group.

### AC07. Independence of the good filtration

Fix the same Lie action and compact group action on $M$. For two good filtrations $F,G$ put
$$
U_k=\bigoplus_i\frac{(F_i\cap G_{i+k})+F_{i-1}}{F_{i-1}}
\ \subseteq\ \operatorname{gr}_F M,\qquad
V_l=U_l(G,F).
$$
These are increasing graded submodules. A degree-one symbol raises both indices by one and hence preserves the shift. A compact group element preserves both indices. Projecting from $F_i\cap G_{i+k}$ on both sides gives the isomorphism
$$
U_k/U_{k-1}\simeq V_{-k}/V_{-k-1}
$$
after forgetting a degree shift. Both kernels in the common numerator equal $(F_{i-1}\cap G_{i+k})+(F_i\cap G_{i+k-1})$. The same actions on $M$ intertwine the projections.

Every class uses finitely many degrees, so exhaustivity gives $\bigcup_k U_k=\operatorname{gr}_F M$. Choose a common upper shift for finitely many generators. Do this in both directions to find $U_a=\operatorname{gr}_F M$ and $V_b=\operatorname{gr}_G M$. The opposite pieces then give $U_{-b-1}=V_{-a-1}=0$. If $I^m$ kills $\operatorname{gr}_F M$, it lowers $V_l$ by one step. Hence $I^{m\max(0,a+b+1)}$ kills $\operatorname{gr}_G M$. By AC06,
$$
\operatorname{AC}(U_k)+\operatorname{AC}(V_{-k-1})
$$
is unchanged when $k$ decreases by one. Evaluate at $a$ and $-b-1$ to obtain equality. The [algebraic comparison](../../CombUnipotent/AC/Independence.lean) uses the relation and exact quotient of [`IntegralCompareExact`](../../CombUnipotent/Analysis/IntegralCompareExact.lean). It uses exhaustivity of the whole algebraic module in place of the compact-finite vector condition in [the analytic version](../../CombUnipotent/Analysis/IntegralCompareValues.lean). The proof of the telescoping identity works for any valid equivariant additive reading. Apply it to [`Mixed.independent`](../../CombUnipotent/AC/MixedClass.lean). Both associated graded modules are Noetherian with rational actions by AC01. There is no restriction on the two characters of the covering kernel.

## Rank geometry and regular descent

### AC08. Which closure is used

Let $\lambda$ be a row partition and $c_1,c_2,\ldots$ its columns, extended by zeros. Put $r_j=\sum_{i>j}c_i$ for $j\ge0$. Write $S_\lambda$ for the skew matrices with ranks $\operatorname{rank}x^j=r_j$ for all $j$. Assume it occurs. Classification of complex nilpotent isometries identifies it with one orbit of the full group. In even orthogonal type the convention matters for very even partitions. The minors of $x^j$ are polynomial in $x$, so the closure is contained in the rank locus defined by $\le r_j$. Every point of that locus is nilpotent, since eventually $r_j=0$.

For any $k$, the sum of the first $k$ rows of $\lambda$ is
$$
\sum_i\min(k,c_i)=\min_{j\ge0}(kj+r_j).
$$
Cut after the columns of height greater than $k$ to attain equality. Thus all rank inequalities imply row dominance. In the orthogonal case positive even parts must have even multiplicity, and in the symplectic case odd parts must have even multiplicity. The interval of admissible partitions is finite. Refine a comparison into covers in that interval. The forward implications in [sun123zxy's library, revision `e67911d`](https://github.com/sun123zxy/nilpotent-orbit-classical-formalization/tree/e67911d33af1f99cc17c6c583ff34a138d13c262) imply that each cover is one of the five changes below. See the [port, provenance and Mathlib changes](../../CombUnipotent/ClassicalDominance/README.md). We need no converse about which changes are covers. [`Rows.generation`](../../CombUnipotent/AC/Generation.lean) and [`Rows.closure_of_degenerations`](../../CombUnipotent/AC/Closure.lean) reduce [#39](https://github.com/jiajunma/unipotentrepn/issues/39) to [#52](https://github.com/jiajunma/unipotentrepn/issues/52). The geometric statement is the full-group closure theorem of [Kraft–Procesi, pp. 547–548](https://www.math.utah.edu/~ptrapa/math-library/kraft-procesi/kraft-procesi.pdf#page=10).

### AC09. Realizing one change of rows

[The specialization statement](../../CombUnipotent/AC/Rows.lean) fixes the form throughout. Here is a direct construction in the original row lengths. Count the common rows with multiplicities and keep the zero padding. Remove only the designated active indices. In each shape a prohibited positive length among the removed rows occurs in pairs. The unchanged rows therefore satisfy the same parity rule. They can be carried along by an orthogonal sum with a constant shift. The [rank calculation](../../CombUnipotent/AC/Profile.lean) uses
$$
\operatorname{rank}X^j=\sum_{r\in\lambda}\max(r-j,0).
$$
In particular any zero row contributes zero in every power. The right side counts boxes to the right of the first $j$ columns.

For each special row of length $n$ take a chain $e_n\mapsto\cdots\mapsto e_1\mapsto0$ for a shift $D$. Write $f=e$ for a single nondegenerate chain or take a second chain $f$ of the same length. Pair $e_i$ with $f_{n+1-i}$ by alternating signs along the antidiagonal and use the prescribed symmetry in the reverse direction. In the paired case each chain is isotropic. This is the [string model](../../CombUnipotent/Orbit/StringShift.lean) with multiplicity one or a hyperbolic plane. The Lean code indexes the bottom by zero. In this paragraph the bottom has index one.

| `Rows.Change` | Special rows | Generic rows | Conditions on special rows |
|---|---|---|---|
| `equalize` | $(n,n)$ | $(n+1,n-1)$ | The two rows are paired and their parity prohibits a single row. |
| `two` | $(n,m)$ | $(n+2,m-2)$ | Both rows are single, $n\ge m\ge2$. |
| `split` | $(n,m,m)$ | $(n+2,m-1,m-1)$ | The two short rows are paired, $n\ge m\ge1$. |
| `merge` | $(n,n,m)$ | $(n+1,n+1,m-2)$ | The two long rows are paired, $n\ge m\ge2$. |
| `paired` | $(n,n,m,m)$ | $(n+1,n+1,m-1,m-1)$ | Both pairs are isotropic, $n\ge m\ge1$. |

To certify a row of length $r>0$ it suffices to exhibit an end vector in $\ker T\cap\operatorname{im}T^{r-1}$, provided all the indicated end vectors are independent and the total length is the dimension. In fact the dimension of $\ker T\cap\operatorname{im}T^j$ is the drop in rank from power $j$ to power $j+1$. It is at least the number of indicated rows of length greater than $j$. These lower bounds already sum to the dimension, so every inequality is an equality and some power vanishes. In [Lean](../../CombUnipotent/AC/Chains.lean) one functional separates each end from all the later ends. This also works for zero lengths, which need no witness.

In the last four cases write $e,f$ for the long rows as above, $b,c$ for the short rows, with $b=c$ when the short row is single. Use the skew operator
$$
T_z x=D x+z\big(B(c_1,x)e_n-\varepsilon B(e_n,x)c_1\big).
$$
The two added terms cancel under the skew test since $B(y,x)=\varepsilon B(x,y)$ and $\varepsilon^2=1$. The only changes are extra arrows $b_m\mapsto t e_n$ and $f_1\mapsto u c_1$. Both $t$ and $u$ are nonzero constant multiples of $z$. The formulas below are for $z\ne0$.

* The first changed chain satisfies $T_z^n b_m=t e_1$, since $n\ge m$. For a single long row one more application gives $tu c_1$. For a long pair the two $n$th powers on $b_m,f_n$ give $t e_1,u c_1$. These account for the first one or two generic rows.
* Let $r=m-2$ for a single short row and $r=m-1$ for a short pair. If $r>0$, the vectors $u c_{i+1}-f_i$, $1\le i\le r$, form a chain. In the single case this stops below the altered top $b_m=c_m$. For the paired case the $c$-row has no altered top. In that case $b_1,\ldots,b_{m-1}$ also form an unchanged chain.
* The end $u c_2-f_1$ is distinguished by the $f_1$ coordinate. The other ends are distinct coordinate vectors among $b_1,e_1,c_1$, omitting $b_1$ for a single short row and $e_1$ for a single long row. This proves independence, and the lengths in each line of the table sum to the correct dimension.

For `equalize` take the same skew operator with $c_1=e_1$. The two added arrows run from $f_n$ to $e_n$ and from $f_1$ to $e_1$. The antidiagonal signs and $\varepsilon=-(-1)^{n-1}$ give them the same coefficient $t$. Thus $T_z^n f_n=2t e_1$, including $n=1$ when the two arrows coincide. For $n>1$ the vectors $f_i-t e_{i+1}$ for $1\le i<n$ form the other chain, with end independent of $e_1$. This proves the first line.

Finally use the full isometry classification to move the special member of the [line](../../CombUnipotent/AC/Family.lean) to any specified member of the smaller stratum. The same isometry transports its direction. Every polynomial nonzero at the special member is nonzero at some other point on the line, since its restriction has only finitely many roots. This gives the required Zariski closure directly, including both special orthogonal components. The [skew direction and constant summands](../../CombUnipotent/AC/SkewLine.lean), [equal pair](../../CombUnipotent/AC/Equalize.lean), [joined chains](../../CombUnipotent/AC/Join.lean) and [independent ends](../../CombUnipotent/AC/JoinedRanks.lean) give [`Rows.degenerations`](../../CombUnipotent/AC/Degenerate.lean) for all five cases. Compose these specializations along the chain of AC08. At each step monotonicity and idempotence of Zariski closure give the inclusion needed for the next step. This proves [`closure_order` and `closure_eq`](../../CombUnipotent/AC/Boundary.lean).

### AC10. The image of the full moment map

Let $N=\dim W$, $N'=\dim V$, $d=N'-r_1$. The regular range of 8.6 is $d=0$ or $d>0$ with $c_1=c_2$. The descended columns are $(c_2+d,c_3,\ldots)$, adding $d$ to an empty tail if needed. Denote their ranks by $r'_0=N'$ and $r'_j=r_{j+1}$ for $j\ge1$. In the **full** space $\operatorname{Hom}(W,V)$ put $x=f^* f$, $y=ff^*$. Both are skew. The identity $x^{j+1}=f^* y^j f$ gives all required bounds for powers at least two if $y$ satisfies its rank bounds. In degree one use $\operatorname{rank}x\le N'$ for $d=0$. For positive excess,
$$
2\operatorname{rank}x\le N+\operatorname{rank} x^2
\le N+r_2=2r_1
$$
by the Sylvester inequality and $c_1=c_2$.

Conversely, if $x$ is in the target rank locus, on $W/\ker x$ use the nondegenerate form $([u],[v])\mapsto B_W(u,xv)$. Its symmetry is opposite to that on $W$. Its dimension is $\operatorname{rank}x\le r_1\le N'$, so it embeds isometrically in $V$. Compose the quotient map with this embedding. Then $x=f^* f$, $\ker f=\ker x$ and $\operatorname{im}f^*=\operatorname{im}x$. It follows from $y^j=f x^{j-1}f^*$ that $\operatorname{rank}y^j=\operatorname{rank}x^{j+1}$ for $j\ge1$. This proves [`rank_image`](../../CombUnipotent/AC/Orbit.lean). With the two closure identifications it gives the equality in [8.7](../../CombUnipotent/AC/Boundary.lean). For the forward inclusion alone, the source needs only the minors and the target needs the reverse closure inclusion. Compare [Daszkiewicz–Kraśkiewicz–Przebinda, Theorems 5.2 and 5.6](https://tomasz.przebinda.com/nilpotent_orbits_complex_1997.pdf).

### AC11. The open joint stratum

Suppose $x$ has exactly the target type and $y$ satisfies the source bounds. For zero excess $f$ is onto by its rank. Otherwise Sylvester gives
$$
2\operatorname{rank}f\le N+\operatorname{rank}(ff^*)\le N+r_2=2r_1.
$$
Since $\operatorname{rank}x=r_1$, this forces $\ker f=\ker x$. Equivalently $\operatorname{im}f$ is nondegenerate. The reverse-rank calculation in AC10 now gives exactly the source type. At a fixed $x$, two such maps identify the same quotient with nondegenerate subspaces of $V$. Extend their isometry by Witt's theorem. Vary $x$ in its full orbit to get nonemptiness and transitivity for the entire joint stratum. The open-set equality in 8.9 follows by excluding $\overline{\mathcal O}\setminus\mathcal O$ on the target and using the forward inclusion of AC10. In this argument one uses the skew specializations for the target only. On the source, containment in the rank locus already follows from closed minors.

On the polarized space the isometry must also respect the grading. The kernels and the two images are graded. Extend the isometry on their images by the graded complement construction. This gives one source compact-complex orbit **if** the fibre over the chosen target is nonempty. Full Hom nonemptiness alone would not show this for an individual slice orbit.

### AC12. Transport the thickened support

The precise premise in 8.5 is $M'^{-1}\overline{\mathcal O'}\subseteq M^{-1}\overline{\mathcal O}$ on all of Hom. Restrict to $X$ and write $I',I$ for the two radical slice ideals. For every $p\in I$, its pullback vanishes wherever $I'A$ vanishes. Indeed skewness, membership in the slice and all equations of the source closure hold there. By the Nullstellensatz $IA\subseteq\sqrt{I'A}$. Choose finitely many generators of $IA$ in the finite-variable ring $A$. If their powers $e_j\ge1$ lie in $I'A$, take $\ell=1+\sum_j(e_j-1)$. Every monomial of that degree contains one such power. Thus
$$
I^\ell A\subseteq I'A,\qquad
(I')^m N=0\quad\Longrightarrow\quad
I^{\ell m}(A\otimes_{R'}N)=0 .
$$
The same bound holds on any $R$-linear quotient, in particular the coinvariants and the graded image of AC03. [`Model.transport`](../../CombUnipotent/AC/Ideal.lean) uses the slice ideals directly. Applying AC10 to the forward inclusion gives [8.8](../../CombUnipotent/AC/Open.lean) for the commutative lift. In detail, choose a basis of the actual polarization. Its coordinate isomorphism followed by inclusion supplies $\beta$, and the adjoint composed with $\beta$ supplies $\alpha$. The two pullbacks are precisely the two algebra maps in `polarized_coordinates`. The source stratum occurs by AC11. Replace both slice ideals by their rank presentations. The same exponent argument now applies for any compact action on the tensor product, including the vacuum twist.

The second and third assertions of **8.5** concern representations. For the second, the [realized bound](../../CombUnipotent/AC/Length.lean) applies the proved forward implication of AC05 to the source and the conditional converse to the target, provided the algebraic lift is of finite length and carries the specified action. The [finite length question](https://github.com/jiajunma/unipotentrepn/issues/50) is independent of good filtration and of the [smooth quotient](https://github.com/jiajunma/unipotentrepn/issues/26).

## Scheme fibres and the reduced comparison

### AC13. A tangent test with a possible cokernel

For 8.18 choose an affine neighbourhood of the given point in the target and an affine open of its inverse image. Write $f^*:B\to A$ and $p:B\to\mathbf C$. Put $I=A f^*(\ker p)$, $D=A/I$, $J=\sqrt{0_D}$ and $C=D/J=A/\sqrt I$. A tangent at a closed point $x$ is a complex-linear derivation into $\mathbf C$ with product law $d(ab)=x(a)d(b)+x(b)d(a)$. Suppose $x f^*=p$. The kernel of $df$ consists of the derivations killing $f^*(B)$, equivalently those killing $I$. Indeed $f^*b-p(b)$ belongs to $I$, the derivation kills constants and $x(I)=0$. The tangent space of the reduced fibre consists of those killing $\sqrt I$. If $I$ is radical the two spaces agree. Exactness in (8.4) compares the spaces only in the **middle**.

For the converse $D$ is Noetherian and $J$ nilpotent. Smoothness of $C$ gives a complex algebra section $s:C\to D$ of the quotient $q$ by formal smoothness. If $J\ne0$, choose a simple quotient of the nonzero finite $D$-module $J$. It is $D/\mathfrak m=\mathbf C$ for a closed point $y$ by the weak Nullstellensatz. Write $\ell:J\to\mathbf C$ for this quotient. Then $\ell(au)=y(a)\ell(u)$ and $y(J)=0$, so $\ell$ kills $J^2$. Set $r(a)=a-s(q(a))$. The identity
$$
r(ab)=a\,r(b)+s(q(b))\,r(a)
$$
gives the Leibniz rule at $y$ for $d=\ell\circ r$ since $y(s(q(b)))=y(b)$. Its restriction to $J$ is $\ell$. Pulling back to $A$ gives a derivation at $x$ killing $I$ and taking value $1$ somewhere on $\sqrt I$, contradicting exactness. This also covers the empty fibre, for which $D=0$.

For a finite cover by principal opens $D(a)$, the new fibre ideal is $IA_a$ and $\sqrt{IA_a}=(\sqrt I)A_a$. An ideal is the intersection of the contractions of its extensions on this cover. Thus the local equalities imply $I=\sqrt I$ on the chart. This checks the criterion on arbitrary affine charts over the chosen neighbourhood. The result needs only a finite type source algebra and formal smoothness of the reduced fibre there. See [the direct implication](../../CombUnipotent/AC/Geometry.lean) and [the converse and principal covers](../../CombUnipotent/AC/Tangent.lean) in [#54](https://github.com/jiajunma/unipotentrepn/issues/54).

### AC14. Exactness at the polarized joint point

With $y=ff^*$ fixed, the full tangent map is $b\mapsto bf^*+fb^*$ and the orbit directions are $qf-fp$ with $p,q$ skew and $[q,y]=0$. Such directions are killed by differentiation. In the naive range $f^*$ is injective. For a kernel vector $b$ prescribe $p(f^*v)=b^*v$. The kernel identity makes this prescription skew on the subspace. Extend the corresponding bilinear form to a skew operator on the whole space and take adjoints. This yields $b=-fp$.

In the balanced case use $\ker f=\ker x\subseteq\operatorname{im}x$, where the inclusion follows from absence of length-one blocks. Project $V$ to $\ker f^*$ along $\operatorname{im}f$ by $P_0$. Then $-b^*P_0$ takes values in $\ker f$. Choose an inner inverse $u$ of $x$, meaning $xux=x$, and put $r=-fub^*P_0$. This map kills $\operatorname{im}f$, has image in $\operatorname{im}f\cap\ker y$ and satisfies $f^*r=-b^*P_0$. Hence $q=r-r^*$ commutes with $y$ and $b^*+f^*q$ vanishes on $\ker f^*$. Now $(b-qf)^*$ factors through $f^*$ and the same extension argument applies. See the [correction operator](../../CombUnipotent/Analysis/IntegralTangentCorrection.lean).

For 8.21 use the involutions $\operatorname{Ad}L,\operatorname{Ad}L'$ on the two acting Lie algebras, $b\mapsto i\delta L'bL^{-1}$ on the middle space and $-\operatorname{Ad}L'$ on the target. The corrected middle arrow fixes the polarization by AC02. Equivariance makes averaging by $(1+\sigma)/2$ exact on the fixed parts. The [Lean argument](../../CombUnipotent/Analysis/IntegralTangentPolar.lean) takes compact parts of $p,q$ directly. To allow $y$ to vary in its orbit, first subtract a source orbit direction lifting $[q,y]$. The remaining vector is in the fixed-fibre kernel. Thus the inverse image of the open source orbit has the expected tangent space at every joint point.

By AC11, off the target boundary the inverse image of the source closure has only joint points. Each homogeneous piece is smooth. The tangent test on local orbit charts gives reducedness. In Lean [Proposition 8.10](../../CombUnipotent/Analysis/IntegralInfinitesimalReduced.lean) has a direct proof with polynomial vector fields extending the tangent directions. At each top target take a product of minors nonzero there certifying the lower rank bounds. On this principal open the upper rank bounds force equality. The local Jacobian argument gives radicality of $I'A$ there. This direct proof can be used independently of the general converse in AC13.

### AC15. Restriction, base change and the first layer

Take $I'N=0$. Before taking compact coinvariants the module is a quotient of copies of $A/I'A$. On the principal opens in AC14, the pullback of $I$ vanishes on all points and hence in the reduced ring. Outside the target rank locus a polynomial in $I$ is nonzero, and AC12 annihilates the localized module. Thus away from the target boundary every section of $I\Theta_c(N)$ is locally zero. Equivalently for each point there and each such section $z$, a polynomial $d$ nonzero at the point satisfies $dz=0$. This is the [stalk calculation](../../CombUnipotent/AC/Restriction.lean). To see that the open set is exactly the one in 8.15, take $x\in\mathfrak p$. By AC09, $x$ is off the boundary precisely when satisfying all the rank bounds forces all the rank equalities at $x$. Thus [`descends_8_15`](../../CombUnipotent/AC/Open.lean) applies to the original orbit ideals. Descent passes to every target-linear quotient. For a general bounded module satisfying this property all higher layers have zero fibre on the top orbits. The first layer has the same top fibres as the original module because $I\subseteq\mathfrak m_e$. For [the zeroth layer](../../CombUnipotent/AC/Zeroth.lean), the map $[z]\mapsto[z]$ induced by $I^0N=N$ is an equivariant isomorphism onto the actual quotient $N/IN$. Use [`Mixed.collapse`](../../CombUnipotent/AC/Collapse.lean) and this identification to obtain [`Mixed.restrict_8_13`](../../CombUnipotent/AC/MixedClass.lean) with the original slice ideal, for either character or both. Under $(R/I)\otimes_R N\simeq N/IN$, the element $\bar p\otimes z$ goes to $[pz]$. Semilinearity sends this to $[(gp)(gz)]$, precisely the image of $\overline{gp}\otimes gz$. This gives [the tensor product statement](../../CombUnipotent/AC/MixedClass.lean) with the diagonal action. The conclusion is equality of classes. No vanishing of the whole module $IN$ on the boundary is required.

For a target representative $e$, tensor with $\mathbf C_e$ over $R$. Both the quotient by compact differences and this tensor product are cokernels. Hence
$$
\Theta_c(N)(e)=
\left(\left(A/(\mathfrak m_e A+I'A)\right)
\otimes_{R'/I'}N\otimes\zeta\right)_{K'_\mathbf C}.
$$
Here the equality means the canonical equivariant isomorphism. [Lemma 8.11](entries.tsv#L78) identifies this coordinate ring with the reduced fibre ring, including the zero ring for an empty fibre. This needs the fixed-fibre argument as well as the preceding open restriction. A quotient of a reduced ring by a point ideal need not be reduced.

### AC16. Evaluation and the stabilizer quotient

If the fibre over $e$ is nonempty, choose $f$ in it and put $e'=M'(f)$. Let $H_f$ be the subgroup of $K_\mathbf C\times K'_\mathbf C$ consisting of pairs $(k,g)$ with $gf=fk$, using the defining actions. Its projection to $K_{\mathbf C,e}$ is surjective by the fixed-fibre transitivity in AC11. Its kernel $L_f=\{g:gf=f\}$ is the preimage of the grading-preserving isometries of the nondegenerate complement of $\operatorname{im} f$. This is the reductive subgroup needed below. The stabilizers of $e,e'$ themselves can have nontrivial unipotent radicals.

For Lemma 8.14 take a transitive affine $K$-variety $Z$, its reduced finite type algebra $B$, a point $z$, and a finite equivariant $B$-module $N$. Write $q:N\to E=N/\mathfrak m_zN$ for the quotient. With the action on functions the two relevant maps satisfy
$$
p_g(b)=z(gb),\qquad V_g(x)=q(gx),\qquad V_g(bx)=p_g(b)V_g(x).
$$
Thus $p_g$ is the point $g^{-1}z$. The stabilizer acts on $E$ since it preserves $\mathfrak m_zN$. The following proof of [invariant evaluation](../../CombUnipotent/AC/Evaluation.lean) in [#53](https://github.com/jiajunma/unipotentrepn/issues/53) also works when $Z$ is disconnected.

* Let $C$ be the [subalgebra of functions on the cover](../../CombUnipotent/AC/Coordinates.lean) generated by a basis of matrix coordinates, the vacuum and its inverse. A character of $C$ gives a matrix by biduality. The form identities and commutation with the grading operator are polynomial identities, so the matrix is a compact complex isometry. Lift it through the cover. In the linear case the vacuum is polynomial. On two sheets its square is polynomial, and the deck involution realizes the other sign. Thus every complex point of $C$ is evaluation at some $g$. Faithfulness of the matrix and vacuum pair gives uniqueness. Using all linear coordinates from the stabilizer model generates exactly the same algebra. Each matrix coefficient of either rational action belongs to $C$. Transitivity and reducedness make $b\mapsto(g\mapsto p_g(b))$ injective.
* Choose lifts $n_i$ of a basis of $E$. [Nakayama's lemma](../../CombUnipotent/AC/Basis.lean) gives $a\in B$ with $z(a)=1$ and $aN\subseteq\sum_i Bn_i$. If $p_g(a)\ne 0$, the vectors $V_g(n_i)$ span $E$ by surjectivity of $V_g$. Their number is $\dim E$, so they form a basis. To prove [separation](../../CombUnipotent/AC/Separation.lean), suppose all $V_g(x)$ vanish. In $ax=\sum_i c_i n_i$ every $c_i$ vanishes on $D(a)$, so $ac_i=0$ by reducedness and $a^2x=0$. The same argument for every translate of $x$ shows the translates of $a^2$ annihilate $x$. Their opens cover all closed points, so they generate the unit ideal and $x=0$.
* For $v\in E^{K_z}$ write $v=\sum_i (f_i(g)/d(g))V_g(n_i)$ over $D(a)$ using [Cramer's rule](../../CombUnipotent/AC/Cramer.lean) with $f_i,d\in C$. If $p_g=p_h$ then $hg^{-1}\in K_z$. Acting by this element sends one basis to the other and fixes $v$. Thus each ratio is constant on a fibre. Pick a minimal prime avoiding $a$. The [common denominator theorem](../../CombUnipotent/Homogeneous/RatioDescent.lean) of [#103](https://github.com/jiajunma/unipotentrepn/issues/103) gives $u_i,c\in B$ on a nonempty $D(c)\subseteq D(a)$ with $f_i/d=p_g(u_i)/p_g(c)$ there. Then $w=c\sum_i u_i n_i$ satisfies $V_g(w)=p_g(c^2)v$ for every $g$, including those with $p_g(c)=0$.
* The set of $b\in B$ for which some $y\in N$ satisfies $V_g(y)=p_g(b)v$ for all $g$ is an ideal. Translating $y$ by $h$ replaces $b$ by $hb$ since $V_g(hy)=V_{gh}(y)$. This ideal contains $c^2\ne0$. Its translates meet every closed point by transitivity, so it contains $1$. A section realizing $1$ is invariant and unique by separation. This gives $N^K\simeq E^{K_z}$ by the original linear map $q$. In the [joint-fibre realization](../../CombUnipotent/Analysis/IntegralPolarActual.lean), evaluation is also restriction of the base-point map to fixed vectors. The equality `evaluate_sections` compares the two definitions whenever the same action and fibre map are expressed as sections. The special proof additionally constructs induced sections and compares the two coinvariant spaces.

Apply this calculation to AC15. Invariants agree with coinvariants by averaging for $K'_\mathbf C$ and $L_f$. The target fibre is
$$
\left(N(e')\otimes\zeta\right)_{L_f},\qquad
k[v]=[\zeta_t(k)\zeta_s(g)\,g v]\quad ((k,g)\in H_f).
$$
Here $\zeta_s,\zeta_t$ use the source and target naming of Lean. Two partners differ by an element of $L_f$, so the action is well defined. Replacing $f$ by a translate transports $e'$, the representation, the partner and the kernel together. If the fibre is empty its contribution is zero. This proves the pointwise version of 8.12.

### AC17. From representations to a geometric map

For an arbitrary finite regular representation of $K'_{\mathbf C,e'}$, perform the same construction at every target representative incident to $e'$. Transport between representatives by conjugation. For fixed $e,e'$ any two joint points are related by an element of the source stabilizer by AC11 and moment equivariance. Restriction to $H_f$, tensor by the corrected character, and taking $L_f$-coinvariants preserve exact sequences. Indeed $L_f$ is linearly reductive. The quotient action is regular by descent through the surjective homomorphism $H_f\to K_{\mathbf C,e}$, whose kernel acts trivially there. This defines a positive additive map $\vartheta$ on the full Grothendieck groups since the defining relations are equivariant exact sequences. The construction kills the opposite central character. A representation containing both characters splits by the two idempotents of the central involution, so no semisimplicity of the whole stabilizer is needed.

**Exactness for the kernel.** The [Lean proof](../../CombUnipotent/AC/Kernel.lean) of [#124](https://github.com/jiajunma/unipotentrepn/issues/124) works directly with the twisted differences
$$
D(X)=\operatorname{span}\{\zeta_s(g)g x-x:g\in L_f,\ x\in X\}.
$$
Take an equivariant exact sequence $0\to X\xrightarrow{i}Y\xrightarrow{p}Z\to0$. Only the middle action needs to be polynomial. Its coefficients on the subgroup are restrictions of regular functions on the cover, even when $Y$ has no extension as a group representation.

1. Act by right translations on the space of matrix polynomials of $K'_{\mathbf C}$. Inversion preserves these functions and conjugates left translations to right translations. Restriction to $L_f$ is an equivariant quotient onto its image. Projectability of $L_f$ identifies fixed vectors there with coinvariants. From the coinvariant class take its unique invariant representative and evaluate at the identity. This gives a right-invariant functional $R$ fixing the constants.
2. Every regular function on the cover is $a+\zeta_s b$ for matrix polynomials $a,b$. The square of the vacuum is polynomial, and $\zeta_s^{-1}=\zeta_s(\zeta_s^{-1})^2$. On a single sheet the vacuum itself is polynomial. On two sheets average on the left over the covering kernel contained in $L_f$. This removes the second term, fixes constants and commutes with right translation. Composing with $R$ gives a mean on the required restrictions.
3. For a functional $\lambda$ on $X/D(X)$ extend $i(x)\mapsto\lambda([x])$ linearly to $\ell$ on $Y$. Apply the mean to $g\mapsto\ell(\zeta_s(g)g y)$. The resulting form kills $D(Y)$ and takes the value $\lambda([x])$ on $i(x)$. Functionals separate points, so $i^{-1}D(Y)=D(X)$. Lifting each generator gives $pD(Y)=D(Z)$. If $p(y)\in D(Z)$, subtract $w\in D(Y)$ mapping to $p(y)$. Then $y-w\in i(X)$. This proves exactness at all three terms and identifies the induced maps on representatives.

**The regular quotient representation.** Fix the two moments and put $X_f=X/D_f(X)$. The [construction in #125](https://github.com/jiajunma/unipotentrepn/issues/125) treats arbitrary finite regular representations $\rho$ of the source stabilizer. We use the pairs $(g,k)$ in source-first order in Lean.

1. Whenever $gf=f'k$ for a source stabilizer element $g$, the [transport](../../CombUnipotent/AC/Transport.lean) $X_f\to X_{f'}$ sends $[x]$ to $\zeta_t(k)\zeta_s(g)[\rho(g)x]$. Conjugation by $g$ carries $L_f$ onto $L_{f'}$ and preserves the vacuum character. Thus the formula takes differences to differences and composes by multiplication. Two choices $g,b$ for the same $k$ differ by $gb^{-1}\in L_{f'}$. Its twisted action is the identity on $X_{f'}$.
2. With $f=f'$ the surjectivity in AC16 gives an [action](../../CombUnipotent/AC/Descended.lean) of the whole target stabilizer. With $k=1$ the same transport intertwines these actions, since both composites lift the same target element with the same endpoints. AC11 and equality of source moments give such a transport between any two incident points.
3. In the product of the two classical covers the [joint subgroup](../../CombUnipotent/AC/JointRing.lean) is cut out by the regular functions $\ell(gf(v))-\ell(f(kv))$. Its target projection $\pi$ is regular. On the joint subgroup the pullback of each scalar coefficient of the quotient action is the product of the target vacuum with a restriction from the source cover. For [descent](../../CombUnipotent/AC/Projection.lean), the target coordinates generate an algebra on the joint group with fibres the right cosets of $\ker\pi$. Surjectivity realizes all characters. Apply [the regular quotient theorem](../../CombUnipotent/Homogeneous/RegularQuotient.lean) at every point. The ideal of possible denominators has no common zero and hence contains $1$. The coefficient is polynomial on the target stabilizer. Switching to the dual cover simply interchanges the vacuum and inverse vacuum coordinates.
4. Express the action in a basis to present a generator. Any other presentation with the prescribed kernel and partner equations is isomorphic to this one via the induced map of quotients. Its class agrees by the exact sequence with zero cokernel. For empty incidence the summand must be zero. This gives [existence and uniqueness](../../CombUnipotent/AC/Summand.lean) for every pair of representatives.

**The homomorphism on the full groups.** For a generator $A$ at $e'_i$ let $v_{ij}(A)$ be the unique class just constructed at the target representative $e_j$. For an equivariant exact sequence over $e'_i$, use a single $f$ in the nonempty case. The two maps of quotients obtained in [#124](https://github.com/jiajunma/unipotentrepn/issues/124) intertwine every target element. Indeed take the same partner in all three spaces and check the two squares on representatives. Exactness then gives $v_{ij}(B)=v_{ij}(A)+v_{ij}(C)$. For empty incidence all three terms are zero. Summing over $j$, extending linearly and dividing by the subgroup of these relations gives [the unique homomorphism](../../CombUnipotent/AC/LiftMap.lean)
$$
\vartheta([A])=\sum_j v_{ij}(A).
$$
Each summand is effective, so the map preserves order. If $c$ is in the covering kernel and the vacuum twist makes $c$ act by $-1$, then $-2x$ is a relation at every joint point. The quotient is zero over $\mathbf C$. This proves [vanishing on the opposite character](../../CombUnipotent/AC/Central.lean).

**The map in the paper's groups.** Distinguish the source fibre isomorphism $\Phi'$ from the target $\Phi$. Keep the inverse vacuum as target coordinate. Form
$$
L=\mathbf C\otimes_{\mathbf Z}(\Phi^{-1}\vartheta\Phi').
$$
On a source bundle evaluate its stabilizer representation, take each actual joint quotient and associate the corresponding target bundle. This is [the generator formula](../../CombUnipotent/Homogeneous/TransferGenerators.lean) with both vacuum factors. For two putative maps the integral summands have equal fibres by AC17, hence agree by injectivity of $\Phi$. Agreement on the bundle generators implies agreement on $1\otimes x$ by the integral presentation and then on $a\otimes x$ by linearity. This proves [uniqueness, preservation of actual classes and $Lj'=j\vartheta$](../../CombUnipotent/AC/BundleMap.lean). All these identities use the algebraic bundle groups themselves.

**Comparison with the orbit table.** Given a finite equivariant source module $N$ with a rational action on the cover, take its ordinary fibre $N_{e'_i}$ at each source representative. In a basis this is a regular stabilizer generator $A_i$. The regular coordinates include the vacuum and its inverse, so $N$ may have mixed central character.

1. Fix $j$. If the joint fibre over $e_j$ is empty every $v_{ij}(A_i)$ vanishes. Otherwise take the actual chart point $f=\beta(z)$ chosen in the orbit table. By the source moment columns there is a [unique representative](../../CombUnipotent/AC/Locate.lean) $e'_i$ conjugate to $y=ff^*$. Lifting a conjugator to $u$ in the source cover gives an incident point $f'=uf$. All other points over $e_j$ have conjugate source moments by AC11. Thus all other indices give zero.
2. Semilinearity sends the point ideal multiple at $y$ into the corresponding multiple at $e'_i$. Applying $u^{-1}$ gives the inverse. In the chosen coordinates write $E:N_y\to A_i$ for this isomorphism. It satisfies $E([ax])=A_i(b)E([x])$ for $bu=ua$. If $a$ fixes $f$, then $b=uau^{-1}$ fixes $f'$ and has the same vacuum. It follows in both directions that $E$ [takes twisted relations onto twisted relations](../../CombUnipotent/AC/FibreKernel.lean).
3. For a partner $af=fk$, we have $bf'=f'k$. The action in the table and the action on the quotient of $A_i$ are intertwined by the induced isomorphism, since the multipliers $\zeta_t(k)\zeta_s(a)$ and $\zeta_t(k)\zeta_s(b)$ agree. This proves equality at the chosen chart point for every $k$. Interchanging the two finite sums and reindexing the target enumeration gives [the table identity](../../CombUnipotent/AC/Table.lean)
$$
\vartheta\left(\sum_i [N_{e'_i}]\right)
 =\sum_j\operatorname{geometric}_j(N).
$$

No annihilation hypothesis is needed for this identity of ordinary fibres. When $I'N=0$ the left argument is exactly the reduced associated cycle. For a Noetherian source with $(I')^m N=0$, apply it to each $N_r=(I')^rN/(I')^{r+1}N$. Both polynomial coefficients of the source action pass to a stable submodule by a linear retraction and to a quotient by projection. Summation gives the [full geometric map](../../CombUnipotent/AC/Geometric.lean) of [#56](https://github.com/jiajunma/unipotentrepn/issues/56). On the matching block the same sum agrees with the existing `classes` reading. Its [weak prediction](../../CombUnipotent/AC/Marked.lean) agrees with the rank of the marked table under the normalization alone. The marked comparison itself uses the line decomposition and character hypotheses on all layers.

**Why the actual commutative quotient agrees on both sheets.** Take $I'N=0$. For an involution $c$ over the identity set $D=\zeta_s(c)\sigma(c)$, $U=(D-1)N$ and $N_+=N/U$. Centrality and the trivial action on the matrix coordinates make $U$ a stable submodule. As $D^2=1$, the restriction of $D$ to $U$ is $-1$. The action of $D$ on $N_+$ is the identity. There are two independent checks.

1. The [tensor projection](../../CombUnipotent/AC/ThetaQuotient.lean) $p\otimes n\mapsto p\otimes[n]$ respects the diagonal relations and target action. Each $p\otimes(D-1)n$ is already zero in the original coinvariants. Hence $p\otimes[n]\mapsto[p\otimes n]$ is well defined after imposing the source relations on the smaller tensor product. The two [composites](../../CombUnipotent/AC/ThetaDescent.lean) are identities on pure tensors. This gives an equivariant isomorphism $\Theta_c(N)\simeq\Theta_c(N_+)$.
2. The twisted central action is $-1$ on every fibre of $U$, also in the coordinates of its [stabilizer generator](../../CombUnipotent/AC/DeckClass.lean). The relation for $c$ kills each joint quotient. By AC06 and AC17, $\vartheta C'(U)=0$ and $\vartheta C'(N)=\vartheta C'(N_+)$.

The [two comparisons](../../CombUnipotent/AC/DeckReduction.lean) let us use the matching formula on $N_+$. In the one-sheet case the polynomial vacuum already gives the needed matrix expansion. We obtain [Proposition 8.12](../../CombUnipotent/AC/Commutative.lean) on the whole source. The condition $I'N=0$ here concerns the source. It does not imply that $I$ kills the entire target. Use AC15 on the open set and keep the possible thickening on the boundary.

### AC18. The two possible losses

For $N=\operatorname{gr}_F M$ put $N_i=(I')^iN/(I')^{i+1}N$, $0\le i<m$, and $U_i=\operatorname{im}(\Theta_c((I')^i N)\to\Theta_c(N))$. Then $U_0=\Theta_c(N)$ and $U_m=0$. Right exactness of tensor and coinvariants gives the canonical surjections
$$
p_i:\Theta_c(N_i)\twoheadrightarrow U_i/U_{i+1}.
$$
Keep $D_i=\ker p_i$. Write $D$ for the kernel of the surjection $p:\Theta_c(N)\twoheadrightarrow\operatorname{gr}_T\Theta_{\rm alg}(M)$ from AC03. Boundedness passes to subquotients. Additivity in AC06, first applied to $p_i$, then to the image filtration, then to $p$, gives the identity
$$
\sum_{i<m}\operatorname{AC}(\Theta_c(N_i)) =
\operatorname{AC}(\operatorname{gr}_T\Theta_{\rm alg}(M))
+\operatorname{AC}(D)+\sum_{i<m}\operatorname{AC}(D_i).
$$
Every term on the right is effective. By AC15–AC17, the left side is $\vartheta C'(N)$. The first part of the argument works for any bounded finite equivariant $N$. Before using $p$ we have [the identity](../../CombUnipotent/AC/LayerLoss.lean)
$$
\vartheta C'(N)=C(\Theta_c(N))+\sum_{i<m} C(D_i).
$$
Discarding the positive sum gives Proposition 8.16. These [two commutative statements](../../CombUnipotent/AC/Comparison.lean) use one map for all modules and the original orbit closure ideals. They hold for [the two moment pullbacks and native actions](../../CombUnipotent/AC/Native.lean) on the full polarization. They need no Lie action on a Fock module.

Now use the surjection $p$ of AC03 as well. This proves the [graded upper bound](../../CombUnipotent/AC/MixedUpper.lean). Equality holds precisely when the classes of **all** these kernels vanish by [`no_loss`](../../CombUnipotent/AC/Defect.lean). They can be nonzero modules supported on the boundary. In particular equality need not make $p$ an isomorphism. In the formula $B$ is the weighted image filtration. To replace it by any good filtration on a realization of the same algebraic lift, first identify the actions on the same quotient. The [inverse vacuum](../../CombUnipotent/AC/DualVacuum.lean) used by the target reading preserves rationality. Indeed multiply $\zeta(g)k(g)x=A(g)+\zeta(g)B(g)$ by $\zeta(g^{-1})^2$, a matrix polynomial. AC07 then [transfers the bound and the full class](../../CombUnipotent/AC/Arbitrary.lean).

[`Model.full_bound`](../../CombUnipotent/AC/MixedBound.lean) thus gives the conditional finite-length version of Theorem 8.17 for every compatible choice on both sides. On the source use [the unconditional forward implication](../../CombUnipotent/AC/PBWPower.lean). The [converse](../../CombUnipotent/AC/SupportInduction.lean) on the target uses [#151](https://github.com/jiajunma/unipotentrepn/issues/151) on its simple constituents. The target uses [#50](https://github.com/jiajunma/unipotentrepn/issues/50) to provide the prescribed finite-length realization. These inputs enter after the graded argument. The ordered stabilizer calculation in [#138](https://github.com/jiajunma/unipotentrepn/issues/138) treats both central characters. For [#156](https://github.com/jiajunma/unipotentrepn/issues/156) apply $j$ to both identities. The reduced equality and the inequality on all thickenings hold [in the complex bundle groups](../../CombUnipotent/AC/BundleComparison.lean) because $Lj'=j\vartheta$ and each difference has the indicated effective integral representative. For the [graded identity](../../CombUnipotent/AC/BundleLoss.lean) this gives the individual actual classes $j(C(D_i))$ and $j(C(D))$. There is no need to reflect order through a tensor product. The [bundle version of 8.17](../../CombUnipotent/AC/BundleBound.lean) retains exactly the same support and finite-length hypotheses.

**Open proof tasks for the full quotient.** [JAMS §8.2](https://doi.org/10.1090/jams/1082) uses [Howe §4](https://doi.org/10.2307/1990942) for finite length. The [algebraic assertion](../../CombUnipotent/AC/Length.lean) concerns the full tensor quotient before any Hausdorff quotient. The following is a proof plan for [#50](https://github.com/jiajunma/unipotentrepn/issues/50). The steps are separate from the proof of goodness in AC04.

1. On the polynomials check [the bracket](https://github.com/jiajunma/unipotentrepn/issues/228) by commuting the two quadratic sums using the canonical contraction tensor. For the target action $A$ on $W$ the joint Lie operator is $f\mapsto-fA$. The compact pullback on functions substitutes $f\mapsto f k$ and multiplies by the vacuum. Verify [covariance and rationality](https://github.com/jiajunma/unipotentrepn/issues/229) on the entire cover.
2. For $A$ in the target compact Lie algebra, [choose a lift](https://github.com/jiajunma/unipotentrepn/issues/230) of a projected Cayley curve with vacuum continuous at the identity. If the source grading has dimensions $(p',q')$, the target vacuum square gives derivative $(q'-p')\operatorname{tr}(A|_{W^+})/2$ for the vacuum itself. Compare with the normal-ordering constant of [the quadratic differential](https://github.com/jiajunma/unipotentrepn/issues/231). Descend these identities on pure tensor classes to obtain [the actual Harish-Chandra action](https://github.com/jiajunma/unipotentrepn/issues/232).
3. The good filtration gives an approach to the [ascending chain condition](https://github.com/jiajunma/unipotentrepn/issues/233) by comparing nested subspaces through their induced symbols in a single Noetherian graded object. For the other chain condition first show that [all source symbols are supported on nilpotents](https://github.com/jiajunma/unipotentrepn/issues/235) by invariant traces and central scalars on simple quotients. [Transport nilpotence](https://github.com/jiajunma/unipotentrepn/issues/236) to the weighted filtration by the two moment maps and the graded surjection. No regular descent should enter here.
4. Pass through the powers of the reduced nilpotent ideal to prove [finite compact multiplicities](https://github.com/jiajunma/unipotentrepn/issues/237). On the reduced base there are finitely many compact complex orbits. Use equivariant functions with values in a finite generator space, evaluation at orbit representatives and splitting on finite compact spans. Adapt [the spectral argument for smooth modules](https://github.com/jiajunma/unipotentrepn/issues/60) to [the algebraic descending chain condition](https://github.com/jiajunma/unipotentrepn/issues/238). It needs a common compact spectrum bound on all nonzero subquotients of the full module.

For #235 the [nilpotent cone for central quotients](https://github.com/jiajunma/unipotentrepn/issues/249) is a separate input to prove. [Detect nilpotence](https://github.com/jiajunma/unipotentrepn/issues/246) using all positive power traces. In a basis of the defining space, let $C_{ij}$ be the enveloping generator whose trace pairing with a skew matrix reads its $(i,j)$ entry. Show [centrality](https://github.com/jiajunma/unipotentrepn/issues/247) of $\operatorname{tr}(C^n)$ by commuting with each generator and taking the trace of a commutator with a scalar-entry matrix. This avoids any cyclicity assumption for products of two arbitrary matrices over a noncommutative algebra. [Compute the principal symbol](https://github.com/jiajunma/unipotentrepn/issues/248) using these ordered products. At a central quotient, subtract the character value without changing any positive-degree symbol.

## Equality for the three lifts

### AC19. The range and the quotient chain

Theorem 10.2 assumes a **good** descent, a Casselman–Wallach source $\pi'$ which is $\mathcal O'$-bounded and $\mu$-bounded for some $\mu>-(\kappa+1)$. Keep regularity throughout. The letter M denotes the metaplectic case.

| Target | Extra requirement | $\kappa$ |
|---|---|---|
| B, D | $c_1>c_2$, hence $d=0$ | $N-N'-1$ |
| C, M | $d\in\{0,1\}$ | $N-N'+1$ |
| C*, D* | $d=0$ | $N-N'$ |

One must use the two quotient maps on compact-finite vectors. The polynomial tensors and source compact-finite vectors have dense span before passing to the smooth quotient. The Lie and compact relations vanish under the quotient map by differentiation and equivariance. Density descends, and projection onto each compact isotypic summand gives surjectivity there because that summand is finite dimensional by admissibility. This passage uses the actual oscillator comparison and the topology of the chosen globalization. For the second map, the integral pairing is invariant under the source relations and factors continuously through the smooth lift. Its separated quotient is the integral lift. Again apply the compact projectors. Use the **image** filtration under each surjection. In each degree its graded map is surjective by the definition of the image. AC01 and the finite generation of the preceding graded module give goodness. Bounds pass to quotients. AC06–AC07 give, for every allowed intermediate signature,
$$
0\preceq I_i\preceq S_i\preceq A_i\preceq P_i.
$$
Here $I_i,S_i,A_i$ are the integral, smooth and algebraic cycles, and $P_i$ is the predicted geometric class. This step still requires the representation-theoretic identifications in [#7](https://github.com/jiajunma/unipotentrepn/issues/7), [#26](https://github.com/jiajunma/unipotentrepn/issues/26) and [#3](https://github.com/jiajunma/unipotentrepn/issues/3).

For the second lift use the corrected [7.11](entries.tsv) with $D=\mu+N-\nu_{s'}$, $E=N'+N''-2\nu_s$ and $L(D)=\max(\delta-D,0)$ in the estimate notation. The required test before (10.4) is $D>0$ and $E>L(D)$, **ordinary convergence**. In C* the smaller summand has margins $D-2>0$ and $6$. Apply the corresponding test also there. The doubled induction argument uses $N\ge2$. For $N\le1$ check the zero joint space and covering characters separately. In dimension one the skew algebra of the orthogonal line is zero and the good descent has zero partner. In target dimension zero the joint space is zero regardless of the allowed partner. The oscillator is a character, taking the source coinvariants selects the matching multiplicity and the surviving target is finite dimensional. The smooth and integral identifications in these cases still require the compact or zero-space comparison.

### AC20. Which summed identity is needed

Write $L_i$ for the second geometric lifting map. Denote the second three classes by $I_i^{(2)},S_i^{(2)},A_i^{(2)}$. Apply AC19 to the integral lift from the first step, which gives
$$
I_i^{(2)}\preceq S_i^{(2)}\preceq A_i^{(2)}
\preceq L_i(I_i)\preceq L_i(P_i).
$$
The last inequality uses positivity of $L_i$. In the common weak cycle group one needs
$$
\sum_i\operatorname{wk}(I_i^{(2)})
 =\sum_i\operatorname{wk}(L_i(P_i)).
$$
The comparison is made **after** summing the terms prescribed in the corrections. On the analytic side apply 7.12, and on the geometric side apply 10.5 with its Levi extension and genuineness conditions. Check induction of weak cycles by 9.5. Linear character twists used on the two sides leave ranks unchanged. For a nonmatching covering summand the first lift vanishes.

| Case | Terms that must be compared |
|---|---|
| B, D | Sum over the intermediate signatures of size $N$. Both induced terms have the same weak cycle, giving the factor $2$. |
| C, M | Apply the estimates to both $\pi'$ and $\pi'\otimes\det$. Keep both summands of 7.12(b) and 10.5(b). The outside determinant does not change ranks. |
| D* | There is a single induced term. |
| C* | Sum the terms of size $N$. The extra quotient $J$ is supported on the boundary by 8.5 applied twice through size $N-2$. The final moment has rank at most $N-2$, below the prescribed top rank $N$. Thus $J$ contributes zero at the top. |

The last rank test uses that the second target descends naively to the intermediate orbit in the star cases. The doubled orbit and its dimensions must be the ones of 10.3. One cannot discard $J$ on the sole ground that it is a quotient. The two determinant terms in C and M cannot be equated separately before the positivity argument. The analytic and geometric realizations of this table remain explicit tasks in [#3](https://github.com/jiajunma/unipotentrepn/issues/3), [#8](https://github.com/jiajunma/unipotentrepn/issues/8) and [#17](https://github.com/jiajunma/unipotentrepn/issues/17).

### AC21. From zero rank to strong equality

In the full Grothendieck group the weak map is injective on the question of vanishing of an **effective** class. A sum of actual bundles of total rank zero has zero rank on each supporting orbit, so all those fibres vanish. Two inequivalent characters of equal dimension illustrate why this argument does not apply to arbitrary virtual differences. By AC20 all $L_i(P_i)-I_i^{(2)}$ are effective and their weak sum vanishes. Thus each vanishes and all intermediate second inequalities are equalities. In particular $L_i(P_i-I_i)=0$.

[Lemma 10.4](../../CombUnipotent/Homogeneous/Lemma104.lean) gives the needed detection on $0\preceq E\preceq P_i$ in the full group of (4.9). Take $|s|\geq 2$ as on JAMS p. 70. For each intermediate orbit $j$ supporting $P_i$ choose a second target $l$ descending to it. The [signed construction](../../CombUnipotent/Homogeneous/SecondDiagram.lean) uses the first signature inequality. In B and D it removes one length-one row before lengthening the others. In all cases [regular incidence](../../CombUnipotent/Homogeneous/SecondTarget.lean) gives the joint point at the prescribed representative and excludes every other intermediate orbit over $l$.

Write $f:W\to V$ and $g:U\to W$ for the two joint points. At least one map is onto. An intermediate isometry $h$ underlying a second kernel element fixes $\operatorname{im}g$ pointwise. If $g$ is onto then $h=1$. Otherwise $f$ is onto and
$$
\operatorname{im}f^*=\operatorname{im}(f^*f)=\operatorname{im}(gg^*)\subseteq\operatorname{im}g.
$$
Pairing with $f^*v$ gives $fh=f$. The identity is a first source partner in both cases. The two [vacuum characters](../../CombUnipotent/Homogeneous/KernelVacuum.lean) cancel on the cover by A02. Thus the second quotient has no relations on the first fibre. [Both lifts exist](../../CombUnipotent/Homogeneous/DoubleLifts.lean) with the specified covers, also for empty orbit tables.

For the second map $M_i$ the rank at $l$ of any lifted effective class is bounded by the original rank at $j$, since only the $j$-summand contributes and it is a quotient. Equality holds on $P_i$. Apply this bound to $E$ and $P_i-E$ and add. Equality follows for both, so a nonzero $E$ has nonzero second image. The [rank argument](../../CombUnipotent/Homogeneous/ComplexDetection.lean) descends to the complex group and requires no decomposition of stabilizer modules into lines.

Apply this to $E=P_i-I_i$. The identity $M_i E=0$ implies $I_i=P_i$. The two intervening inequalities are equalities as well. The [geometric comparison](../../CombUnipotent/Homogeneous/DoublingStep.lean) supplies positivity and detection to [the finite-family argument](../../CombUnipotent/AC/Second.lean) for varying groups. Its remaining inputs are the two upper bounds with effective first integral class and the summed weak identity of AC20. For 10.2 one must also treat $|s|\leq 1$ separately. Applying the equality to 2.5 requires the recursive representations and their range of convergence.
