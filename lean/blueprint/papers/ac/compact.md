# Normalized induction and its two parameters

[AC companion](README.md) · [#335](https://github.com/jiajunma/unipotentrepn/issues/335) · [#284](https://github.com/jiajunma/unipotentrepn/issues/284) · [JAMS §§4.1, 7.2, 9.6](https://doi.org/10.1090/jams/1082)

We prove an identity in the group of [S1](specialization.md#s1-what-a-class-remembers). It holds at every value of the inducing character, including a reducibility point. Throughout $G_{\mathbf R}$ is the target group of 9.5, $K_0$ its real maximal compact, $K$ the complexified compact **with** the cover, and $X^\infty$ the given Levi representation. Its restriction to the smaller group is Casselman–Wallach and bounded by a nilpotent complex orbit. We write $X$ for its compact-finite vectors. The normalized induced module of compact-finite sections is $I$. The result will be
$$
 [\operatorname{gr}I]=
 \partial_s\left[
 \left(\mathbf C[K]\otimes\operatorname{gr}X\right)^H[s,s^{-1}]
 \right],\qquad
 Y\longmapsto \operatorname{tr}\big(Y\,\operatorname{Ad}(k)(sa+y)\big).
 \tag{C}
$$
Here $H$ is the complexified compact Levi, $a$ gives the split grading and $y$ acts by source symbols. The displayed action on sections describes a module, including its nilpotent layers. The class on the right uses specialization at $s=0$ of **any** finite lattice. We first work without an orbit cutoff on the target or a restriction on the second column of the source.

## C1. The actual groups

Use the classical space $(V,B,J,L)$ of JAMS (4.1)–(4.4). Put $B(v,u)=\epsilon B(u,v)$, $L^2=\eta$, $J^2=\epsilon\eta$. The map $J$ is antilinear, commutes with $L$ and conjugates the values of $B$. Both $B(Lu,Lv)=B(u,v)$ and positive definiteness of $B(Lu,Jv)$ will be used. Symbols use the ordinary complex trace on $V$. Write $\mathfrak g$ for the skew algebra and $\mathfrak k,\mathfrak p$ for the $+1,-1$ spaces of conjugation by $L$. The matrix image of $K$ is the full centralizer of $L$ in the isometry group. Write $M$ for $\widetilde C$ in tables.

| Type | $\epsilon$ | $\eta$ | Matrix image of $K$ | Real linear factor before a cover |
|---|---:|---:|---|---|
| $B,D$ | $+$ | $+$ | $\mathrm O_p\times\mathrm O_q$ | $\mathrm{GL}_\kappa(\mathbf R)$ |
| $C,M$ | $-$ | $-$ | $\mathrm{GL}_p$ on $V_i$, dual on $V_{-i}$ | $\mathrm{GL}_\kappa(\mathbf R)$ |
| $C^*$ | $-$ | $+$ | $\mathrm{Sp}(V_+)\times\mathrm{Sp}(V_-)$ | $\mathrm{GL}_{\kappa/2}(\mathbf H)$ |
| $D^*$ | $+$ | $-$ | $\mathrm{GL}_p$ on $V_i$, dual on $V_{-i}$ | $\mathrm{GL}_{\kappa/2}(\mathbf H)$ |

For $\eta=1$ the two eigenspaces are nondegenerate and orthogonal. For $\eta=-1$ they are isotropic and in perfect duality. This proves the compact-complex column. The real form consists of matrices commuting with $J$. On the compact column this is the unitary real form for $B(L-,J-)$. In type $M$ the compact group is the inverse image in the metaplectic cover. In complex coordinates retain $(k,w)$ with $w^2=\det(k|_{V_i})$, using the reciprocal coordinate if the opposite half-character is chosen. This is the square-root model of (4.6)–(4.7). The two projections together are faithful. In particular at rank zero the two points remain distinct. The cover can equivalently be constructed on the compact group by adjoining this square root. Positive polar factors contract to one, so lifting the polar contraction identifies the connected double cover in positive rank with the one having this restriction. For the elementary covering argument see C8.

Let $E$ be the $J$-stable totally isotropic space of dimension $\kappa>0$ defining the real parabolic $P$. Then
$$
 V=E\oplus V'\oplus LE,\qquad V'=(E+LE)^\perp,\qquad a=(1,0,-1)
$$
in these three blocks. The pairing between $E$ and $LE$ is perfect by positivity. The bilinear form $b(u,v)=B(Lu,v)$ on $E$ has symmetry $\epsilon\eta$, and $b(u,Jv)$ is positive Hermitian. Thus $E$ has a real orthonormal basis for $J^2=1$ or an orthonormal basis in pairs $u,Ju$ for $J^2=-1$. In the second case $b$ is alternating and $\kappa$ is even. Any complex automorphism of $E$ commuting with $J$ extends to the dual inverse on $LE$. This gives the last column. The remaining space has the smaller signature. The matrix $a$ is real, skew for $B$, and anticommutes with $L$. The centralizer of $a$ in $K$ is $H$, with matrix image the product of the compact-complex group $K'$ on $V'$ and the isometry group of $b$ on $E$. The unipotent radical acts trivially on the three successive quotients of the flag $E\subset E^\perp$.

For clarity, the elementary classification used here works as follows. In a positive Hermitian space with an antiunitary $J$ of square $1$, real and imaginary parts give a real form to which one applies Gram–Schmidt. For square $-1$, a unit $u$ is perpendicular to $Ju$ by antiunitarity. Remove this invariant plane and iterate. When $L^2=1$, do this on both eigenspaces. When $L^2=-1$, take a unitary basis on $V_i$ and its $J$-image on $V_{-i}$. The inner product, $L$ and $J$ recover $B$. These arguments prove the required isometries of the complements, including empty ones. They also show that $K_0$ acts transitively on the real isotropic spaces under consideration. Map adapted bases of $E$ to one another, extend by $L$ on $LE$, then by the isometry of the complements. Its stabilizer is $H_0=K_0\cap P$, the compact Levi. Thus $G_{\mathbf R}=K_0P=PK_0$. The inverse image in a finite cover has the same homogeneous space.

Block upper triangular skew matrices form $\mathfrak l+\mathfrak n$, the zero and positive eigenspaces of $\operatorname{ad}a$. Conjugation by $L$ interchanges opposite eigenspaces, so $\mathfrak g=\mathfrak k+(\mathfrak l+\mathfrak n)$ by adding the image under this conjugation to each negative component. The intersection is $\mathfrak h$. This holds over the real form and gives smooth local product sections by the inverse function theorem on a complement to the intersection. One may use Cayley charts $(1+u)(1-u)^{-1}$ for the matrix groups and the same charts lifted on each sheet.

## C2. Compact coefficients, multiplicities and the Levi

Here are the representation facts needed for the proof. They apply to all the compact groups in C1, including $H_0$.

1. For a finite-dimensional continuous representation of a compact group, average a positive Hermitian form and use orthogonal complements. Matrix coefficient orthogonality follows by averaging $T\mapsto \tau(k)T\sigma(k)^{-1}$. The result is an intertwiner, zero for inequivalent simple factors and $(\operatorname{tr}T/\dim\tau)1$ for an identified simple factor by the eigenvalue argument. Thus the character projector for $\tau$ is integration against $\dim\tau\,\overline{\operatorname{tr}\tau(k)}$ with mass one.
2. Each compact-finite action extends uniquely to a locally algebraic one on the compact complexification. Use the explicit polynomial kernels $b_m$ of [V1](passage.md#v1-an-elementary-compact-approximation). On any finite invariant span convolution by $b_m$ tends to the identity, hence is eventually invertible. Translating that kernel therefore expresses every matrix coefficient as a polynomial in matrix entries, inverses, the sheet and its inverse. The polar and two-sheet argument there proves uniqueness and extends the representation identities, also on products.
3. These same compact-finite convolutions converge on vectors in continuous Fréchet representations, proving density. The finite-sum integral construction in V1 works for every continuous function on the compact group. On locally algebraic modules averaging and compact projection only use finite spans. Invariants are exact by averaging any lift.
4. By finite length choose a finite-dimensional $K'$-stable generating space in $X$ as in [AC01](../AC.md#ac01-source-and-symbols). The graded support is nilpotent by the forward [PBW comparison](../AC.md#ac05-the-two-support-conditions). Each compact multiplicity is finite. Here is a direct check with this hypothesis. For a finite equivariant symbol module on a finite union of orbits, filter by powers of the reduced ideal. On each reduced piece evaluate intertwiners from a fixed finite test at a point of an open orbit. The values form a finite-dimensional space. The kernel maps into the submodule vanishing on that orbit, by equivariance and local freeness there. This submodule has smaller support by localization on the principal opens of [S1](specialization.md#removing-one-open-orbit). Induct on the number of orbits and use exactness. For $X$ itself compact projection on filtration pieces identifies the multiplicities with the sums on the graded pieces.
5. The commuting linear factor preserves each $K'$-isotype, which is finite dimensional. Enlarge the original generating space by taking the whole of the finitely many isotypes it meets. Generate the filtration $F_j X$ with at most $j$ smaller Lie letters from this enlarged space. The entire linear factor and its derivatives preserve each $F_j$. Consequently its positive-order symbols vanish, even if its action on multiplicities is nonsemisimple. The $H_0$-finite vectors are exactly $X$, and the joint graded module has the same successive fibres on the zero section. These are the assertions used from [the zero section in #241](../../../CombUnipotent/LeviExtension/ZeroSection.lean).

In type $M$ perform the product action on the pullback along (7.11). The common order-two kernel acts trivially since the action is given on the Levi. Thus the two central signs match on each summand. Restricting to $H$ and taking invariants descends once, with no additional factor two. If the representation has both signs, split by the central idempotents before forming the sum. A prescribed genuine representation uses the genuine summand throughout.

## C3. Compact-finite normalized sections

Write $D(p)$ for the positive square root of the absolute determinant of $\operatorname{Ad}(p)$ on the real nilradical. We use right translations on functions satisfying $f(pg)=D(p)\sigma(p)f(g)$, where $\sigma$ is the given extension, trivial on the radical. Equivalently $F(g)=f(g^{-1})$ has left translations and
$$
 F(gp)=D(p)^{-1}\sigma(p)^{-1}F(g).
$$
This is the change from [the chart action](../../../CombUnipotent/Analysis/OpenCellInductionModel.lean) to the convention in (C). For the scalar factor use [the normalized scalar](../../../CombUnipotent/Analysis/OpenCellCompactCharacterSmallValues.lean) on the small block. In the dual chart invert the inducing character and retain the same positive square root. One can compute the modulus by writing left Haar measure on $N\rtimes L$ as $|\det\operatorname{Ad}(l)|_{\mathfrak n}^{-1}\,dn\,dl$. In exponential coordinates on the strictly upper blocks, multiplication is triangular with unit diagonal. The Levi is unimodular by the perfect invariant trace form on its Lie algebra. Its [right-translation factor](../../../CombUnipotent/Analysis/OpenCellCompactScaleShift.lean) is $D^2$ since substituting $l\mapsto lp$ multiplies the left integral by $|\det\operatorname{Ad}(p)|_{\mathfrak n}$. The absolute value of the real determinant is unchanged by complexification. Only the order-zero term below depends on the differential of $D$.

Restriction to $K_0$ identifies the compact-finite sections with
$$
 \mathcal I=(\mathbf C[K]\otimes X)^H,\qquad F(kh)=\sigma(h)^{-1}F(k).
$$
For injectivity use $K_0P=G_{\mathbf R}$. A compact-finite section is a matrix coefficient of its compact span with values obtained by evaluation at one. Those values are $H_0$-finite by covariance. Conversely a regular function of this kind extends by the displayed transformation law. It is well defined on the overlap $H_0$, smooth by the local products of C1, and compact-finite by regularity. In particular for each simple compact type $T$ we have
$$
 \operatorname{Hom}_K(T,\mathcal I)=\operatorname{Hom}_H(T,X)
$$
by evaluation at one, with inverse $A\mapsto[v\mapsto(k\mapsto A(k^{-1}v))]$. The right side is finite by restriction to the smaller compact group in C2. This also gives the finite multiplicities for every twist trivial on $H_0$.

There is a point about the [actual section charts](../../../CombUnipotent/Analysis/NativeRallisBlockCharts.lean). A separating restriction map alone would only give an inclusion. The following argument proves equality for the smooth normalized sections built with [compact-open probes](../../../CombUnipotent/Analysis/NativeRallisBlockCompactOpen.lean). The two covariance laws are the fixed-vector equation on the smaller group and the given scalar covariance on the small linear group times the radical. Together they give the preceding $P$-law. The smaller character is included in $\sigma$ as in (7.12)–(7.13).

* For compactly supported smooth scalar $\phi$ on the target group and $v\in X^\infty$, form
  $$
  A(\phi v)(y)=\int_P D(p)\sigma(p)v\,\phi(p^{-1}y)\,dp .
  $$
  Here $dp$ is left Haar measure. This section occurs in the chart. Indeed first use the [scalar test inclusion and average](../../../CombUnipotent/Analysis/OpenCellGeometryKernelSchwartzSource.lean) with sample $\phi\circ\mathrm{inv}$ on the small group times the radical. Tensor the output with $v$ by the elementary map. Average the resulting vector by the smaller group action $\delta$ of the chart. Multiplication identifies $P$ with the product of these two groups modulo the finite common kernel, with the smaller group acting on the radical by conjugation. Its modulus on the radical is one, since on the off-diagonal block it is a power of the absolute determinant of an isometry and on the corner it is trivial. Thus the two Haar integrals give the displayed formula up to a fixed positive scalar, absorbed in $\phi$. The order is $p=g's_0$ so the inverse in the test is $s_0^{-1}(g')^{-1}y$.
* This average exists in the section space. For $y$ in a compact set, the condition $p^{-1}y\in\operatorname{supp}\phi$ puts $p$ in a compact subset of $P$. Its two coordinates upstairs remain in compact sets by the block projections and the finite covering. Right derivatives affect only the test. Each [probe seminorm](../../../CombUnipotent/Theory/GoodIntegralSourceTopology.lean) takes a supremum on such a compact set for one word of right derivatives against a continuous coefficient seminorm. The integrand is continuous in those seminorms by uniform continuity on compact sets and eventually zero outside a compact set for each probe. Truncate by compact sets and use completeness. Left translation of the smaller integration variable gives the fixed-vector condition. This proves the assertion on these tests without a kernel theorem for a completed tensor product.
* For the reverse density argument take a nonnegative compactly supported smooth function $b$ positive on $K_0$. Such a function is obtained by a finite sum of chart bumps. The integral $d(y)=\int_P b(p^{-1}y)\,dp$ is positive, smooth by the compact support calculation, and left $P$-invariant. For a smooth section $f$ the average of the vector-valued compactly supported function $bf/d$ equals $f$. Approximate this function uniformly in any finite set of seminorms by sums of $\phi v$ with support in a fixed compact neighbourhood. A finite cover by sets of small oscillation and nonnegative chart bumps divided by their sum gives this approximation. Continuity of the action on compact sets shows that the averages converge on $K_0$ in the same sense. Finally project to any simple $K_0$-isotype. Projection commutes with restriction by integration and is continuous in uniform convergence on the compact group. The image in that isotype is a subspace of a finite-dimensional Hausdorff space by the displayed Hom formula, hence closed. It is therefore the whole isotype. This argument works for either chart and all nonzero Haar normalizations.

On the resulting compact-finite space the Lie actions agree by differentiating the section values. In the chart topology take derivatives on each compact probe and use the uniform difference quotient of a smooth function on a compact set. The probe words are exactly the [specified derivative words](../../../CombUnipotent/Theory/GoodIntegralJetWords.lean). Thus this identification can be used for the good filtrations on these sections.

## C4. Computing the symbol

For $r=p|_E$ vary the action by $\sigma_z(p)=|\det_{\mathbf C}r|^{2z}\sigma(p)$, using the real logarithm of a positive number. The differential of the twisting exponent is $\operatorname{tr}(aY)$ on $\mathfrak l+\mathfrak n$. Indeed the opposite diagonal block is the negative transpose on the Lie algebra and the real linear block has real complex trace, also in quaternionic type. Thus it is twice the trace on $E$. The exponent vanishes on $H_0$. The original induction is at $z=0$. A different prescribed parameter may first be incorporated into $\sigma$.

For $Y\in\mathfrak g$, choose linearly
$$
 \operatorname{Ad}(k^{-1})Y=Z+U+N,\qquad
 Z\in\mathfrak k,\quad U\in\mathfrak l,\quad N\in\mathfrak n.
$$
Differentiating $F(\exp(-uY)k)$ using C1 gives
$$
 (\pi_z(Y)F)(k)=-R_ZF(k)
    +\big(d\sigma(U)+d\log D(U)+z\operatorname{tr}(aU)\big)F(k),
 \qquad R_ZF(k)=\left.\frac{d}{du}\right|_0F(k\exp(uZ)).
$$
First use real $Y,k$, then complexify the Lie directions and extend the regular coefficient identities from $K_0$. Moving a compact Levi term from $U$ to $Z$ leaves the right side unchanged by right covariance. The coefficients are regular functions of $k$ by the linear splitting, and $R_Z$ at fixed $Z$ differentiates regular functions. Only the smaller noncompact summand of $d\sigma(U)$ can raise $F_jX$ by one. The compact derivatives, the normalizing character and the entire linear action preserve it.

Put
$$
 \mathcal M=\left(\mathbf C[K]\otimes
       \bigoplus_{j\ge0} F_jX\,t^j\right)^H[s]
       \ \subset\ \mathcal I[t,s].
$$
Both $s,t$ have degree one. The scaled operator $\widetilde Y=t\pi_{s/t}(Y)$ preserves $\mathcal M$. Its brackets give the relations of [S3](specialization.md#s3-two-parameters) by checking after inverting $t$. Compact directions are $t$ times compact differentiation. Each compact isotype $\mathcal M_\tau$ is finite free over $\mathbf C[t,s]$. In the Hom description take a basis adapted to the filtration $\operatorname{Hom}_H(\tau,F_jX)$ of the finite-dimensional space $\operatorname{Hom}_H(\tau,X)$. Attach $t^j$ at the first level of each basis vector. Although the degree spaces of $\mathcal M$ need not themselves be finite, this is enough.

Compact invariants commute with reduction modulo $t$ by averaging. On
$$
 \mathcal M/t\mathcal M=(\mathbf C[K]\otimes\operatorname{gr}X)^H[s]
$$
the resulting operator is multiplication by the coordinate in (C). Indeed $a$ and the embedded $y\in\mathfrak p'$ are perpendicular to $\mathfrak k$ for the trace pairing and to $\mathfrak n$ by the block positions. Hence
$$
 s\operatorname{tr}(aU)+\operatorname{tr}(yU)
 =\operatorname{tr}\big(Y\operatorname{Ad}(k)(sa+y)\big).
$$
The second trace is interpreted as a linear symbol, with its full action on $\operatorname{gr}X$. This computation gives the plus sign for the above convention of translations.

## C5. Finiteness away from zero

We give the coordinate argument so that no finiteness theorem for an orbit quotient is required.

**The base.** The orbit $B_0=K a$ is closed in $\mathfrak p$. Its equations are $q^3=q$ and $\operatorname{tr}(q^2)=2\kappa$. Indeed $q$ is diagonalizable and skew. Its two opposite eigenspaces have equal dimension, are in perfect duality, and $L$ interchanges them. On the positive eigenspace $B(L-,-)$ has symmetry $\epsilon\eta$. A complex isometry of these forms extends by $L$ to the other eigenspace, and one extends on the kernel by the eigenspace description in C1. Over $\mathbf C$, the bases for a nondegenerate symmetric or alternating form are obtained by successively removing a unit line or a paired plane. Each pair of opposite eigenspaces removes $\kappa$ from both grading dimensions. The cover maps onto the same orbit. This proves the equations and the stabilizer assertion.

**Functions on the base.** Write $A_0=\mathbf C[K]$, $R_0=\mathbf C[B_0]$. Pullback gives $R_0=A_0^H$ for right translation. Here are details of descent. The algebra $A_0\otimes_{R_0}A_0$ is the coordinate algebra of $K\times H$ by the mutually inverse maps
$$
 (k,h)\mapsto(k,kh),\qquad (k_1,k_2)\mapsto(k_1,k_1^{-1}k_2).
$$
They hold on equations, since equality of $k_ia k_i^{-1}$ means the last factor centralizes $a$. These centralizer equations give exactly the block groups in C1 over any complex commutative algebra. They define reduced coordinate rings. Cayley charts at each matrix point and their translates are localizations of affine spaces, and adjoining a square root of a unit is reduced there since its derivative is invertible. More explicitly, the monic extension is free and embeds into the separable extension algebra over each fraction field. The charts cover by the Nullstellensatz. This verifies reducedness also for the product, so invariance on points implies $f\otimes1=1\otimes f$.

Over the function field of each irreducible component of $B_0$ this equality makes $f$ a scalar. To see this first localize off the other components, then tensor with the field. The algebra is nonzero by surjectivity on closed points and injectivity of pullback. Apply a linear functional taking $1$ to $1$ to the first tensor factor. Clear denominators to descend $f$ on a nonempty principal open. Do this simultaneously for a basis of its finite left $K$-span. Translating that open now gives local expressions for $f$ everywhere on $B_0$. These expressions agree by injectivity, and they glue to a polynomial function. In algebra terms, for a finite principal cover $D(b_i)$ clear all denominators with powers $b_i^n$ and use $1=\sum u_i b_i^n$. This proves the assertion even for a disconnected base.

**Compact proof of the function identity.** [HW87–90](../HOWE.md#hw87-a-finite-vector-in-the-uniform-closure) give a second proof of the pullback identity for every $a$ commuting with $J$. Remove the sheet variable using invariance under the kernel. Restrict to the real compact preimage and approximate on its compact orbit by polynomials in the entries of $q$. The [reproducing convolution](../../../CombUnipotent/LeviExtension/BaseFinite.lean) fixes the given finite function and carries the polynomial algebra into a finite dimensional subspace of itself. The resulting exact polynomial expression extends by density. [stabilizer_invariants](../../../CombUnipotent/LeviExtension/BaseInvariant.lean) uses the full stabilizer, with no connectedness hypothesis. This proves the identity of regular functions used for generation at $s=1$. The description of the family of geometric fibres still requires the middle coordinate.

**The middle coordinate.** Let $Y'$ be a reduced $H$-stable closed subset of the nilpotent cone in $\mathfrak p'$. On $s\ne0$ the coordinates of
$$
 x=\operatorname{Ad}(k)(sa+y)
$$
recover $q=\operatorname{Ad}(k)a$ and $v=\operatorname{Ad}(k)y$. For any positive even $m\ge\dim V$,
$$
 q=(x/s)^{m+1},\qquad v=x-sq
$$
since $ay=ya=0$. All invariant functions of $(k,y)$ are polynomials in $q,v$. In a polynomial representative replace $y$ by $k^{-1}vk$. This is a polynomial in an independent $v$ with coefficients in $A_0$. Average the coefficients on the right by $H$. On the specified pairs this keeps the same function, and the preceding assertion replaces the coefficients by polynomials in $q$. Thus the invariant algebra, with $s$ inverted, is a quotient of the polynomial ring in $x,s,s^{-1}$.

The image is closed over $s\ne0$. For detail first take the closure in these coordinates. On it the equations for $q$ and the identity $x=sq+v$ persist. Over $q=a$ the coordinate algebra of the quotient restricts to $\mathbf C[Y']$ at each fixed nonzero $s$. Indeed compact averaging commutes with quotient by the ideal generated by the invariant base coordinates $q-a,s-s_0$. Average the coefficients in any expression in that ideal. On $K$ these equations give the reduced fibre $H$ by the block calculation above, and evaluation at $1$ identifies $(\mathbf C[H]\otimes\mathbf C[Y'])^H$ with $\mathbf C[Y']$. Translation reaches every $q$. This identifies the full reduced image, denoted $Z^\times(Y')$.

**Modules and all layers.** If $N$ is finite over $\mathbf C[Y']$ and $H$-equivariant, the $H$-invariants of $A_0\otimes N$ are finite over the invariant algebra just found. The ambient module is finite over the Noetherian ring $A_0\otimes\mathbf C[Y']$. Choose finitely many invariant elements generating the submodule spanned by all invariants, then average the coefficients of expressions for invariant elements. The same base fibre calculation gives $N$ itself over $q=a,s=s_0$. Thus the support consists exactly of the translates of its source support and the fibre at $(x,s)$ has the dimension of the fibre at $y$. The stabilizer acts through the corresponding conjugate of $H_y$. In particular a reduced layer which is locally free on an open orbit has that same rank everywhere on its family. Local freeness follows there as well, by translating over the compact-complex orbit and using $Z^\times(O')\simeq Z_1(O')\times\mathbf C^\times$ in the coordinates $(q,v,s)$, with identical module pulled back from $(q,v)$.

Take $Y'=\operatorname{Supp}\operatorname{gr}X$ with its reduced structure and filter $\operatorname{gr}X$ by powers of $I(Y')$. The filtration is finite and equivariant. Apply the preceding result to each layer and use exactness of compact invariants. Therefore
$$
 P^\times=(\mathcal M/t\mathcal M)[s^{-1}]
$$
is finite over $S(\mathfrak p)[s,s^{-1}]$ and has support $Z^\times(Y')$. At a source open orbit the sum of the ranks of these reduced pieces is its weak cycle coefficient by [AC06](../AC.md#ac06-top-fibres-and-additivity). The polynomial formula for $q$ was used only after reduction, so no nilpotence assumption on an unreduced coordinate ring has entered.

## C6. Finite generation at a possibly singular parameter

We now pass from the large space $\mathcal M$ to a finite $A=U_t[s]$-submodule. There is a small difficulty here. Generation for generic twisting parameter need not give generation after evaluating at a reducibility point. The following argument uses finite length only for an auxiliary module where it is already available.

Choose finitely many homogeneous compact-finite lifts in $\mathcal M$ whose symbols generate $P^\times$ after inverting $s$. Clear powers of $s$ and include all homogeneous components and their finite $K$-spans. Let $L^0$ be the $A$-module they generate. For **each** compact type $\tau$ the quotient $\mathcal M_\tau/L^0_\tau$ is finite over $\mathbf C[t,s]$. After inverting $s$, multiplication by $t$ on this quotient is surjective by construction. It is injective as well. For a surjective endomorphism of a Noetherian module the kernels of its powers stabilize, and lifting an element of the kernel through a sufficiently high power proves it is zero. The kernel and cokernel sequence now gives
$$
 (L^0/tL^0)[s^{-1}]\ \simeq\ P^\times .
$$
This continues to hold for every intermediate submodule of $\mathcal M$ containing $L^0$.

In a homogeneous free basis of $\mathcal M_\tau$ from C4 choose finitely many homogeneous columns of $L^0_\tau$ spanning at $(t,s)=(0,1)$. A square minor of full size is nonzero there and homogeneous, with degree the sum of the column degrees minus the sum of the basis degrees. Thus it remains a nonzero polynomial at $(1,z)$. This proves full rank over $\mathbf C(z)$ for **each** type, allowing different minors.

Let $\mathcal O=\mathbf C[z]_{(z)}$ and let $A_1$ be the image at $(1,z)$ of $L^0$ extended to $\mathcal O$ inside $B_1=\mathcal I\otimes\mathcal O$. The action is $\pi_z$. The ring $U(\mathfrak g)\otimes\mathcal O$ is left Noetherian by the Lie-letter filtration. The module $A_1$ is finitely generated over it and each isotype is a full lattice in the corresponding finite free isotype of $B_1$. In particular $W=A_1/zA_1$ is

* finitely generated over $U(\mathfrak g)$, hence Noetherian,
* locally algebraic for $K$, with the prescribed covariance and compact differential by passage to the quotient,
* of finite compact multiplicities, since each sublattice is finite free over the discrete valuation ring $\mathcal O$.

Apply [HW34](../HOWE.md#hw34-finite-length-in-the-algebraic-category), specifically [`HC.finiteLength_of_acc`](../../../CombUnipotent/Howe/AlgebraicCriterion.lean) of [#238](https://github.com/jiajunma/unipotentrepn/issues/238), to $W$. The degree-zero algebraic action satisfies the sheet condition because matrix inverses on the defining space are bilinear adjoints and the one extra coordinate has square a regular character. In the linear case take the trivial vacuum for this criterion. On the double cover take the square root of the determinant and its restriction to the full compact form. Rational matrix coefficients split into even and odd terms in the square root. The compact paths lift by the local square root through one. Every equivariant matrix coefficient in the rational action on $W$ is regular, since a vector has a finite compact span and one lifts a representative from a finite span upstairs. This supplies `ClassicalCover`, and the same lifted paths differentiate the quotient action. The finite isotype condition gives the criterion's finite Hom spaces by decomposing each finite test. Thus $W$ has the descending chain condition before we know finite generation for the desired induction.

The submodules
$$
 W_n=\big((A_1\cap z^n B_1)+zA_1\big)/zA_1
$$
decrease and have zero intersection. For each $\tau$, clearing denominators in a full-rank minor gives $z^{b_\tau}(B_1)_\tau\subset (A_1)_\tau$. Hence $(W_n)_\tau=0$ for $n>b_\tau$. Every vector in $W$ involves finitely many types. The descending chain condition gives **one** $n\ge1$ with $W_n=0$. Every $b\in B_1$ has $z^m b\in A_1$ for some $m$ by the same finite-type argument. If $m\ge n$, then $z^m b\in zA_1$, so $z^{m-1}b\in A_1$ by cancellation. Therefore
$$
 z^{n-1}B_1\subset A_1.
$$
By Noetherianity $B_1$ is finitely generated. Its fibre at zero is the actual induced module $I$. It is admissible by C3 and now has finite length by the same criterion. This proof works if $I=0$ and uses no uniform rank-minor bound in advance.

### Formalized lattice argument

[HW63–66](../HOWE.md#hw63-the-two-fibres-in-c6) prove this part of C6 in [#460](https://github.com/jiajunma/unipotentrepn/issues/460). The statement [constant_sections_finite](../../../CombUnipotent/LeviExtension/LatticeSpecialization.lean) takes the scalar action, the compact generation by constant sections, the original compact multiplicities, a clearing power for each constant section and ascending chains on the auxiliary fibre. It derives finite compact multiplicities there by averaging. After finding a uniform exponent $N$ it proves both chain conditions on the desired fibre by [comparing submodules at powers zero through $N$](../../../CombUnipotent/LeviExtension/LatticeReflection.lean). This last argument avoids a second application of the length criterion. The earlier construction of the lattice and of the individual clearing powers for the actual induction is still required.

[HW67–69](../HOWE.md#hw67-a-minor-in-two-parameter-charts) prove the two implications needed here in [#487](https://github.com/jiajunma/unipotentrepn/issues/487). Finite compact generation of the smaller lattice gives the ascending condition on its fibre. Columns spanning at the symbol point give a clearing power for each constant section. The [result](../../../CombUnipotent/LeviExtension/LatticeColumns.lean) uses the actual local polynomial ring, allows arbitrary orders of vanishing at zero and gives finite generation of the desired fibre. The construction of the normalized action and its symbol still belongs to C1–C5.

[HW70–72](../HOWE.md#hw70-cancellation-in-the-quotient-of-a-compact-block) use the generation hypothesis on each punctured free block in [#504](https://github.com/jiajunma/unipotentrepn/issues/504). [The specialization result](../../../CombUnipotent/LeviExtension/LatticeFreeBlocks.lean) obtains the homogeneous columns by taking the degree pieces of lifts. [The two punctured maps](../../../CombUnipotent/LeviExtension/AxisOperator.lean) are isomorphisms for any enlargement with the second generation property in C7. The actual generation problems in the family and the equivariant class comparison still need their separate proofs.

[HW73–75](../HOWE.md#hw73-generation-at-the-two-unit-points) prove the step from unit values to punctured generation for either order of the coordinates. Under the hypotheses on the initial symbol, the scaled action and the coordinate maps, [axes_of_lifts](../../../CombUnipotent/LeviExtension/LatticeLifts.lean) chooses one finite set of homogeneous lifts in the whole module and proves both punctured identifications for the resulting graded enlargement. This supplies the algebraic implication in [#510](https://github.com/jiajunma/unipotentrepn/issues/510). Generation at the first point and construction of the projections in the actual compact realization are still needed.

[HW76–78](../HOWE.md#hw76-the-scaled-lie-algebra-on-the-lattice) apply the [operator algebra of RS20](../../../CombUnipotent/AC/ReesLieNoetherian.lean) to this enlargement. Under the scaled bracket and covariance hypotheses, [finite_family_of_lifts](../../../CombUnipotent/LeviExtension/LatticeFamily.lean) gives one graded compact-stable enlargement, finite and Noetherian over the scaled operators, with both punctured isomorphisms for every block. The proof includes projections whose values lie in the span of the translates of the input. The action, initial generation and block maps still have to be realized for the inducing data.

[HW79–82](../HOWE.md#hw79-the-lattice-on-the-inducing-line) construct $A_1$ as the local span of the image at $(1,z)$. They [prove its generation](../../../CombUnipotent/LeviExtension/LineHull.lean) and derive the projected columns and the two surjections at $(1,0)$ from compatible local evaluation and split compact coordinates. [LocalEvaluation.finite_family](../../../CombUnipotent/LeviExtension/LineFamily.lean) applies HW78 to this lattice. The hypothesis at $(0,1)$ is addressed in [#541](https://github.com/jiajunma/unipotentrepn/issues/541).

[HW83–86](../HOWE.md#hw83-one-semisimple-point-as-an-operator-module) need only the semisimple fibre at $(0,1)$ for this choice of lifts. A [finite polynomial coordinate module](../../../CombUnipotent/LeviExtension/SymbolCoordinates.lean) with the prescribed kernel and action gives a finite operator quotient there. [One set of lifts](../../../CombUnipotent/LeviExtension/SymbolLifts.lean) works for every split block. [LocalEvaluation.family_of_symbol](../../../CombUnipotent/LeviExtension/SymbolFamily.lean) derives both punctured identifications and finite length under the remaining local hypotheses. This step concerns finite generation. The geometric support calculation still uses the family on the whole punctured axis.

## C7. Identifying both axes

Adjoin to $L^0$ the compact spans of homogeneous lifts in $\mathcal M$ of a finite generating set of $I$ at $(1,0)$. Such lifts exist by the Hom filtration in C4. Let $L$ be the resulting finite graded $A$-module. The first isomorphism of C6 holds with $L$ in place of $L^0$. After inverting $t$, the image of $L$ modulo $s$ spans $\mathcal I[t,t^{-1}]$ because the action is now the ordinary inducing action multiplied by $t$. The same surjective endomorphism argument, this time on $(\mathcal M_\tau/L_\tau)[t^{-1}]$ with operator $s$, proves
$$
 (L/sL)[t^{-1}]\ \simeq\ I[t,t^{-1}].
$$
Both parameters act injectively on $L$ by its embedding. Its isotypes are finite over the parameter ring by C4. Apply [S3 and S4](specialization.md#s3-two-parameters) to obtain (C). By [S1 and S2](specialization.md#s1-what-a-class-remembers) this gives the set equality
$$
 \operatorname{Supp}\operatorname{gr} I
   =\{x:(x,0)\in\overline{Z^\times(\operatorname{Supp}\operatorname{gr} X)}\}.
 \tag{C'}
$$
It also identifies all top stabilizer classes with those of a lattice on that family. Passing to weak cycles means taking their dimensions. The target support in (C') is on the Cartan slice, whereas the annihilator variety is in the full Lie dual. We use [AC05](../AC.md#ac05-the-two-support-conditions) separately for that distinction.

**Test at a reducibility point.** In a toy compact type take the inclusion $z^b\mathcal O\subset\mathcal O$ with $b>0$. The abstract lattice fibre has dimension one but its image at zero is zero. Here $W_n$ is the whole fibre through $n=b$ and zero for $n>b$. The enlargement in C7 supplies a lift of $1$. This test explains why identifying the image of the first lattice at $z=0$ with its quotient by $z$ would be invalid.

## C8. Analytic and covering details

This section spells out the background needed if starting with the [smooth Fréchet definition in the project](../../../CombUnipotent/Analysis/NativeCategory.lean). It can be separated from C4–C7 after the compact model is identified.

**Polar contraction.** Use the positive form of C1. On the real isometry group the Hermitian adjoint is $L g^{-1}L^{-1}$. On the complex compact column it is $J^{-1}g^{-1}J$. These formulas follow by moving the arguments in $B(L-,J-)$ across the isometry. In either case $g^*g$ belongs to the same matrix group. Its positive real powers preserve $B$ because positive eigenvalues pair only with their reciprocals. They commute with the required $J$ or $L$ by the real functional calculus. Thus $g(g^*g)^{-u/2}$ for $0\le u\le1$ retracts the corresponding group onto its compact form. This proves that the real compact meets every component. For the density assertion, a regular function vanishing on compact points vanishes on a complex open chart at each such point by the real-form calculation. Vanishing continues through overlapping translated Cayley charts along the contraction path by polynomial identity. Adjoining the sheet variable gives the same result by taking sums and differences over the two lifts.

**Compact double cover.** For positive rank in type $M$ the base retracts onto $\mathrm U(p)$. The determinant on $\mathrm U(p)$ induces an isomorphism of fundamental groups with the circle. Here are details to specify the amount of topology needed. The section $\operatorname{diag}(z,1,\ldots,1)$ gives a product of spaces of the circle and $\mathrm{SU}(p)$. Projection of $\mathrm{SU}(j)$ to its first column has fibre $\mathrm{SU}(j-1)$ and local sections by unitary Gram–Schmidt, adjusting the last column by a phase. For $j\ge2$ a loop in the sphere of first columns contracts. Approximate it by finitely many short great-circle arcs, deform by normalized linear interpolation, omit a point outside the arcs and use stereographic projection. One can lift this contraction starting with the original loop by subdividing the time interval uniformly. In each short step transport the previous frame by replacing its first column by the new vector, applying Gram–Schmidt to the remaining old columns and correcting the determinant. Linear independence holds whenever the two first columns have nonzero inner product. The transport is continuous and fixes unchanged frames. This reduces contraction of the original loop to the previous rank, starting at $\mathrm{SU}(1)=1$. The same transport gives path connectedness. On the circle a lifted argument gives integer winding and contracts all loops of winding zero by interpolation. A connected double cover must interchange the sheets on a loop of winding one. Otherwise lifting paths from the identity gives a global section on its component and disconnects the cover. Lifting a path in the compact form to two such covers now identifies their endpoints independently of path. This identification is a group homomorphism by multiplying lifted paths. The square-root determinant cover has the required monodromy. The rank-zero cover is the specified two-element kernel. On the Levi the pullback along the product of the two blocks identifies the deck elements, since the roots multiply. Equivalently the compact determinant on the $i$-space factors over $V'_i$ and the $i$-space in $E+LE$. The latter is the determinant on the orthogonal compact linear block via $u\mapsto u-iLu$. This gives the kernel in (7.11). Lifting paths and homotopies here only uses local inverses on evenly covered sets and subdivision of a compact interval or square.

**Differentiating the given actions.** For the scalar one-parameter definition, weak smoothness of a curve $u$ in a Fréchet space gives strong smoothness. Fix a continuous seminorm $p$ and a compact interval slightly larger than the one in use. On the Banach dual of the completed normed quotient by $\ker p$, take all evaluations on normalized finite differences of order $r$ of $u$. For each functional they are bounded by the scalar derivative bound on that interval, by iterated integration of forward differences with a common step and division by its $r$th power. Uniform boundedness gives a bound independent of the functional on its unit ball. By Hahn–Banach this bounds the differences in $p$. Equivalently the scalar $r$th derivatives on this unit ball have a common bound, by taking limits. Taylor's formula with the next derivative then makes order-$r$ difference quotients uniformly Cauchy in $p$ and gives differentiability of the resulting limits, for every $r$. Completeness supplies the derivatives. For a one-parameter action, uniform boundedness on the Fréchet source applied to first differences gives a continuous derivative operator. The uniform boundedness step follows by Baire applied to the closed sets where the supremum of a family of continuous seminorms is at most $n$, then subtracting two points of an interior neighbourhood. Products of exponentials in basis directions form local coordinates by the inverse function theorem. Differentiating their actions one factor at a time gives all mixed derivatives, continuous by local equicontinuity. For matrix one-parameter groups the exponential form follows by taking the logarithm near the identity, using commutation and the continuous additive equation, then subdividing. The same argument applies through a finite local cover.

**Moderate growth.** The extra linear factor acts through a finite-dimensional algebra of continuous operators commuting with the smaller group. Indeed restriction to the generating space in C2 embeds this algebra in its finite-dimensional endomorphism space. Vanishing there implies vanishing on $X$ by commutation with all Lie operators and then on $X^\infty$ by density. Coordinates of the restriction are continuous by evaluating at finitely many vectors. A continuous homomorphism to the units of this algebra is smooth by the matrix one-parameter argument. Its growth is polynomial in a matrix norm and the norm of the inverse. In a polar decomposition, the compact factor is bounded and the positive factor is $\exp T$ with $\|T\|$ bounded by the logarithm of the larger of these two norms. Exponentiate the bounded linear differential on $T$. This works over $\mathbf H$ in the complex realization since adjoint and positive powers preserve the quaternionic structure. Compact central sheets affect only the constant. For each seminorm on $X^\infty$ a finite operator basis gives the corresponding bound with a finite sum of continuous seminorms. Thus the full Levi action has moderate growth.

The space of equivariant smooth functions on $K_0$ with values in $X^\infty$ is a closed subspace of the Fréchet space with uniform derivative seminorms. For completeness, in finitely many relatively compact charts a Cauchy sequence has uniform limits for every derivative on compact subsets. Integrating along short coordinate segments identifies these limits as the derivatives of the zeroth limit. Use a countable family of seminorms and an exhaustion of each chart by compact subsets. The local products of C1 extend the functions smoothly to $G_{\mathbf R}$ and give continuity and smoothness of translation on compact sets by the chain rule. In right translation convention, derivatives along $k\exp(uZ)$ of $f(kg)$ use the right derivative at $kg$ in direction $\operatorname{Ad}(g^{-1})Z$. This applies to every word. Write $kg=pk_1$. Right derivatives there are $D(p)\sigma(p)$ times derivatives at $k_1$. On $K_0$ the latter are bounded by finitely many compact derivatives and source seminorms, using C4 repeatedly, or differentiating the smooth local products on a finite compact cover. The matrix norms of $p,p^{-1}$ and the norms on its diagonal blocks are bounded by a constant times those of $g,g^{-1}$. The modulus and the adjoint coefficients obey polynomial bounds by determinants and matrix multiplication. This proves the required uniform moderate estimates, and with C6 proves the Casselman–Wallach assertion for ordinary normalized sections. The compact-finite comparison in C3 suffices for cycle computations in the given charts.

## Implementation order

Use `BMSZ.Theory.LeviExtension.zero_section` from [#241](https://github.com/jiajunma/unipotentrepn/issues/241) and `BMSZ.AC.HC.finiteLength_of_acc` from [#238](https://github.com/jiajunma/unipotentrepn/issues/238). The targets in `BMSZ.Theory.LeviExtension` include `compact_sections` (C1–C3), `scaled_section_symbol` (C4), `semisimple_symbol_finite` (C5), `induced_finite` (C6), and `induced_specialization` (C7). C5 can use just invariant elements of affine algebras. C6 can use saturation of one finitely generated submodule over a local principal ideal domain. The intermediate ambient module need only be finite on each compact isotype. No uniform choice in $z$, irreducibility of $I$ or scalar action of the second Levi factor is a hypothesis.
