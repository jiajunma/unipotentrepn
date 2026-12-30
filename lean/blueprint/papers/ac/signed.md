# From complex branches to signed orbit lengths

[AC companion](README.md) · [#338](https://github.com/jiajunma/unipotentrepn/issues/338) · [JAMS (9.36)–(9.38)](https://doi.org/10.1090/jams/1082) · [A05–A06](../../../../papers/BMSZ_correction.tex#L50)

Keep the notation of [C1–C7](compact.md) and [G1–G7](eigenflags.md). We prove the weak induction identity of Proposition 9.5 by computing the cycle of the special fibre. The proof on this page only needs ranks of top fibres. It is independent of the extra stabilizer computation in [#347](https://github.com/jiajunma/unipotentrepn/issues/347).

## D1. The sign convention

Put $\alpha=1$ for $\eta=1$, $\alpha=i$ for $\eta=-1$, and $S=L/\alpha$. Thus $S$ is the normalized [grading](../../../CombUnipotent/Classical/Basic.lean). At $x\in\mathfrak p$ the sign pair $A_d$ records the dimensions of the $+1,-1$ spaces on the **bottom** $D_d/D_{d+1}$ of G1. Equivalently these are the two [`kernelEndPiece` dimensions](../../../CombUnipotent/Analysis/IntegralMarkOrbitDiagram.lean) with index $d-1$. If $S_d$ is the action on that bottom, its action on $T^jM_d$ is $(-1)^{d-1-j}S_d$. The primitive form satisfies
$$
 \beta_d(v,u)=\epsilon(-1)^{d-1}\beta_d(u,v),\qquad
 \beta_d(S_d u,S_d v)=\eta(-1)^{d-1}\beta_d(u,v).
$$
For multiplier $-1$ the two eigenspaces are in perfect duality, so the signs have equal counts. For multiplier $+1$ the restrictions are nondegenerate, and alternating restrictions require both counts even. Conversely choose the stated primitive forms on these spaces (or a perfect dual pairing), and use G1 to construct every permitted block. This proves the following table and uniqueness by graded isometry.

| Types | Odd lengths | Even lengths |
|---|---|---|
| $B,D$ | unrestricted | equal counts |
| $C,M$ | equal counts | unrestricted |
| $C^*$ | both counts even | equal counts |
| $D^*$ | equal counts | both counts even |

The matching with (9.8) is important. The kernel line of the matrix $\mathring X$ in (9.2) is spanned by $(1,i)$. The matrix with rows $(0,1),(-1,0)$ has eigenvalue $i$ there. The bottom of the length-$d$ symmetric power thus has $L_{\mathrm{St}_d}$ eigenvalue $(-1)^{\lfloor(d-1)/2\rfloor}i^{d-1}$, equal to $1$ for odd $d$ and $i$ for even $d$. Whenever signs are free, division by $\alpha$ recovers exactly the two signs on the multiplicity space. In the other cases their counts are equal. One can also construct the model of (9.6) directly from these data. Use the invariant form on the standard two-space, normalized to give a positive Hermitian form with the chosen compact operator. On the symmetric power restrict its tensor power and multiply by $(-1)^{\lfloor(d-1)/2\rfloor}$ to match the operator sign. The Hermitian form is then positive by the tensor inner product. On each multiplicity space take the classical space of the indicated type and signature as in C1. The direct sum of tensor products has the required $B,J,L$ and signature by counting alternating signs in the chains. It is isometric to the given classical space by C1. Its nilpotent has exactly these bottom counts and hence represents the required $K$-orbit. This realizes the labels without needing a choice of real nilpotent orbit.

Two consequences will be used.

* On the set of a fixed complex shape in $\mathfrak p$, the two ranks of every power on the two grading spaces sum to a constant. As both can only drop on specialization, they are locally constant there. The two bottom dimensions for $D_d$ are the differences of the ranks of $x^{d-1}$ and $x^d$ on the same input grading, using input sign $(-1)^{d-1}$ times the bottom sign. Thus each signed orbit over the top shape is open in the bounded slice. This also works on the source.
* For a quaternionic signed source every $m_d$ is even, hence $u$ and $\delta=\kappa-u$ are even. If the source has no signed orbit, use the empty-top argument in D5. The **complex** collapse table in G3 depends on $\epsilon$. The **signed** split table below depends on $\eta$. Exchanging the two quaternionic labels only in the former is essential.

## D2. Which complex graphs can contribute

Fix a signed top matrix $x$ of the induced shape. On the full complex image $Z$ let
$$
 \iota(X,s)=(-LXL^{-1},s).
$$
This preserves $Z$. On $s\ne0$ the opposite eigenspaces are exchanged, and the middle is sent to the negative conjugate, of the same complex shape by G1. Taking closure proves the claim. The fixed ambient locus is $\mathfrak p\times\mathbf A^1$.

Choose in [G6](eigenflags.md#g6-the-parameter-has-order-one-on-each-branch) a projection commuting with this involution, by averaging a projection. Then $w=(w_+,w_-)$ on $T_x$, with fixed part $T_x^+=[\mathfrak k,x]$ and negative part $[\mathfrak p,x]$. Indeed $[\,\mathfrak k,x\,]\subset\mathfrak p$ and $[\,\mathfrak p,x\,]\subset\mathfrak k$. In the completion, $\iota$ permutes the minimal primes, hence the graphs of G7. It acts on their parameters by $(w_+,w_-,s)\mapsto(w_+,-w_-,s)$. After inverting $s$ the factors form a product. The ideal of the fixed locus is generated by the differences $b-\iota b$. In a pair of exchanged factors it kills both idempotents, and in a stable factor it is exactly $(w_-)$. Thus the only possible contributions come from individually stable graphs, each giving a single copy of $\mathbf C[[w_+,s]][1/s]$. This description uses the **fixed locus** and does not take the quotient by the involution.

To determine the permutation, use a path on the incidence through a given flag. For $s\ne0$ the new positive eigenspace is $L$ applied to the old negative eigenspace. Its limit identifies the new graph. This test is valid because the incidence projection is finite locally and an isomorphism away from zero. More explicitly a path over $\mathbf C[[s]]$ starting at that flag factors through the corresponding completed factor. Its restriction to $\mathbf C((s))$ determines that factor by disjointness in G7. Applying $\iota$ identifies the factor of the transformed path. The extension of a plane along the path is unique, since the plane is the intersection of its generic span with the free ambient lattice. We use paths with explicit regular bases below.

A single flag is necessarily fixed. In the two-flag cases separate the long blocks and all the ordinary short blocks. Use a splitting compatible with the blocks in $x+s a_i$ from G6. On each ordinary block both limiting eigenspaces give the same prescribed bottom space, also seen from D3 below. Only the following choices can move.

1. **Orthogonal, $\delta\ge0$ odd.** On the symmetric plane $M_1$ choose the two isotropic lines $P,P^\vee$. Use eigenvalue $s$ on $P$ and $-s$ on $P^\vee$. Thus before applying $L$ the negative limit is the other line.
2. **Symplectic, $\delta<0$ odd.** Write the exceptional block in bottom, top order as $M_2\oplus M_2$, with $x(b,t)=(t,0)$ and form $B((b,t),(b',t'))=\beta_2(t,b')-\beta_2(b,t')$. Pick isotropic dual generators $u,v$ of the symmetric $\beta_2$ plane. For the positive flag $\mathbf C(u,0)$ choose the opposite $\mathbf C(0,v)$, and add $s$ times the split operator for this pair. Its negative eigenline is spanned by $(v,-s v)$. Thus the negative limit again gives the other line.

In the first case $S_1$ and in the second $S_2$ are orthogonal involutions on a symmetric two-space. An orthogonal involution exchanges its two isotropic lines exactly when it has one eigenvector of each sign. Indeed a scalar fixes both, while a split involution has two nonisotropic orthogonal eigenlines and hence preserves neither isotropic line. Since the preceding operation already interchanges the lines, **both** graphs are stable for the split sign pair, and **neither** is stable for a pure sign pair. This proves the exclusions as well as the candidate factor two.

## D3. Deformations inside the Cartan slice

The [paired cyclic modules of I4](insertion.md#i4-a-single-exceptional-deformation) handle both exceptional blocks in one construction. We give the small matrices separately for the range of 9.5.

We exhibit a path $x_i(s)$ in $\mathfrak p$ for each surviving flag, with $x_i(0)=x$, and compute its zero-primary part for $s\ne0$. We keep three questions separate. The **induced map on the middle of the limiting flag**, the **zero-primary part for nonzero $s$**, and the **limiting grading on that zero-primary part** need not be read from the same subquotient of the original chain. The signed calculation must use the second.

**Every ordinary block of length $d\ge2$ that contributes all its bottoms.** Use
$$
 A_d(s)=\mathbf C[s,T]/(T^{d-2}(T^2-s^2)),\qquad
 \ell(f)=[T^{d-1}]f
$$
in the basis of degrees $0,\ldots,d-1$. In this paragraph $A_d(s)$ is an algebra, while $A_d$ without argument denotes a sign pair. Let $X$ be multiplication by $T$ on $A_d(s)\otimes M_d$, and put
$$
 B_s(fu,gv)=\ell(f(-T)g(T))\,\beta_d(u,v).
$$
The involution $T\mapsto -T$ preserves the relation. Hence $X$ is skew for $B_s$, which has symmetry $\epsilon$ by (G1). The unchanged grading of D1 anticommutes with $X$ and $L$ preserves $B_s$. For the last claim, a nonzero coefficient requires the sum of the indices to have parity $d-1$, and the sign of the primitive form then gives the assertion. The Gram matrix has the same anti-diagonal as at zero and is zero before it. Thus $B_s=B(C_s-,-)$ with $C_s-1$ strictly lowering the chain index. It commutes with $L$ and is self-adjoint. Conjugating $X$ by the finite binomial $C_s^{1/2}$ transfers it to the original $B$. The transfer is the identity at zero and preserves the grading.

The positive and negative eigenspaces are generated by $T^{d-2}(T+s)M_d$ and $T^{d-2}(T-s)M_d$, so both have the indicated bottom limit. The zero-primary part is generated by $(T^2-s^2)M_d$ with chain length $d-2$. For $d=2$ it vanishes. Otherwise its bottom is $T^{d-3}(T^2-s^2)M_d$, with exactly the old bottom signs since both powers differ by two. An unselected one-chain is unchanged.

**Exceptional symmetric plane in length one.** When the pair is split, $L$ exchanges the two isotropic lines. The diagonal operator with eigenvalues $s,-s$ on the chosen pair is already in $\mathfrak p$. The two possible orders give the two flags. No zero-primary part remains in this block.

**Exceptional four-space in length two.** Keep the notation of D2. Choose $D$ on $M_2$ with $Du=u$, $Dv=-v$. Then $D$ is $\beta_2$-skew and $D S_2=-S_2D$ because the involution exchanges the lines. The matrix
$$
 X_i(s)=
 \begin{pmatrix}
    \tfrac{s}{2}D & 1\\
    \tfrac{s^2}{4}1 & \tfrac{s}{2}D
 \end{pmatrix}
$$
is skew for the displayed $B$ and anticommutes with $\operatorname{diag}(S_2,-S_2)$. On the $u$ plane its eigenvalues are $s,0$ and on the $v$ plane $0,-s$. The positive eigenline is generated by $(u,su/2)$, and the kernel is the graph $b\mapsto -sDb/2$. That graph has one sign of each kind. Changing $D$ to $-D$ realizes the other flag. The short block therefore consumes one pair of source one-chains and supplies two target two-chains with signs $(1,1)$.

**Reading the paths.** On each direct sum just constructed the $s,-s$ eigenplanes have dimension $\kappa$ and are exchanged by $L$. The kernel of their semisimple operator has the prescribed smaller signature by C5. Its nilpotent part has the source **complex** shape by the above row calculation or the table in G4. A conjugation by $K$ identifies the semisimple part with $sa$, leaving an element of $\mathfrak p'$ with the signed shape just computed. This works over an algebraic closure of $\mathbf C((s))$ as well. In particular the signed orbit on a path is determined without choosing a real form of its flag.

For the length calculation we will want $w_+=0$. Correct the path by conjugation with a formal element of $K$ through $1$. Take a complement of $\mathfrak k_x$ in $\mathfrak k$ and a Cayley chart on it, scaled so its differential is the identity. The map
$$
 (U,s)\mapsto \big(p(\operatorname{Ad}(\operatorname{cay} U)x_i(s)-x),s\big)
$$
to $T_x^+\oplus\mathbf C$ has invertible linear part by the commutator isomorphism. By G5.4 it can be solved at $(0,s)$ with $U(0)=0$. Lift through the sheet at $1$ if needed. This leaves the flag at zero and the generic signed orbit unchanged. By D2 and G6 these are exactly the generic points of the individual graphs after imposing $w_+=0$ and inverting $s$.

## D4. Why a surviving graph contributes its source length once

Put $Y'=\overline{\mathcal O'}\cap\mathfrak p'$ with its reduced ideal $J'$. Filter $\operatorname{gr}X$ by powers of $J'$. This is a finite filtration by the source bound. By exactness of compact invariants and [S2](specialization.md#s2-specialization-in-one-parameter) it suffices to handle one reduced layer $N$. Put
$$
 P^\times=(\mathbf C[K]\otimes N)^H[s,s^{-1}]
$$
with the action of C4. Choose an equivariant lattice $P\subset P^\times$ and let $M$ be its completion at $(x,0)$ in $\mathfrak p\times\mathbf A^1$. In the next argument $M$ denotes this module irrespective of the group type.

1. The full incidence equations of the image $Z$ and the equations for $\mathfrak p$ kill $P^\times$ by C5, because $J'N=0$. They kill $P$ as well by its embedding. Completion preserves injectivity of multiplication by $s$ by G5.2. By G7 the completed image ring is finite over $\mathbf C[[w_+,w_-,s]]$. On the fixed locus $w_-=0$. Hence $M$ is finite over $A=\mathbf C[[w_+,s]]$. Taking the fixed locus here uses the ambient linear equations for $\mathfrak p$. They generate all differences $b-\iota b$ in the completed ring. Ambient power series differences lie in the ideal of the negative linear coordinates, and those coordinates are themselves differences divided by two.
2. The central support of $P$ is contained in $\overline{\mathcal O}\cap\mathfrak p$ by G2–G4 and S2. Denote its **orbit bound** ideal by $J=I(\overline{\mathcal O}\cap\mathfrak p)$. The completion of this reduced bound at $x$ is the completion of $Kx$, with coordinates $w_+$. Indeed the orbit is open by D1. The argument in G6 identifies its tangent space with $[\mathfrak k,x]$. For the upper bound on that tangent space, the underlying full-orbit tangent lies in $T_x$ by the same rank argument and must also be in $\mathfrak p$. The converse and local coordinates follow from compact-complex Cayley conjugation and G5.4.
3. The completed central module $M/sM$ has a finite filtration by $J$-powers with successive pieces free over $\mathbf C[[w_+]]$. They are the completions of the reduced layers on that orbit, locally free by S1, and completion is exact. Thus $M/sM$ is free over that power series ring by lifting bases across the successive free quotients. Its rank is precisely the sum of the central layer ranks at $x$. It is important to take these layers before evaluating at $x$.
4. Lift a basis of $M/sM$ to $M$. Nakayama gives a surjection from a free $A$-module of that rank. A relation reduces to zero coefficients modulo $s$. Divide by $s$ and use its injectivity on $M$ to obtain another relation. Iteration puts every coefficient in $\bigcap_n s^n A=0$. Hence $M$ is free over $A$. The rank to compute is therefore the dimension after setting $w_+=0$ and passing to $\mathbf C((s))$.
5. By D2 the scalar ring at this last step is a product of one copy of $\mathbf C((s))$ per stable graph. Its factors act by the evaluations in D3. This is the fibre of $P^\times$ on those paths, since completion of a finite module is base change, and the paths with their corrected coordinates give the maps from the original affine ring. Over an algebraic closure conjugate to $sa+y$. The [geometric evaluation in CFM4–CFM5](compact-fibres.md#cfm4-changing-the-field-and-evaluating-the-total-matrix) identifies the corresponding vector space with the source fibre $N_y$. All identities in C5 extend under scalar extension, since invariants are the kernel of the difference of the coaction and the trivial coaction, and field extension is exact. Ranks are unchanged by this field extension. In particular a source layer vanishing at that signed orbit contributes zero. Such a vanishing is automatic for a layer supported on the boundary of $\mathcal O'$ by G4.

**Why the graph quotient is the tensor fibre.** Write $R=\mathbf C[[w_+,s]]$, $B$ for the completed Cartan quotient and $F=\mathbf C((s))$ for the transverse field. For a fixed graph $i$ let $\chi_i:B\to F$ be its evaluation and $e_i$ the corresponding coordinate idempotent in $F\otimes_R B$. In $T=F\otimes_R M$ there is a canonical isomorphism
$$
          T/(1-e_i)T \ \simeq\ F\otimes_{B,\chi_i}M .
$$
The map from left to right sends $c\otimes m$ to $c\otimes m$. Indeed a tensor $c'\otimes b$ from the scalar algebra acts on the target by $c'\chi_i(b)$. Hence $1-e_i$ annihilates the target. In the other direction the same formula is balanced over $B$, since $(1\otimes b)-\chi_i(b)$ belongs to the complementary idempotent ideal. The two maps fix pure tensors and are inverse. This also proves that the choice of a uniform scalar denominator in the product decomposition has no effect on the ranks. The empty product forces $T=0$.

To return to the affine module, let $B_0$ be its coordinate algebra modulo the image and Cartan equations. The completion comparison in G5 identifies $M$ with $B\otimes_{B_0}P$. The map
$$
    c\otimes(b\otimes p)\longmapsto c\,\chi_i(b)\otimes p
$$
has inverse $c\otimes p\mapsto c\otimes(1\otimes p)$. Since $\chi_i(s)\ne0$, extending from $P$ to $P[s^{-1}]$ leaves this fibre unchanged, with inverse on fractions given by multiplication by $\chi_i(s)^{-r}$ for denominator $s^r$. These are tensor identities and require no flatness of the transverse restriction.

**Sum on the affine localization.** Let $R_0=\mathbf C[[w_+]]$, $R=R_0[[s]]$ in the sense of the joint series ring, and $B$ the completed Cartan quotient, finite over $R$. Let $A$ be the affine coefficient algebra, $s_A$ the affine parameter, with the same image $z$ in $B$ as $s$. Take a finite $A$-module $P$, put $M=B\otimes_A P$, and assume $z$ acts injectively on $M$. Write $J$ for the orbit ideal in $B$ and $C=M/zM$. Suppose $J^nC=0$ and $J^jC/J^{j+1}C$ is free over $R_0$ of rank $d_j$. Suppose the product above gives $e:F\otimes_R B\simeq F^I$, with $F$ obtained by setting all orbit coordinates to zero and taking the fraction field in $s$.

For every $i$ the character $\chi_i(b)=e(1\otimes b)_i$ sends $z$ to the transverse variable, which is nonzero in $F$. Its restriction to $A$ extends to exactly one character $\psi_i$ on $A[1/s_A]$. In fact a fraction $a/u$ must go to $\chi_i(a)/\chi_i(u)$ by multiplication by the invertible denominator, and the localization gives that extension. For any model $P^\times$ of the localization of $P$ we have
$$
  \sum_{j=0}^{n-1} d_j
    =\sum_{i\in I}\dim_F(F\otimes_{A[1/s_A],\psi_i}P^\times).
$$
Indeed the images of a finite set of generators of $P$ generate $M$ over $B$ and products with generators of $B$ over $R$ generate $M$ over $R$. Apply the preceding lifting argument to obtain the left side as the transverse dimension. Split it by the idempotents and use the two explicit tensor isomorphisms above on each summand. The empty sum is zero. This argument applies before replacing $P^\times$ by regular covariants and does not infer the ranks of those covariants from the degree of the finite map.

**Coordinates at the given signed point.** Use $T$ of the target complex shape in the Cartan slice with signed diagram $D$, and any linear chart centred at $(T,0)$ with parameter polynomial $s_A$. Take $A$ to be the polynomial ring of this chart. Map it to the completion of the reduced incidence image and then to the quotient $B$ by the original Cartan equations. In particular $s_A$ maps to the very same $z$ used above. No reduced quotient of $B$ is taken.

The involution on the original image preserves the centre, so it acts on the completion and permutes the minimal primes by contraction. Use the coordinates of G7 with the positive and negative orbit directions of D2. Each fixed prime gives a projection $v_i$ obtained by setting the negative coordinates to zero in its graph. The map to the product of these projections kills the Cartan equations. It contains the diagonal section in the remaining variables, and the two parameter power bounds of D3 kill its kernel and cokernel on the quotient after inverting $z$. Hence the product comparison on the transverse field sends $1\otimes \bar a$ to the tuple obtained by applying the transverse substitution to $v_i(a)$, for *every* ambient polynomial $a$. This proves the hypotheses on the scalar ring and recovers the affine characters in the preceding sum. The fixed index set has size one in the ordinary case. In the exceptional case D2 gives size two for a split pair and zero otherwise. For an empty set the argument forces the layer sum to be zero. For a nonempty set the dimensions must still be computed on the localized module. This last comparison follows below.

Extend to an algebraic closure of $F$ and conjugate the path to $sa+y$. First impose the equations for the split projection and the parameter in [CF4](compact-generation.md#cf4-what-happens-to-the-actual-fibres). They are invariant. Averaging a finite sum expressing a relation in these generators averages only its coefficients, so the kernel on invariants is exactly the ideal they generate there. The quotient before invariants has the full covering stabilizer $H$ as compact-coordinate fibre. Evaluation of invariant sections at $1$ has inverse $v\mapsto(h\mapsto h^{-1}v)$. In this quotient the coordinate matrix is $sa+j(y)$. The remaining ambient linear coordinates generate the entire ideal at $y$ in the effective middle algebra, because linear functionals on the embedded middle extend to the ambient plane. Thus the quotient is $N/\mathfrak m_y N$. If this fibre is zero the contribution vanishes. The use of fibre dimension here applies to each reduced layer separately. Tensoring the entire original symbol with a residue field before taking the layers can lose multiplicity.

Summing the ranks over the $J'$-layers gives the weak coefficient of the source signed orbit. Summing over the surviving graphs gives the coefficient at $x$. The equality of classes in C7 passes to each top orbit of this common bound by S1. This proves the length assertion for the actual induction, including a source with nonreduced symbols. It also explains why an intersection of two graphs at $s=0$ can yield length two even though the reduced base point is a single point.

## D5. The complete formula

For a source sign sequence $A=(A_1,A_2,\ldots)$ write $[P,Q\mid R]_A$ for the target sequence
$$
 (P,\ Q,\ A_1-R,\ A_2,\ A_3,\ldots).
$$
A negative coordinate gives the zero term. The notation $e_b=(b,b)$ includes $e_0=(0,0)$. Each pair $P$ or $Q$ in the table denotes a **separate** output. An unrestricted split consists of nonnegative integers $a,b$. In a quaternionic row impose the indicated coordinate parity, in addition to even $\kappa$. In the negative rows impose $R\le A_1$ coordinatewise.

| Type | Range | Output $[P,Q\mid R]_A$ | Coefficient |
|---|---|---|---:|
| $B,D,C^*$ | $\delta\ge0$ even | $[e_0,e_{\delta/2}\mid e_0]_A$ | $1$ |
| $B,D$ | $\delta\ge0$ odd | $[e_1,e_{(\delta-1)/2}\mid e_0]_A$ | $2$ |
| $B,D,C^*$ | $\delta<0$ | $[(a,b),e_0\mid(a,b)]_A$, $a+b=-\delta$, both even in $C^*$ | $1$ |
| $C,M,D^*$ | $\delta\ge0$ | $[e_0,(a,b)\mid e_0]_A$, $a+b=\delta$, both even in $D^*$ | $1$ |
| $C,M,D^*$ | $\delta<0$ even | $[e_{-\delta/2},e_0\mid e_{-\delta/2}]_A$ | $1$ |
| $C,M$ | $\delta<0$ odd, $t=(1-\delta)/2$ | $[e_{t-1},e_1\mid e_t]_A$ | $2$ |

**Derivation.** For ordinary length at least three D3 keeps the sign and removes two boxes. In the nonnegative range the remaining two-chains are precisely the new $Q$ and must satisfy D1. The orthogonal exception contributes the split one-pair from D2. In the negative range each old one-chain left unchanged must be restored to the source on reversing the calculation. This gives $R=P$ except in the symplectic exception, where the zero-primary plane in D3 contributes another $e_1$. Thus $R=e_t$ but $P=e_{t-1}$. No choice of which identical old chain is used appears in the flag count. The only coefficient larger than one comes from the two stable graphs in D2. Conversely every entry satisfying the indicated inequalities gives a valid diagram. The long pairs retain their D1 parity. The displayed pairs have that parity, and the two added boxes on each lengthened chain contribute one of each sign. In the exceptional cases the remaining split plane or split pair of two-chains gives exactly the missing balanced contribution. Thus the total signature increases by $(\kappa,\kappa)$. Existence of a permitted split in the negative range follows from $-\delta\le u-c'_2$ and the evenness of the appropriate counts. In the last row the available total is even, hence at least $1-\delta$. The [existing signed calculation](../../../CombUnipotent/Orbit/SignedInduction.lean) and [linear extension](../../../CombUnipotent/Orbit/InductionCycle.lean) express these rules as `SYD.inductionMap`. Distinct free choices differ at the first or second length, and the source is recovered from the target for fixed $\kappa,u$ by restoring $R$.

**Empty top and strict source bound.** The source orbit in (9.33) is a complex orbit. Its signed set may be empty. More generally, assume the weak source cycle is zero at this bound. By B5 its symbol support misses the entire top orbit. The complement of that orbit in its closure is closed, since equality in the power rank bounds defines the open orbit by G1. Thus the closure of the full complex saturation of the source support still misses the top. Use this smaller closed set for $Y$ in G2. The support equality of C7 puts every target symbol point in the resulting central image. A point of shape $\mathcal O_2$ would have a flag whose middle has shape $\mathcal O'$ by G4, which is impossible. Hence all target top coefficients vanish. In particular the annihilator bound from [PJD1–PJD3](induction-bound.md) and (9.38) hold even if no source signed diagram exists. Apply the assertion that $\delta$ is even for a quaternionic signed source only after such a diagram has been chosen. No parity assertion of that kind is used to obtain the complex bound.

**The two sheets and the two propositions.** In type $M$ write $z$ for the nontrivial central element over $1$. On the product Levi the element $(z,z)$ acts trivially, and $(z,1)$ and $(1,z)$ have the same image. The idempotents $(1\pm z)/2$ split the extended source into two closed invariant summands, preserving the growth bounds. Taking sections and taking compact-finite vectors commute with this finite splitting. On the induced sections left translation by $z$ is the original central action by right covariance and centrality. The trace symbols and the flag set are unchanged. The genuine summand has matching negative signs and the positive summand factors through the matrix group. Both have the same rank rule, and the ranks add by B4 and B6. Thus the statement of Proposition 9.5 on p. 69 also covers the positive summand. Proposition 10.5 on p. 71 expressly assumes genuineness in type $M$. Use the negative summand there. The two-graph factors in the table count different isotropic lines, with no contribution from the number of lifts of a frame.

**Proposition 9.5.** Let $X^\infty$ be as in C1, with arbitrary continuous Levi extension and trivial radical action. For the signatures of §9.6 take $\kappa>0$, even in quaternionic type, and $\kappa\ge c'_2$. Use the induced complex orbit $\mathcal O$ of G3. Then normalized smooth induction is $\mathcal O$-bounded and
$$
 \big(\operatorname{AC}_{\mathcal O} I\big)^{\rm weak}
   =\operatorname{Ind}^{s_2}_{s'}\big(
          (\operatorname{AC}_{\mathcal O'} X)^{\rm weak}\big).
 \tag{9.38}
$$
Indeed C6 gives finite length, G2–G4 give the symbol support bound, and [PJD1–PJD4](induction-bound.md) give the annihilator bound directly from the source hypothesis. For the graded statement no reverse comparison is used. D4 and the table prove the identity pointwise, then additively. This includes all the linear, genuine and quaternionic cases. In particular it proves the cycle statement when the chosen source orbit bound is strict. In that case every top output vanishes. The distributional assertion of Appendix A.3 is independent of this proof.

### Checks in small ranks

1. Orthogonal zero middle of dimension zero with $\kappa=1$. The compact signature of the target is $(1,1)$. Both isotropic lines of the plane survive at $x=0$. A line of inducing data gives a two-dimensional compact picture, since $\mathrm O(1)\times\mathrm O(1)$ modulo the diagonal has two points. The resulting coefficient is $2$.
2. Symplectic zero orbit on a plane, $\kappa=1$. Now $A_1=(1,1)$, $\delta=-1$ and $t=1$. On the target four-space the two length-two rows must be split. The other two choices $(2,0),(0,2)$ satisfy the total signature but give no stable graph. The split pair contributes twice. The printed last pair $e_t$ in place of $e_{t-1}$ would give six boxes instead of four. This is the [checked counterexample](../../../CombUnipotent/Orbit/SignedInduction.lean) `negative_odd_example`.
3. Orthogonal zero orbit with $A_1=(2,1)$ and $\kappa=2$. The admissible leftover one-row pairs are $(1,0)$ and $(0,1)$. They give respectively $(1,1)$ and $(2,0)$ at length three. Each occurs once, including the first choice when two positive one-chains were available.
4. A zero-dimensional middle with $\kappa=2$ in $C^*$ gives $Q=(1,1)$ only. In $D^*$ it gives $Q=(2,0)$ or $(0,2)$, each once. This tests the different roles of $\epsilon$ and $\eta$.
5. At $\delta=0$ the nonnegative rules give the same operation for all types, adjoining two empty short groups. The formula is linear for an empty support and for a zero top class. The metaplectic kernel acts on the fibres and fixes the flag set, so it does not multiply a rank.

## Lean verification for D1–D5

[ACPI1–6](../VERIFICATION.md) prove the [Cartan permutation](../../../CombUnipotent/Orbit/Eigenflag/CartanPrimeLabel.lean) and [`symmetric_branches`](../../../CombUnipotent/Orbit/Eigenflag/SymmetricBranches.lean) under the partition, positive block size, second column bound, ambient sign and induced top matrix hypotheses. The scalar is the original incidence parameter. On its complement every factor moved by the permutation disappears. The fixed factors are power series branches in the positive directions and the parameter, with the parameter inverted. [`signed_geometric_length` and `term_geometric_length`](../../../CombUnipotent/Orbit/Eigenflag/SignedGeometricLength.lean) identify the empty case and compute the special **ring** length after saturation. The geometric multiplier agrees with the one in the signed map.

[ACPI7](../../../CombUnipotent/Orbit/Eigenflag/WeightedGraphLength.lean) proves that for a module embedded compatibly in a finite product of free branch modules, with the image containing a scalar power of that product and the specified common residue ring, the localized length of the scalar quotient is the sum of the ranks. This does not supply the comparison for the actual induced module. In particular the residual signed orbit in D3, the ranks of the layers in D4 and their identification with the coefficient of the actual specialization still have to be proved.

[ACPI11–12](../VERIFICATION.md) prove the module arguments in D4.3–4. The [orbit power calculation](../../../CombUnipotent/Orbit/Eigenflag/OrbitPowerBasis.lean) uses the ambient ideal powers as submodules over the orbit parameter ring. For a finite filtration with free layers it gives a basis of their total rank. The [regular scalar argument](../../../CombUnipotent/Orbit/Eigenflag/ScalarBasis.lean) lifts any specified basis of the reduction. The proof applies Nakayama to the kernel of the resulting map from a finite free module, using regularity on the target. It includes the empty basis. The [dimension after base change](../../../CombUnipotent/Orbit/Eigenflag/ScalarBasisDimension.lean) holds for any homomorphism to a field. These facts still require formation of the actual completed layers and their comparison with orbit fibres.

[ACPI13, ACPI15 and ACPI17](../VERIFICATION.md) split the [actual Cartan quotient on the transverse field](../../../CombUnipotent/Orbit/Eigenflag/SymmetricGraphSlice.lean), sum the [individual quotient dimensions](../../../CombUnipotent/Orbit/Eigenflag/GraphSliceRank.lean) and prove the [rank formula on the actual scalar quotient](../../../CombUnipotent/Orbit/Eigenflag/TransverseLayerRank.lean) for regular scalar action and successive free orbit layers. [ACPI19](../../../CombUnipotent/Orbit/Eigenflag/GraphTensorEquiv.lean) identifies each quotient with the tensor fibre at its own evaluation. [ACPI20](../../../CombUnipotent/Orbit/Eigenflag/CompletedPuncturedFibre.lean) proves the comparison with evaluation after localization and its inverse on fractions. The graph set may be empty. [ACPI21](../../../CombUnipotent/Orbit/Eigenflag/SignedAffineLength.lean) proves the sum for the localized module, including uniqueness of the individual localized characters, under the same regularity and layer hypotheses ([#752](https://github.com/jiajunma/unipotentrepn/issues/752)). See the [proof of A-9.5](induction-proof.md) for the geometric comparisons still needed.

For [#338](https://github.com/jiajunma/unipotentrepn/issues/338) the remaining targets include `weak_specialization_eq_inductionMap` and `BMSZ.Theory.LeviExtension.direct_weak_induction`. Use [the existing conclusion](../../../CombUnipotent/LeviExtension/Induced.lean) with C1–C7, G1–G7 and D1–D5 in place of the support, Schmid–Vilonen and wavefront hypotheses. Use [PJD1–PJD4](induction-bound.md) for the additional annihilator statement. Prove the unmarked rank formula on both signs before applying the genuine comparison in 10.5.
