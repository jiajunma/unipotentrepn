# Primitive vectors for the largest remaining bad height

[AC companion](README.md) · [#651](https://github.com/jiajunma/unipotentrepn/issues/651) · [#652](https://github.com/jiajunma/unipotentrepn/issues/652) · [Counting v4 2.20 and §9](https://arxiv.org/abs/2205.05266v4) · [JAMS 2.3](https://doi.org/10.1090/jams/1082) · [Central projection](mixed-pbw.md) · [Stable growth](detection.md)

Remove one pair of rows of the **largest bad height** $k>0$ from a mixed dual diagram. Other pairs of this height may remain. On the complex isometry side take an isotropic $k$-plane $F\subset V$ and write
$$
 V'=F^\perp/F,\qquad G'=G(V'),\qquad
 P=P_F,\qquad \mathfrak l=\mathfrak{gl}(F)\oplus\mathfrak g',
 \qquad h=\frac{\dim V-k-\epsilon}{2}.
$$
Use the full isometry groups of a symmetric or alternating form of symmetry $\epsilon=1$ or $-1$, as in [PH1](triangular-detection.md#ph1-lines-at-a-fixed-matrix). Write $\mathfrak n,\bar{\mathfrak n}$ for the two radicals in a paired frame and $U,U'$ for the ambient and residual enveloping algebras. The ambient and residual parameters are $\lambda,\lambda'$. Up to signs and permutation $\lambda$ is the concatenation of $\rho_k$ and $\lambda'$ by [PB2](mixed-pbw.md#pb2-one-flag-for-each-added-bad-pair). Denote the residual greatest stable quotient by $B'=U'/I_{\lambda'}$.

## FW1. The string forced by the central polynomial

Let $Z$ be a left $U$-module at the invariant character $\chi_\lambda$. Suppose it has a compatible locally finite algebraic action of $\mathrm{GL}(F)N$ where $N$ has Lie algebra $\mathfrak n$. Compatibility means covariance for the adjoint action on $U$ and
$$
                 d(A)z=A z + h\operatorname{tr}_F(A) z
       \qquad(A\in\mathfrak{gl}(F)+\mathfrak n).
 \tag{FW1}
$$
The trace is zero on the radical. This is a condition on the extra action. The individual Lie algebra character $-h\operatorname{tr}_F$ need not integrate.

Set $T=Z^{\mathfrak n}$. Every nonzero $Z$ has $T\ne0$. In a nonzero finite algebraic span take a largest weight of the dilation of $F$. The radical has strictly positive weights one and two when the corresponding blocks occur. A vector of the largest weight is killed by the entire radical. The argument also works with a zero radical.

We claim that $\mathrm{GL}(F)$ acts trivially on $T$ and that the invariant center of $U'$ acts there by $\chi_{\lambda'}$. Both Levi actions preserve $T$ by the parabolic brackets. In a nonzero finite $\mathrm{GL}(F)$-span in $T$ decompose into integral diagonal weights as in [M1](marks.md#m1-why-the-marks-classify-the-lines). Choose one of largest squared Euclidean norm and permute its entries into decreasing order, allowing ties. Write this weight as $\tau$. Each strictly upper elementary letter kills its vectors since the target weight would have larger norm. Therefore the actual left highest weight is $\tau-h(1,\ldots,1)$ by (FW1).

Here is the central computation without choosing any residual character on a subquotient. Put
$$
  P_\lambda(s)=\prod_{j=1}^{\operatorname{rank}\mathfrak g}(s-\lambda_j^2),
  \qquad P'(s)=\sum_{j=0}^{\operatorname{rank}\mathfrak g'}
                 (-1)^j z'_j s^{\operatorname{rank}\mathfrak g'-j},
$$
where the $z'_j$ are the residual invariant words evaluated by elementary symmetric polynomials in the squared shifted coordinates and $z'_0=1$. They exist and generate by [Z4](trace.md#z4-singular-rows-and-an-optional-center-check). For a highest vector $v$ just selected,
$$
 P_\lambda(s)v=
   \prod_{i=1}^k \left(s-(\tau_i+(\rho_k)_i)^2\right)\,P'(s)v .
 \tag{FW2}
$$
Indeed order the ambient central polynomial in opposite, Levi and positive blocks. Terms ending in $\mathfrak n$ vanish. In the pure Levi term the polynomial factors by [PB1](mixed-pbw.md#pb1-the-central-scalar-on-a-parabolic-quotient), since $\rho_{\mathfrak n}=h\operatorname{tr}_F$ by [FO2](flag-orbits.md#fo2-charts-and-the-action-on-the-fibre). This is an identity in the invariant Levi center by injectivity of both central polynomial maps and their tensor product. In the linear center we evaluate on $v$ by the triangular order. The shift cancels the $-h$ in its left highest weight. The residual words commute with this evaluation. This proves (FW2), also when $\mathfrak g'$ has rank zero.

Apply a linear functional equal to one on $v$. It follows that the scalar product on the right divides $P_\lambda$. In particular the $k$ strictly decreasing numbers
$$
                  \nu_i=\tau_i+(k+1)/2-i
$$
all belong to the signed list of ambient entries. Each has the residue $(k-1)/2$ modulo the integers. The good rows have the other residue, including after a sign change. Every bad row has length at most $k$. There are only $k$ possible distinct values, the entries of $\rho_k$. Hence $\nu=\rho_k$ in order, so $\tau=0$. The **largest norm** in the finite span was zero. All its weights therefore vanish. Elementary letters shift weights and hence act by zero. Torus and elementary matrices generate, proving triviality on $T$.

Every $v\in T$ now satisfies (FW2) with $\tau=0$. Cancel the known monic factor in the vector-valued polynomial by comparing highest coefficients successively. This gives $P'(s)v=P_{\lambda'}(s)v$, proving the entire invariant central assertion. For example at two bad pairs of height four the signed possibilities of the required residue are still $3/2,1/2,-1/2,-3/2$. The cancellation removes exactly two factors for each of $9/4$ and $1/4$. In even orthogonal type the calculation keeps both extensions of the invariant evaluation.

## FW2. Freeness and exactness

The same reasoning applies to every equivariant subquotient. All dilation weights on $Z$ are nonpositive. Indeed every vector is in a finite span whose largest weight occurs on a primitive vector and so is zero. Consequently $T$ is exactly the weight-zero space, and taking $T$ is exact on these modules by extracting the coefficient of degree zero. It detects every nonzero object.

On $T$ let the left parabolic letters act by their given action, in particular the linear letters by $-h\operatorname{tr}_F$. Then
$$
      U\otimes_{U(\mathfrak p)}T
               = U(\bar{\mathfrak n})\otimes_{\mathbf C}T
                   \ \longrightarrow\ Z,\qquad u\otimes t\longmapsto ut
 \tag{FW3}
$$
is an isomorphism. On the left take the adjoint group action on the words and the given action on $T$. This is well defined by covariance. The radical group is trivial on $T$ by exponentiating the nilpotent letters, and the action on words of bounded order is algebraic. Differentiation on the tensor gives (FW1) by moving the right-hand letter to $T$. By PB1 and FW1 the invariant center acts with the same character on $1\otimes T$, hence on the whole module. The weight-zero space is exactly $1\otimes T$ since opposite letters have strictly negative weight. Both kernel and cokernel of (FW3) have zero weight-zero space. They vanish by detection.

For a finite left $U$-module $Z$, the space $T$ is finite on the left over $U'$. Expand finite generators in (FW3) and take the $U'$-span of the finitely many coefficients. It is a parabolic submodule of $T$. Its induced space in (FW3) contains all the generators. Taking weight zero proves the assertion. This proof also shows that all the isomorphisms commute with any extra right action preserved by the dilation.

## FW3. A coefficient module on both sides

Suppose $Z\ne0$ is finite on the left, carries a commuting right $B'$-action and has a compatible algebraic action of the full $P$ satisfying
$$
          d(Y)z=Yz-z b'(Y_0)+h\operatorname{tr}_F(Y)z
                   \qquad (Y\in\mathfrak p).
 \tag{FW4}
$$
Here $Y_0$ is its residual projection, $b':U'\to B'$ is the quotient, and covariance on the right is by the residual adjoint action. We prove that $T$ contains a nonzero simple equivariant bimodule $T_0$ with **both** actions factoring through $B'$.

On $T$ the residual group acts with differential $L_Y-R_Y$ for left and right multiplication. Enlarge a finite list of left generators to a finite-dimensional $G'$-stable span $S$. It also generates on the right. Indeed on this span a left letter is a right letter plus an operator preserving the span. Commuting the resulting right letter past the remaining left letters proves
$$
                 U'_j S = S U'_j
$$
by induction in both directions. This filtration is good on either side. Its subspace and quotient filtrations on each equivariant subquotient are good by [B2](cycles.md#b2-good-filtrations-and-the-symbol-module). Two good filtrations differ by bounded shifts by the generator proof of [B6](cycles.md#b6-independence-and-exact-sequences-for-pair-modules).

Put $d'=\dim\mathcal O'$ for the residual mixed top. On every nonzero equivariant subquotient $Q$ the right support lies in $\overline{\mathcal O'}$ by PB2. If it had dimension $e<d'$, filtration growth would be $O((j+1)^e)$ by [P6](annihilator.md#p6-growth-for-a-module-of-the-pair). But choose finite right generators in a finite level. Evaluation on them embeds $U'/\operatorname{Ann}_{\rm left}Q$ into a finite sum of copies of $Q$ with a bounded order shift. The left invariant character is the one in FW1, so [N1](detection.md#n1-the-two-estimates) requires growth at least $c(j+1)^{d'}$, a contradiction. Thus every nonzero subquotient has positive length at some generic prime of a maximal-dimensional component of $\overline{\mathcal O'}$ on the right. There are finitely many such primes. The lengths are finite since the localized modules are finite with support only at the closed point of the local ring. The sum of the lengths is additive using induced filtrations and bounds the length of every strict chain in $T$. Choose a minimal nonzero equivariant sub-bimodule $T_0$.

Its left annihilator $J$ is stable, and the preceding evaluation bound gives word growth at most $O((j+1)^{d'})$ for $U'/J$. The product of nonzero stable ideals in this quotient is nonzero. Each acts onto $T_0$ because the image is a nonzero equivariant sub-bimodule. The quotient is right Noetherian and there are at most two actions on ideals by [N1](detection.md#n1-the-two-estimates). If $J\subseteq I_{\lambda'}$ were strict, [N3](detection.md#n3-a-strict-growth-argument-with-a-finite-group-of-components) would give strict growth drop, contradicting N1 for $U'/I_{\lambda'}$. The inclusion itself follows from [Z1](trace.md#z1-central-projection-and-the-correct-ideal) and FW1. This proves the assertion. In particular the argument works for the two-factor algebra of [FC1](flag-center.md#fc1-splitting-the-ideal). We use no ordinary irreducibility after forgetting a component group.

We have obtained inside $Z$ an equivariant sub-bimodule $M=U(\bar{\mathfrak n})\otimes T_0$ as in (FW3). Its left action factors through the ambient greatest stable quotient since it is induced from the linear scalar $-h$ and the residual quotient. Indeed its annihilator contains the stable parabolic core in PB1. This core equals the greatest ideal by [FL2](flag-lift.md#fl2-the-map-at-the-top) and [FR1](flag-refinement.md#fr1-there-is-no-error-ideal-on-the-boundary) after the antipode. For a single first plane with an arbitrary mixed residual quotient the identification follows by the prefix comparison [FR2](flag-refinement.md#fr2-coarse-and-fine-operator-maps). The antipode fixes the invariant character and preserves the greatest stable ideal.

For [#651](https://github.com/jiajunma/unipotentrepn/issues/651) the proposed targets are `BMSZ.AC.FlagLift.largest_string`, `opposite_free` and `primitive_coefficients`. The first two need only (FW1), the shape of the parameter and the invariant character. The bimodule argument in FW3 uses the right quotient explicitly. It selects a submodule that survives on actual global sections, which will be used in [#652](https://github.com/jiajunma/unipotentrepn/issues/652).
