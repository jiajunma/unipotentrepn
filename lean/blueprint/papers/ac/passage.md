# Compact-finite vectors, the vacuum and the quotient maps

[AC companion](README.md) · [AC02–AC04](../AC.md#ac02-leading-terms-and-the-full-quotient) · [JAMS 6.1–6.2, 8.4, (10.2)](https://doi.org/10.1090/jams/1082) · [A02](../../../../papers/BMSZ_correction.tex#L28)

Here we identify the **maps** into the actual smooth and integral quotients. In particular we do not assume equality of the full algebraic and smooth theta lifts. Throughout $K_0$ is a real compact group in [C1](compact.md#c1-the-actual-groups), $K$ its complexification with the prescribed cover. A prime refers to the source. Write $W$ for the target, $V$ for the source, $X$ for the polarization in [T1](doubling.md#t1-a-point-of-the-joint-space), $Y$ for its opposite. Let $E^\infty$ be the given source and $E$ its $K'_0$-finite subspace. We use the [smooth category](../../../CombUnipotent/Analysis/NativeCategory.lean) of the project. The two chain conditions on submodules of the compact-finite space are part of the Casselman–Wallach hypothesis. The extension to an algebraic compact group and verification of the Lie relations will be proved.

## V1. An elementary compact approximation

This supplies [#349](https://github.com/jiajunma/unipotentrepn/issues/349) and the compact arguments of C2. The following proof also avoids any classification of irreducible compact types.

Embed $K_0$ faithfully in a finite-dimensional unitary group using the defining matrix and, in type $M$, the scalar sheet coordinate. Add a trivial coordinate so that the total dimension $l$ is positive. Write $U(k)$ for this matrix and put
$$
 b(k)=\tfrac12+\tfrac1{2l}\operatorname{Re}\operatorname{tr}U(k),
 \qquad b_m=b^m\Big/\!\int_{K_0} b^m .
$$
Use the normalized mean constructed in [CFM1](compact-fibres.md#cfm1-a-compact-mean-from-finite-dimensional-spaces), which also gives a direct concentration estimate with continuous tests. Then $0\le b\le1$ and $b(k)=1$ exactly at the identity, by the squared distance of $U(k)$ from $1$. The denominator is positive. Outside any neighborhood of $1$ the maximum of $b$ is less than a number $c<1$ attained as a lower bound on a smaller neighborhood. Its mass estimate shows $\int_{\rm outside}b_m\to0$ geometrically. Every $b_m$ is the restriction of a regular function of the matrix, its inverse and the sheet and its inverse, since complex conjugation of a unitary entry uses the inverse transpose. The translates belong to a finite-dimensional space by matrix multiplication.

For any continuous representation $\pi$ on a Fréchet space the vectors
$$
 T_m v=\int b_m(k)\pi(k)v\,dk
$$
are compact-finite by translation of the test and converge to $v$. Apply the neighborhood argument to each continuous seminorm of $\pi(k)v-v$, bounded on this compact set. The integrals exist by finite sums on partitions of small oscillation in the first $j$ seminorms, letting $j$ grow. Refinement bounds the difference by the oscillation and completeness gives existence and commutation with continuous linear maps.

If $v$ lies in a finite-dimensional invariant subspace $D$ then $T_m|_D$ tends to the identity in matrices and is invertible there for large $m$. Write $v=T_m u$ with $u\in D$. The formula
$$
 \pi(h)v=\int b_m(h^{-1}k)\pi(k)u\,dk
$$
is a finite sum of regular coefficients of $h$ times fixed vectors. The same argument applies to a locally finite abstract representation with continuous coefficients, integrating only in $D$. Inverse matrices are linear in the entries on the full bilinear isometry group. The square of the sheet and its reciprocal are matrix polynomials, by the determinants on the dual grading spaces. An odd power of the sheet times a matrix polynomial can be written using the vacuum $\zeta$, whose sheet exponent is odd in type $M$. Thus even after multiplication by $\zeta$ every coefficient has precisely the form $a+\zeta b$ of [`AC.Rational`](../../../CombUnipotent/AC/Module.lean). This includes both central characters.

For uniqueness on the matrix group, a compact-complex matrix $g$ has its positive polar factor $P=(g^\dagger g)^{1/2}$ in that group. In an orthonormal basis adapted as in C1 the Hermitian adjoint preserves the group, by the real or quaternionic equations or by the pair of dual blocks. For a positive isometry the bilinear form pairs only reciprocal eigenvalues, so all real powers preserve the form and commute with $L$. The unitary part $u=gP^{-1}$ is in $K_0$, as is $uP^{it}$ for real $t$. A polynomial in entries and inverses on this path is a finite sum of exponentials in $t$. Vanishing for all real $t$ forces each coefficient grouped by frequency to vanish, by differentiation at zero and the Vandermonde determinant. At $t=-i$ this gives vanishing at $g$. On a double cover evaluate on both lifts over every compact point and separate $a+\zeta b$ into its two terms. This is the [sheet density argument](../../../CombUnipotent/Howe/SheetDensity.lean). It holds also on a product of groups by fixing all but one variable successively.

Consequently all extensions agree on overlaps, preserve invariant subspaces and obey the group law. For the last assertion compare the coefficients of $\pi(gh)$ and $\pi(g)\pi(h)$ on finite spans and use product density. We have proved existence and uniqueness of the algebraic extension, including on disconnected components. A linear map commuting on the real compact group commutes with the extension by testing each vector and algebraic functional on finite spans.

## V2. From the given derivatives to the Lie action

For [#350](https://github.com/jiajunma/unipotentrepn/issues/350) start with a continuous Fréchet representation whose scalar coefficients along real one-parameter groups are smooth, as in `SmoothModerate`. We give details since an arbitrary weak derivative need not be supplied as a vector by its definition.

For a real direction $A$, write $v(t)=\pi(\exp(tA))v$. All exponentials here lift on the sheet through the identity. For a continuous seminorm $p$ on the representation space take the Banach dual $D_p$ of its normed quotient by $\ker p$. The map $\ell\mapsto(\ell v)''(t)$ on $D_p$ is a pointwise limit of continuous linear maps by second differences. It is continuous by uniform boundedness. The family for $|t|\le1$ is again pointwise bounded by scalar smoothness and hence bounded in norm by $C_{p,v}$. Taylor's estimate and the dual norm formula give, for $0<|t|,|s|\le1$,
$$
 p\left(\frac{v(t)-v(0)}{t}-\frac{v(s)-v(0)}{s}\right)
 \le \tfrac12 C_{p,v}(|t|+|s|).
$$
For the dual norm formula, uniform boundedness and the local coordinate step below see [FA4–FA5](elementary-steps.md#fa4-norm-estimates-and-uniform-boundedness). Completeness gives a derivative vector $D_Av$. The difference quotients as operators are pointwise bounded for $0<|t|\le1$, hence equicontinuous and their limit $D_A$ is continuous. For both uses of uniform boundedness the argument is the same. For a fixed output seminorm the closed sets where all its values are at most $m$, $m=1,2,\ldots$, cover the complete metrizable input. By Baire one has interior. Subtract two points in that set and rescale to obtain a uniform bound on a neighborhood of zero.

Now $\frac d{dt}v(t)=\pi(\exp(tA))D_Av$. Take ordered products of the exponentials of a real basis. These are local coordinates since the differential at zero is the identity in that basis. In finite matrix groups use the Cayley chart and the ordinary inverse function theorem. A covering chart is identical on each sheet. The products act jointly continuously by equicontinuity on compact parameter sets, proved by the preceding Baire argument. All successive partial derivatives are obtained by inserting the continuous $D_A$ at the corresponding positions, so scalar tests give smooth functions of these coordinates. The ordinary chain rule at zero shows that the derivative depends real-linearly on the velocity and is the sum of the corresponding basis operators. This last step can be implemented with [`coordinate_derivative`](../../../CombUnipotent/Howe/CoordinateDerivative.lean). All scalar identities are vector identities by separation.

Conjugating one-parameter subgroups gives
$$
 \pi(g)D_A\pi(g)^{-1}=D_{\operatorname{Ad}(g)A}.
$$
Differentiating at $g=\exp(tB)$ gives $[D_B,D_A]=D_{[B,A]}$ by matrix multiplication. Complexify by writing each skew matrix as a real part plus $i$ times a real part under the conjugation by $J$. For a compact-finite $v$, the compact translates of $D_Av$ lie in the image under $(B,w)\mapsto D_Bw$ of the tensor product of the Lie algebra and the finite compact span of $v$. Thus the result is compact-finite. The real compact covariance extends to $K$ by V1. On the compact Lie algebra the algebraic action differentiates to the same operators, first in real directions and then by complex linearity. To realize a complex direction $B$ use $(1+zB/2)(1-zB/2)^{-1}$ near zero and choose the square root through $1$. Its derivative on coefficients is that of the regular action. Only a germ is required, so extend the curve by the identity outside the chart.

For [#348](https://github.com/jiajunma/unipotentrepn/issues/348) the submodule lattices in the two presentations now agree. A subspace stable under $K_0$ is stable under $K$ by the finite-span argument, hence under $\mathfrak k$ by differentiation in finite-dimensional intersections. The specified real noncompact axes span $\mathfrak p$ over $\mathbf C$ by trace duality. Conversely every submodule of the constructed pair is stable under the given axes and the real compact action. The original chain conditions transfer, and all actions are forced by these same generators. This proves `AC.source_coordinates` and `AC.target_coordinates` in the proposed terminology for any source or target in the smooth category. A continuous equivariant map respects these structures on compact-finite vectors by V1 and differentiation.

## V3. The polynomial image in the actual oscillator

Use the normalized Schwartz model of [#7](https://github.com/jiajunma/unipotentrepn/issues/7). The exact project statements used here are [the realization of Lemma 6.1](../../../CombUnipotent/Analysis/HeisenbergWeylInverse.lean) and [the smooth extension of Lemma 6.2](../../../CombUnipotent/Analysis/NativeJacobiExtension.lean). In particular the Heisenberg center acts by $\exp(it)$, the compact actions have the corrected characters and the joint action is smooth in products of one-parameter groups. Work in any adapted real symplectic basis. Conjugating to this model preserves the vacuum line, tensor relations and all quotient maps. The following gives the identification required in [#264](https://github.com/jiajunma/unipotentrepn/issues/264) without any Howe duality theorem.

On the complex joint space write $\eta=\eta_W$, $\Omega(f,g)=\eta\operatorname{tr}(f^*g)$ and choose $c$ with $c^2=i\eta$. The two subspaces $X,Y$ are complementary Lagrangians. Indeed the isometric joint compact operator has square $-1$, so the two eigenvalues are opposite and equal eigenvalues pair to zero. In [polynomial coordinates](../../../CombUnipotent/Analysis/IntegralFockOscillator.lean) on $X$ use
$$
 \rho(u)=c\,\partial_u\quad(u\in X),\qquad
 (\rho(v)P)(z)=2c\eta\,\Omega(z,v)P(z)\quad(v\in Y).
$$
The commutator is $2i\Omega(u,v)$ by $2c^2\eta=2i$. In the Schwartz model the [corresponding real generators](../../../CombUnipotent/Analysis/HeisenbergInfinitesimal.lean) are $\sqrt2\,\partial_q$ and $\sqrt2\,i(p\cdot t)$ at position $t$. Their commutator gives the same rule. The operators of $X$ kill the Gaussian $v_0(t)=C\exp(-\|t\|^2/2)$. Conversely $(\partial_j+t_j)v=0$ for every $j$ implies that $\exp(\|t\|^2/2)v$ is constant by restriction to lines.

For each polynomial coordinate choose $v_j\in Y$ whose creation operator multiplies by that coordinate, possible by the perfect pairing. Send a monomial to the corresponding product of the commuting Schwartz creation operators applied to $v_0$. The commutator proves intertwining for $X$ by induction and hence for the whole Heisenberg Lie algebra. If the image of a polynomial vanishes, apply the annihilators of a highest total degree monomial with nonzero coefficient. They recover that coefficient times a nonzero factorial, a power of $c$ and $v_0$. This proves injectivity. The image is invariant and contains $v_0$, and its spanning monomials are words applied to $v_0$. It equals precisely the Lie submodule generated by the vacuum, denoted by $\omega^{\rm alg}$ in §8.2. This proof works for any choice of $c$ and any coordinate basis. See [the checked embedding](../../../CombUnipotent/Analysis/IntegralFockSchrodinger.lean).

The image is dense in the Schwartz topology. Here are details of a short proof, also clarifying the topology needed in V6. The image contains $v_0$ times all polynomials by the momentum operators. A continuous linear functional vanishing on these polynomials vanishes on $v_0(t)\exp(i b\cdot t)$ for every real $b$. Indeed expand the exponential in the Schwartz seminorms. For $|b|$ bounded and any fixed number of derivatives and polynomial weights, bound each seminorm of the $m$th term by the corresponding supremum with one larger fixed exponential majorant, times a summable geometric factor. Explicitly for a complex scalar $z$ on $|z|\le r$ use the power series in $z$ for $\exp(i z b\cdot t)$. At radius $R>r$ the sum of the absolute values of each differentiated series at each $t$ is bounded by a fixed polynomial in $1+|t|$ times $\exp(R|b||t|-\|t\|^2/2)$ after multiplying by the Gaussian and weights. This has finite supremum. Each term on $|z|\le r$ therefore costs at most a constant times $(r/R)^m$.

For $\varphi$ smooth of compact support, $\varphi/v_0$ is a Schwartz function. Fourier inversion writes $\varphi$ as an integral of these modulated Gaussians against a rapidly decreasing coefficient. Each Schwartz seminorm of the Gaussian packet grows at most polynomially in $b$ by the product rule, so truncations converge in every seminorm and the functional vanishes on $\varphi$. Compactly supported smooth functions are dense by multiplying by a fixed smooth cutoff equal to one near zero at scale $R\to\infty$, using one extra power of decay on the tails. Hahn–Banach now proves density. The project has an alternative [Gaussian packet proof](../../../CombUnipotent/Analysis/IntegralFockVacuum.lean). At zero joint dimension the whole statement is an isomorphism of lines.

## V4. The two actions and the principal symbols

The compact action on polynomials is
$$
  (kP)(z)=\zeta(k)P(k^{-1}z),
$$
where $k$ denotes a pair and the argument uses the joint linear action. It transports under V3 by the vacuum equation and the covariance of the creation operators. Write $(p_+,p_-)$ and $(q_+,q_-)$ for the grading dimensions of $W$ and $V$ respectively, and $\det_+$ for determinant on the positive grading space of the indicated factor. The [exact square equations](../../../CombUnipotent/Analysis/IntegralCycleReflectionVacuum.lean) on **all** components are
$$
 \zeta(k,1)^2=\det_+(k)^{q_- -q_+},\qquad
 \zeta(1,h)^2=\det_+(h)^{p_+-p_-}.
 \tag{V4}
$$
Use the characters themselves from [the prescribed covers](../../../CombUnipotent/AC/CompactVacua.lean), including triviality on the orthogonal factors and the genuine root on $M$. Equations (V4) determine the derivatives at $1$. They need not determine the character on components. For example a reflection of a positive orthogonal line paired with a symplectic plane acts by $-1$ on the one-dimensional $X$ and fixes the vacuum. Its vacuum square is $1$. Thus identifying that square with $\det_X^{-1}$ on the whole group would fail.

For a skew operator $T$ of $\Omega$, let $e_j$ be any basis and $e^j$ its mates defined by $\Omega(e^j,e_k)=\delta^j_k$. In either model define
$$
 Q(T)=\frac1{4i}\sum_j \rho(T e_j)\rho(e^j).
$$
The tensor $\sum e_j\otimes e^j$ is invariant by the defining duality. Thus the expression is basis independent and equivariant. Commuting it past $\rho(w)$ gives two copies of $2i\rho(Tw)$ before division by $4i$, by skewness of $T$. Commuting it past another quadratic and using the invariance of the tensor gives $[Q(T),Q(R)]=Q([T,R])$. The checked [contractions](../../../CombUnipotent/Analysis/IntegralFockQuantization.lean) fix the order of the two factors.

For the pair Lie direction $(A,B)$ take $Tz=Bz-zA$. The actual derived action equals $Q(T)$ on the image in V3. To see this directly, differentiate the joint covariance with the Heisenberg action, using V2 and the smooth representation of Lemma 6.2. The difference $D_{A,B}-Q(T)$ commutes with all Heisenberg operators on the Schwartz space. Hence it maps $v_0$ to a vector killed by $X$, a scalar multiple of $v_0$. On the whole polynomial image it acts by this same scalar, denoted by $\lambda(A,B)$. This is a linear functional invariant under the compact pair by covariance. On a noncompact direction in either group, conjugation by the lift of its $L$ negates the direction and leaves the other group fixed. Such a lift exists since $L$ commutes with $J$ and preserves the form. Hence $\lambda=0$ on both noncompact summands.

For a compact direction $T$ preserving $X,Y$, evaluate $Q(T)$ on the vacuum using a basis adapted to $X,Y$. The terms with right annihilator vanish. In the remaining terms commute that annihilator on the left to the right. The contribution is $-\operatorname{tr}_X(T)/2$ because the mate of a basis vector of $X$ is the negative of its $\Omega(X,Y)$-dual. On
$$
 X=\operatorname{Hom}(W_+,V_-)\oplus\operatorname{Hom}(W_-,V_+)
$$
the traces of $A,B$ on their negative spaces are minus the traces on their positive spaces. This follows from perfect duality for multiplier $-1$, and for multiplier $1$ the skew traces on each space vanish individually. Thus
$$
 -\tfrac12\operatorname{tr}_X T
 =\tfrac12(q_- - q_+)\operatorname{tr}A_+
  +\tfrac12(p_+-p_-)\operatorname{tr} B_+ .
$$
This is exactly the differential of (V4) for $\zeta$ itself. Consequently $\lambda=0$ everywhere. The argument proves the compact derivative on the source as well as on the target. It tolerates a low-dimensional skew algebra having nonzero center.

In polynomial degree the change from $Q(T)$ is $+2,0$ or $-2$. Its degree $+2$ term is multiplication by
$$
 \frac{(2c\eta)^2}{4i}
       \sum_j\Omega(z,T e_j)\Omega(z,e^j)
   =-\eta\,\Omega(z,Tz)
   =\operatorname{tr}(A z^*z)-\operatorname{tr}(Bzz^*).
$$
Here $\sum_j\Omega(z,e^j)e_j=-z$. This verifies **both signs** in the weighted quotient. The source symbol becomes positive on moving it to the other side of the source tensor relation. Using a negative target vacuum exponent and retaining the source exponent in A02 are consistent with this same normalization.

## V5. The common relation space

Let $\mathcal P=\mathbf C[X]$. Use the action of V4 on $\mathcal P$, including the vacuum. For [#346](https://github.com/jiajunma/unipotentrepn/issues/346) and [#264](https://github.com/jiajunma/unipotentrepn/issues/264) the full relation subspace of $\mathcal P\otimes E$ is the span of
$$
 \begin{aligned}
  &\omega(h)P\otimes h v-P\otimes v && (h\in K'),\\
  &Q(T_{0,B})P\otimes v+P\otimes D_B v && (B\in\mathfrak g').
 \end{aligned}
$$
The first line gives the same span using just $K'_0$ by V1. Explicitly any functional annihilating the real differences annihilates the complex differences by density on the finite spans. Algebraic functionals separate a vector-space quotient by extending a basis. For $B$ compact real the second line is the derivative of the first along an exponential. It belongs to the same span because that curve lies in a fixed finite-dimensional space and subspaces there are closed. The complex compact directions follow by linearity. This argument is algebraic on each finite span, including for a source given abstractly by [`HC`](../../../CombUnipotent/AC/Module.lean). The compact action there is regular on a finite-dimensional span of each orbit by its polynomial expressions. Its derivative is fixed by the curve condition, since differentiating a regular function on a lifted curve depends only on its matrix velocity and the sheet at the identity. For the sheet derivative differentiate the square equation. Thus the proof also works with distinct lifts of curves in the two factors.

The trace directions $\mathfrak p'$ span all remaining terms. For the direction $B$ take the linear function $Z\mapsto\operatorname{tr}(BZ)$ and apply duality on $\mathfrak p'$. Nondegeneracy follows from the trace pairing on matrices by the two commuting isometric involutions, negative bilinear adjoint and conjugation by $L$. Their simultaneous eigenspaces are mutually orthogonal. This proves equality with the presentation by [`traceJoint`](../../../CombUnipotent/Analysis/IntegralFockDirections.lean) on the union of the source levels. The identification on pure tensors preserves polynomial degree and each source filtration level, so the two **image** filtrations agree at every index. There is no need to calculate a filtration on the relations.

The target actions descend since they commute with the source actions. Denote the quotient by $A(E)$ and its pure class by $[P,v]$. V3–V5 identify it as a module, with the prescribed covers, with the full algebraic lift on JAMS p. 49. In particular the weighted comparison of [AC03](../AC.md#ac03-lift-every-compatible-good-filtration) holds for this object. The finite-length assertion used below is [`Model.algebraic_length`](../../../CombUnipotent/AC/RealizedLength.lean) with the input finite length and (V4). One can read its proof in [AC18](../AC.md#ac18-the-two-possible-losses). For the density argument only finite multiplicities of the algebraic image are needed. They also follow directly from AC03–AC04 and C2. The symbol of $E$ is nilpotent by the given bound or by [#235](https://github.com/jiajunma/unipotentrepn/issues/235), and $(z^*z)^{j+1}=z^*(zz^*)^j z$ transfers nilpotence. The argument by an ideal power in [AC12](../AC.md#ac12-transport-the-thickened-support) and finite orbits in D1 now apply.

## V6. The analytic projections

Let $\phi:\mathcal P\to\omega$ be the embedding of V3. Put
$$
 S=(\omega\widehat\otimes E^\infty)_{G'_{\mathbf R}},
 \qquad I=(\omega\widehat\otimes E^\infty)/\ker B_{\rm int}
$$
for the Hausdorff full quotient and, when defined, the left radical quotient of the matrix integral. Use the completed projective tensor product. The first definition divides by the **closed** span of source differences. Write $S_0,I_0$ for compact-finite vectors. The actual maps in [#342](https://github.com/jiajunma/unipotentrepn/issues/342) and [#343](https://github.com/jiajunma/unipotentrepn/issues/343) are
$$
 A(E)\longrightarrow S_0\longrightarrow I_0,\qquad
 [P,v]\longmapsto [\phi(P)\otimes v]\longmapsto
 [\phi(P)\otimes v]_{\rm int}.
 \tag{V6}
$$

**First map.** The real compact differences vanish by definition. Differentiating the real source differences in the smooth quotient kills the infinitesimal relations by V2–V4. The derivative on a pure tensor follows from the continuous bilinear map into the completion, expanding the difference of the two factors. Thus V5 proves well-definedness. Every image is compact-finite by V4. The map intertwines the real target compact action and all target derivatives on pure tensors by the same computation. It intertwines the algebraic extensions by V1.

Its image is dense in $S$ by V1, V3, density of finite sums of pure tensors in the completion and continuity of the quotient. Density alone is not surjectivity. For each irreducible compact type $\tau$, apply the character projector of C2, a continuous map by compact equicontinuity. Its value on any vector belongs to a finite-dimensional orbit by translation of the character and is of type $\tau$ by orthogonality on that orbit. To justify the type assertion without presupposing a finite orbit of the original vector, first apply the projector to the dense compact-finite subspace. Orthogonality there proves idempotence on the dense set, hence everywhere. Apply this idempotence on the finite orbit of the projected vector. On the image of $A(E)$ the projection is the algebraic compact projector. Hence the projection of the dense image is finite dimensional by V5, so closed in the Hausdorff space $S$. It equals the whole projected subspace of $S$. Each compact-finite vector lies in a finite sum of these spaces by complete reducibility in its own finite span. This proves surjectivity onto precisely $S_0$.

**Second map.** For pure tensors the integral is
$$
 B_{\rm int}(u\otimes x,u'\otimes x')
 =\int_{G'_{\mathbf R}}
   \langle\omega(1,g)u,u'\rangle\,
   \langle\pi'(g)x,x'\rangle\,dg .
$$
Here $u'$ and $x'$ are vectors of the given smooth duals. Right translation of the integration variable kills every left source difference. Continuity on the completed products kills their closure. Hence the projection $S\to I$ is well-defined, continuous and onto. Target equivariance follows from the commuting actions and invariance of the oscillator pairing. Restriction to compact-finite vectors stays onto. Given one target type lift its vector arbitrarily and then project to that type in $S$. Add finitely many such lifts. Compatibility with the derived actions follows by differentiation and the compact comparison by V1. The same proof shows exactness on compact-finite vectors for **any** equivariant exact sequence of such continuous actions, including a closed embedding and an open quotient. A zero quotient requires no separate construction.

The project proves [`full_casselmanWallach`](../../../CombUnipotent/Analysis/NativeClosure.lean) for any normalized pair and Casselman–Wallach source and [`proposition_6_12_intrinsic`](../../../CombUnipotent/Analysis/NativeFirstLift.lean) for the convergent integral with the given contragredient. Thus V2 applies to both targets. Alternatively finite length on their compact-finite spaces follows from the surjections and finite length of $A(E)$. The project results also supply the smooth dual of the radical quotient when a further integral is taken.

## V7. What the maps imply for cycles

Let the source have a good filtration $F$. For the full algebraic quotient give $[P,v]$ with $P$ homogeneous of degree $j$ and $v\in F_m$ weight $\lfloor j/2\rfloor+m$. Use sums of weights at most $n$ as level $n$. By V4 the leading source relation is
$$
 [\operatorname{tr}(Bzz^*)P,v]=[P,D_Bv]\pmod {T_n}
$$
in level $n+1$, and the target leading action is multiplication by $\operatorname{tr}(Az^*z)$. This is the [surjection of 8.4](../../../CombUnipotent/AC/Full.lean) on the polynomial quotient calculated above. Equip $S_0$ and $I_0$ with the successive image filtrations under V6. At a fixed level any element of the quotient filtration has a lift at that very level. A graded class maps to zero precisely when its image can be lifted from one level lower. Subtract this lower lift to represent the class by a kernel vector. This proves strict graded exactness with the intersection filtration on each kernel. Every quotient filtration is good by finite generation on symbols. The filtration on the kernel is good by Noetherianity of the finite-dimensional slice polynomial ring.

Write $C(\operatorname{gr}E)$ for the commutative lift of §8.2. The resulting chain is
$$
 C(\operatorname{gr}E)\twoheadrightarrow\operatorname{gr}A(E)
 \twoheadrightarrow\operatorname{gr}S_0
 \twoheadrightarrow\operatorname{gr}I_0 .
$$
An ideal power killing the left side kills all terms. When that ideal is the orbit bound, [P1–P7](annihilator.md) give the annihilator version for the three modules. With the full moment hypothesis of 8.5, [IT3–IT4](ideal-transfer.md) give the latter conclusion directly. The strictness of the projections used here is independent of that choice. On the top orbits additivity [S1](specialization.md#s1-what-a-class-remembers) expresses each successive loss as the actual class of the corresponding kernel. This is the precise input from [#329](https://github.com/jiajunma/unipotentrepn/issues/329) for (10.2). A fourth possible loss occurs **before** this chain, on comparing the commutative lift of a module with the sum of those of its reduced layers. It is handled by right exactness in [AC18](../AC.md#ac18-the-two-possible-losses).

The witnesses in this proof are the given compact actions, the chosen polarization chart and vacuum, the pure tensor map, the closed relation space and the very same integral that defines the radical. No comparison of unspecified globalizations and no identification of a dense algebraic image with an entire completed tensor product is used.
