# From the compact-finite module to the given smooth representation

[AC companion](README.md) · [#435](https://github.com/jiajunma/unipotentrepn/issues/435) · [#411](https://github.com/jiajunma/unipotentrepn/issues/411) · [#40](https://github.com/jiajunma/unipotentrepn/issues/40) · [#65](https://github.com/jiajunma/unipotentrepn/issues/65) · [JAMS §2, (2.2) and §12.2](https://doi.org/10.1090/jams/1082) · [The strict projection proof in the project](../HOWE.md#closed-images-and-strict-projections)

This chapter proves the comparison needed to classify the actual smooth representations by their associated cycles in the good unitary case. There are two steps. We show that closing the graph of a pair map gives an invariant relation. We then prove that its projection has closed image. For the second step we give the matrix proof also on the type A groups, for which the earlier formal calculation on the six isometry types does not by itself supply a comparison.

## AS1. Precise range and growth convention

Use any of the real groups in [C1](compact.md#c1-the-actual-groups) and [A1](linear.md#a1-the-four-matrix-pairs), also the special orthogonal subgroups with their maximal compact intersections. Keep the whole compact group $K_0$, including the kernel of a cover. Consider given smooth Fréchet representations of moderate growth for which the compact-finite modules have finite length. These are the objects specified just before JAMS (2.2). We prove

* a pair submodule is the compact-finite part of its invariant closure,
* each pair morphism between two such modules extends uniquely to a continuous group intertwiner between the given smooth realizations,
* annihilator membership, simplicity and isomorphism can consequently be tested on these pair modules.

For this assertion **both** smooth objects are given. We do not use existence of a globalization for an arbitrary algebraic module. In the application all the requisite realizations will come from AD8.

Use the matrix height
$$
     H(g)=1+\|g\|_{\rm HS}^2+\|g^{-1}\|_{\rm HS}^2 ,
$$
where $\|A\|_{\rm HS}^2=\operatorname{tr}(AA^\dagger)$ in the positive compact norm. The sheet uses the base height. It is bi-compact-invariant, symmetric and submultiplicative, by the operator norm bounds by the Hilbert–Schmidt norm. Powers of this height and of the usual maximum of one and the two operator norms dominate each other up to constants by finite dimension. For the position of any matrix entry or inverse entry the same polynomial bounds hold, and the compact square roots have modulus one. Thus the growth convention is that for each continuous seminorm $p$ there are a continuous seminorm $q$ and an exponent $b$ with
$$
              p(\pi(g)v)\le H(g)^b q(v).
 \tag{57}
$$
Constants can be put into $q$. The strong derivatives on vectors are continuous operators, by differentiating on a one-parameter subgroup and using uniform boundedness for the convergent difference quotients. The weak smooth convention gives the same derivatives by [V2](passage.md#v2-from-the-given-derivatives-to-the-lie-action). Word derivatives are therefore continuous. The groups have right as well as left invariant Haar density by the trace pairing on the real Lie algebra and the determinant argument of AP1. Local integration on charts and lifting to the finite covers suffice throughout.

The sets $H\le R$ have volume bounded by a fixed power of $1+R$. To see this, cover the matrix ball of radius $\sqrt R$ by boxes of side $1/(1+R)$. There are polynomially many. If two matrices in the set are in the same box then their ratio has uniformly bounded distance from the identity in matrix norm, as does its inverse, by multiplying their difference by the respective inverse. The ratio is in a fixed compact subset of the matrix group by closedness in the invertible matrices and both norm bounds. Its inverse image on a finite cover is compact. Each occupied box therefore costs at most the measure of this fixed set. For any fixed real Lie direction the logarithmic derivatives of $H$ along right or left multiplication are bounded by differentiating the two squared norms. These facts will supply integrable weights independent of the order of a derivative.

## AS2. Scalar analyticity from a quadratic central word

Fix $v$ compact-finite and a continuous linear functional $\ell$ on the smooth space. We show that
$$
                        F_v(g)=\ell(\pi(g)v)
$$
has convergent exponential Taylor series about every point. Use the invariant nondegenerate real trace pairing $\operatorname{Re}\operatorname{tr}(AB)$ in the defining matrices. The real Lie algebra is stable under Hermitian adjoint in our bases. Its compact part consists of skew Hermitian matrices and the complementary part of Hermitian ones. Thus take real bases $K_j,P_i$ orthonormal with the indicated negative and positive signs. Write $D_X f(g)=\frac{d}{dt}f(g\exp(tX))|_{t=0}$. The trace dual-basis word
$$
          Z=\sum_i P_i^2-\sum_j K_j^2
$$
is central and invariant under every component by invariance of the tensor. This also works for abelian factors and the real group of complex matrices.

Take the sum of the full compact isotypes occurring in $v$, a finite-dimensional space by finite multiplicities from A3 and C2. It is stable under $Z$. Choose a basis $v_1,\ldots,v_b$. On all $F_{v_i}$ and **all their derivatives** use the single Hilbert norm $L^2(G,H^{-B}dg)$ with $B$ large. It is finite by (57) applied to $|\ell|$ and the volume bound in AS1. A right derivative replaces the vector by a fixed word applied to it, so only the constant changes. Integration by parts with this weight gives
$$
  \left|(D_X^2 f,f)+\|D_X f\|^2\right|
       \le C_X\|D_X f\|\|f\|
$$
for all the derivative functions, with $C_X=0$ on compact directions. Indeed differentiate the weight, using the bounded logarithmic derivative. To justify integration over the whole group, insert cutoffs equal to one for $H\le R$, zero for $H\ge2R$, with derivative bounded uniformly by the estimate on $D_X H/H$. Their derivative terms tend to zero by Cauchy–Schwarz on the tails.

For words of length $j$ in all basis directions and all $b$ indices, let $A_j$ be the square root of the sum of the squared norms of those functions. On their span every compact derivative has operator norm at most $C(j+1)$. Indeed this finite span for right compact translations is an image of the tensor of the $b$-dimensional space with $j$ adjoint factors, by conjugating each direction. Give the factors invariant Hilbert norms. A compact derivative on the tensor is a sum of $j+1$ operators of bounded norm. The same spectral bound holds on the image since the eigenvalues are among those of the tensor and the derivative is skew-adjoint in the actual weighted norm. The image need not carry the quotient metric.

On each word $D_I F_{v_i}$ the operator $D_Z$ acts by the fixed matrix of $Z$ on the $b$ indices, since $Z$ commutes with every word. Thus the sum of the absolute inner products with $D_Z$ is at most $C A_j^2$. Use the expression for $Z$ in the integration by parts identity and sum. With constants independent of $j$ this gives
$$
       A_{j+1}^2\le C(j+1)^2 A_j^2+C A_{j+1}A_j ,
        \qquad A_j\le C_0 C_1^j j! .
$$
The first inequality follows by bounding the compact sums just estimated, and using Cauchy–Schwarz on the finite list of error terms. Absorb half of the left side to obtain the second by iteration.

For an explicit pointwise version on any compact set, use finitely many smaller coordinate boxes with cutoffs. Iterating the one-variable fundamental theorem of calculus on the cutoff times $f$ bounds its supremum by integrals of mixed derivatives with each coordinate differentiated at most once. Expand these in the $D_X$ basis. All coefficients and the density conversion are bounded on the fixed boxes. Cauchy–Schwarz thus bounds the supremum by a constant times the norms of derivatives of at most $\dim G$ additional orders. The preceding estimate absorbs that fixed shift into new constants in $C_0 C_1^j j!$. Expand $D_X^j$ in words, multiplying the bound by at most the $j$th power of the sum of the absolute coordinates of $X$. The one-variable Taylor remainder along $g\exp(tX)$ now tends to zero up to $t=1$ for $X$ in a sufficiently small ball. This proves the claimed local analyticity, and analyticity along every such real line for all $t$ by translation. In dimension zero the group is compact and the statements are immediate.

## AS3. Closures, subquotients and the graph

Let $B$ be a pair submodule of the compact-finite vectors. For any $\ell$ zero on $B$ and any $v\in B$, all derivatives of $F_v$ at one are zero. Hence $F_v$ vanishes near one by AS2. A zero open set propagates by every right exponential, since on each line starting in that open the scalar function is analytic. Thus $F_v$ vanishes on the identity component, which is generated by a small exponential neighbourhood. Every component meets $K_0$ by polar decomposition and its lift. Apply the same argument with $\ell\pi(k)$ for $k\in K_0$. Continuous linear functionals separate a vector from a closed subspace by Hahn–Banach. This proves $\pi(g)v\in\overline B$ and hence invariance of $\overline B$.

For each compact type the projection of $\overline B$ lies in its finite-dimensional projection of $B$, by continuity. Thus the compact-finite part is exactly $B$. Conversely closed invariant subspaces are closures of their compact-finite parts by [V1](passage.md#v1-an-elementary-compact-approximation). Compact-finite vectors in a smooth quotient by a closed invariant subspace lift by compact projection of any representative of each of their finitely many isotypes. This proves the submodule and simplicity assertions. It proves equality of the corresponding lengths by passing along chains. A continuous Lie word annihilates the smooth representation exactly when it annihilates the dense compact-finite part. Central kernel and deck conditions are therefore the original ones.

For a pair map $\varphi$ close its graph in the product of the given smooth representations. This gives a closed invariant Fréchet subspace $\Gamma$ by the preceding result. Its compact-finite part is the original graph. The first projection $T$ on $\Gamma$ is injective, since its closed invariant kernel has zero compact-finite part, and has dense image. It suffices to prove that this projection is onto and has continuous inverse. We give the proof for a continuous equivariant injection $T:A\to B$ between objects as in AS1, since it also proves strictness of the projection without assuming either realization unitary.

## AS4. Fixed comparison and a common limit at bad scales

A seminorm $q$ on $A$ is controlled if $q(\pi_A(g)v)\le H(g)^b q(v)$ for a fixed exponent, allowing a fixed constant as well. Every continuous seminorm is dominated by a continuous controlled seminorm. Use the supremum of $H(g)^{-b}q_0(\pi_A(g)v)$ and (57), then submultiplicativity. On $B$ there is a **norm** $p$ of this kind. Choose a finite set of compact types detecting nonzero pair submodules, for example one type from each factor of a composition series. The sum of the finite-dimensional norms on their compact projections is a continuous seminorm. The kernel of its controlled supremum is a closed invariant subspace containing no detected compact vector. It is zero by V1 and the choice of types.

For a fixed real basis $Y_1,\ldots,Y_d$ of the Lie algebra put
$$
         L_q(v)=\max_j q(d\pi_A(Y_j)v),\qquad
 C(R)=\max\left(1,\sup_{L_q(v)\le Rq(v),\ v\ne0}
                               \frac{q(v)}{p(Tv)}\right)
$$
with missing suprema taken as zero. The trivial domain can be omitted. For every finite $R\ge1$ this is finite. Indeed for small compact $\exp X$ the fundamental theorem of calculus and control give
$$
       q(\pi_A(\exp X)v-v)\le C\|X\| L_q(v).
$$
Use a fixed norm on the finite-dimensional Lie algebra. Outside a small compact-group neighbourhood of one use a constant times $q(v)$. A polynomial approximate identity as in V1 thus sends every vector in the defining set to within $q(v)/2$ of itself, with a common choice of kernel for this $R$. Its image belongs to a fixed finite sum of compact isotypes. There $q$ is bounded by a constant times $p\circ T$ by finite dimension and injectivity. The norm $p$ of the averaged translate of $Tv$ is bounded by a constant times $p(Tv)$ by control. This proves the fixed-scale claim, including compact groups of dimension zero.

We prove $C(R)\le C_0 R^b$ for some integer $b\ge0$. We may assume $q\ne0$. If no such bound exists the ratios $C(2R)/C(R)$ are unbounded at arbitrarily large $R$, since an eventual bound would iterate on dyadic intervals using monotonicity. Choose $R_i\to\infty$ with ratios tending to infinity and vectors $v_i$ satisfying
$$
     q(v_i)=1,\quad L_q(v_i)\le2R_i,\qquad
                 C(R_i)p(Tv_i)\longrightarrow0 .
 \tag{58}
$$
Take ratios at least half of $C(2R_i)>2$, then normalize. Take continuous linear functionals $\ell_i$ dominated in absolute value by $q$ with $\ell_i(v_i)=1$. Put $h_i=1/R_i$ and write $X(x)=\sum x_jY_j$. Choose a smooth scalar cutoff $\chi$ supported in a small exponential coordinate ball and equal to one on a smaller ball. Define
$$
       f_i(x)=\chi(h_i x)\ell_i\big(\pi_A(\exp(h_i X(x)))v_i\big).
$$
The functions are uniformly bounded by control. They have uniformly bounded first derivatives. On the coordinate ball each derivative is a linear combination of terms with the differentiated cutoff and terms with $h_i\,d\pi_A(Y_j)$ on $v_i$, multiplied by compactly bounded coefficients from the differential of the exponential map. This uses the logarithmic derivative on the right and (58). Off the support they vanish. By compact equicontinuity and diagonal extraction they converge along a subsequence uniformly on compacta to a bounded continuous $f$ with $f(0)=1$. For Schwartz tests $\phi$ put
$$
       U_i(\phi)=\int_{\mathbf R^d}
          \phi(x)\chi(h_i x)\pi_A(\exp(h_i X(x)))v_i\,dx,\qquad
       L(\phi)=\int_{\mathbf R^d}\phi(x)f(x)\,dx .
$$
The vector integrals have compact support for each $i$ and exist by completeness. Dominated convergence gives $\ell_i(U_i(\phi))\to L(\phi)$ on this **same** subsequence for every test. For each fixed group element $g$ define
$$
        Q_g(\phi)=\limsup_i q(\pi_A(g)U_i(\phi)).
$$
Control gives $Q_g(\phi)\le C_g\|\phi\|_1$ and $|L(\phi)|\le C_{g^{-1}}Q_g(\phi)$. No constant independent of $g$ is claimed.

## AS5. Two incompatible frequency requirements

We give the details of the differentiation at these shrinking scales. For each fixed $Y$ let $b_Y(u)$ be the vector field in the coordinates $u$ induced by **left** multiplication by $\exp(tY)$. Then $b_Y(0)$ is the coordinate vector of $Y$. For a function $a(x)$ supported in the scaled chart, integration by parts moves $h_i d\pi_A(Y)$ acting on the vector integral to the test as
$$
            a\longmapsto -\sum_j\partial_{x_j}
                       \big(a(x)b_Y^j(h_i x)\big).
 \tag{59}
$$
There is no Haar factor since the integration is in the fixed Euclidean coordinates. This follows by differentiating the chart and integrating scalar pairings then using separation, or by the vector-valued product rule on the compact support. Start with $a=\chi(h_i x)\phi(x)$. Iterating (59) a fixed number of times gives the product of the corresponding negative constant directional derivatives of $\phi$ to leading order. More precisely the difference from that expression **with the cutoff retained** tends to zero in $L^1$. Every derivative on a coefficient or the cutoff gives a factor $h_i$ and a bounded function on the support. The other coefficients tend pointwise to their constant values and are uniformly bounded there. Use integrability of each Schwartz derivative. Integrated errors tend to zero in $q$ and after any fixed translate by control and (58).

**The central equations.** Identify real covectors with real Lie matrices by the trace form of AS2. For each $j$ up to the complex matrix size use the invariant polynomial $\operatorname{tr}(Y^j)$ on these covectors, allowing complex values. In the complex linear group regarded as real one may use just its first complex matrix projection, extended complex-linearly from the real vector space. Symmetric ordering gives a central operator since symmetrization commutes with the adjoint derivations, and its leading polynomial is the stated one. If the polynomial vanishes identically it imposes no extra condition. Each such operator satisfies a monic polynomial on $A$. Indeed the full compact isotypes of finitely many pair generators are finite dimensional, invariant under the operator, and a characteristic polynomial on them extends by centrality and then continuity. Apply this identity to $U_i(\phi)$, multiply by $h_i$ to the total highest order and use (59). Lower-order terms tend to zero. Applying $\ell_i$ in the limit shows that $L$ annihilates the corresponding constant-coefficient operator on $\phi$, whose symbol is a nonzero scalar times a positive power of $\operatorname{tr}(Y^j)$ whenever that polynomial is nonzero.

Use the inverse Fourier transform with kernel $e^{i x\cdot\xi}$ for frequency tests, absorbing the constant scale in the measure. On a ball where one of those symbols is nonzero divide a smooth compactly supported frequency test by that symbol and take its inverse transform. This proves $L$ vanishes on inverse transforms supported in frequency there. Consequently any remaining frequency has all the indicated power traces zero and is nilpotent by Newton identities and Cayley–Hamilton. This uses the actual matrix entries of the real representative. A complex power trace evaluated on the real form is allowed because (59) is complex linear on test functions.

**Exclusion of small multipliers.** For each $g$ set
$$
           Z_j(g)=\operatorname{Ad}(g^{-1})Y_j .
$$
The definition of $C(R)$ gives for every $u$
$$
        q(u)\le C(R)p(Tu)+R^{-1}L_q(u).
$$
Use it at $R=R_i$ on $\pi_A(g)U_i(\phi)$. The first term tends to zero by the intertwining property, control of $p$ and (58). Move each derivative through $\pi_A(g)$ and then integrate by parts as in (59). This gives
$$
                 Q_g(\phi)\le \max_j Q_g(\partial_{Z_j(g)}\phi).
 \tag{60}
$$
If the frequency support of $\phi$ is compact in the region where all $|\xi(Z_j(g))|<1/2$, iteration of (60) forces $Q_g(\phi)=0$. Here is an explicit uniform estimate on the words at fixed $g$. A word of length $b$ multiplies the frequency test by a product of $b$ linear functions of modulus at most $1/2$. Each derivative of fixed order at most $d+1$ on that product times the test is bounded by $C_{g,\phi}(1+b)^{d+1}2^{-b}$, by choosing the at most $d+1$ differentiated factors. The compact support is unchanged. Integration by parts in the inverse transform, using each pure derivative of order $d+1$ and the undifferentiated bound, gives this estimate times $C(1+\|x\|)^{-d-1}$. Its $L^1$ norm tends to zero. Use the upper $L^1$ bound on $Q_g$ after iteration. Hence $L(\phi)=0$ there as well. In dimension zero (60) already forces zero.

Every nilpotent real covector lies in one of these small regions. Indeed minimize the Hilbert–Schmidt norm on the real adjoint orbit closure of its representative, using a closed bounded ball. A minimizer $Y$ is still nilpotent by the polynomial equations. The real Lie algebra is stable under adjoint, so $Z=[Y,Y^\dagger]$ is in it and Hermitian. Differentiate the squared norm under $\exp(tZ)$ at the minimum. The derivative is $2\operatorname{Re}\operatorname{tr}(Z[Y,Y^\dagger])=2\|Z\|_{\rm HS}^2$. Hence $Y$ is normal and nilpotent, so zero. Invariance of the trace form now gives a **single** conjugate making every $|\xi(Z_j(g))|<1/2$. The group element can be lifted to any of the covers.

This excludes all frequencies. Use a partition of unity on the compact frequency support to combine the two kinds of open sets. For general Schwartz tests approximate their transforms by smooth expanding cutoffs in Schwartz seminorms, by the product rule and rapid tails. Fourier inversion and the $L^1$ bound on $L$ give $L=0$ on all tests. But a sufficiently small nonnegative bump about zero has a nonzero integral against $f$, since $f(0)=1$. This contradiction proves the polynomial bound in AS4.

## AS6. From a polynomial estimate to closed image

We include the last topological step since the vectors realizing the large ratios in (58) were allowed to have large derivatives. Write $C(R)\le C_0 R^b$, with $b$ a nonnegative integer. Choose a smooth compactly supported function $\psi$ in the coordinate ball of mass one whose polynomial moments of positive degree through $2b$ vanish. To construct it take a mass-one bump and a linear combination of its normalized dilations by $2b+1$ distinct positive scales at most one. Solve for coefficients with zeroth scalar moment one and powers of those scales through $2b$ summing with these coefficients to zero. The Vandermonde determinant is nonzero. Positivity of $\psi$ is unnecessary.

Put $A_h v=\int\psi(x)\pi_A(\exp(h X(x)))v\,dx$ for $0<h\le1$, with an identical definition on $B$. These operators intertwine $T$, converge to the identity on each vector, and satisfy
$$
 \begin{aligned}
    L_q(A_h v)&\le C h^{-1}q(v),\\
    p(A_h w-w)&\le C h^{2b+1}p_*(w),\qquad
    p(A_h w)\le C p(w).
 \end{aligned}
$$
The first follows from (59) at one derivative. For the second use the one-variable Taylor formula on $\exp(t X(x))$. Each lower derivative of positive order is a homogeneous polynomial in $x$ with vector coefficients and has integral zero. The remainder costs the maximum $p_*$ of $p$ on the finitely many basis words through $2b+1$ by control on the compact parameter set. Include the empty word. The last estimate follows from control. Tensor or distribution expansions are unnecessary.

Apply the inequality before (60) at $R=h^{-2}$ to the successive difference $(A_{h/2}-A_h)v$. The first term is at most $C h p_*(Tv)$ by the two Taylor remainders. The second is at most $C h q(v)$. For a fixed first scale $h_0$ apply the same inequality directly to $A_{h_0}v$, getting $C h_0^{-2b}p(Tv)+C h_0 q(v)$. Telescope down the dyadic scales $h_0 2^{-i}$ and pass to the limit. This gives
$$
              q(v)\le C(h_0)p_*(Tv)+C' h_0 q(v).
$$
Choose $h_0$ so that $C'h_0<1/2$. Absorb the last term. The estimate proves continuity of the inverse on the image, since $q$ may dominate any specified continuous seminorm. If $Tv_i$ converges then the estimates applied to differences make $v_i$ Cauchy in every defining seminorm. Completeness and continuity show that the limit is in the image. Metrizability gives closedness.

Apply this to the first projection of $\Gamma$ in AS3. Its image is dense and closed, hence the inverse on the whole first object is continuous. Composing with the second projection gives the unique continuous intertwining extension of $\varphi$ by density. An isomorphism has an inverse obtained by the same construction. This proves AS1. The scalar window argument and the absorption above can be compared with [PolynomialBound](../../../CombUnipotent/Howe/PolynomialBound.lean) and [the project’s dyadic estimate](../../../CombUnipotent/Howe/DyadicBound.lean). The present signed-moment choice of $\psi$ implements the needed cancellation in one coordinate integral.

## AS7. Applying this to JAMS §12.2

Let $G$ be $\mathrm U(p,q)$ or the determinant cover and let the dual orbit have good parity as in [AH6](hom.md#ah6-the-paintings-and-the-algebraic-histories). Use the invariant ideal at its half-neutral parameter as in A4–A6, and genuineness on the cover. The map from paintings to the actual smooth quotient in A08 has the following properties.

1. By [AD8](unitary-double.md#ad8-detecting-a-prescribed-first-step) the history is a nonzero simple smooth Fréchet representation, unitarizable by the invariant integral inner product. Its compact-finite module is the full algebraic history, with annihilator $I_\lambda$ and the unique admissible line on the orbit of that signed diagram. The annihilator is unchanged on the smooth space by AS3, so this is membership in (2.2). This includes $G$ of dimension zero, where the seed is the appropriate one-dimensional character and the orbit is zero.
2. Conversely, an element of (2.2) has a simple pair module by AS3, killed by the same ideal in the same sector. By [AQ7](quiver.md#aq7-consequences-on-the-algebraic-side) it is isomorphic as a pair module to exactly one of the indicated histories. By AS6 the isomorphism and its inverse extend to the smooth spaces. Thus all the representations of the packet have been obtained and are unitarizable.
3. The row bijection in AH6 gives one painting per compact-complex orbit of the transpose shape in the slice. AH4 proves uniqueness of the admissible datum on that orbit including a possibly disconnected preimage. Consequently the map
   $$
         \operatorname{Unip}_{\check{\mathcal O}}(G)
          \ \xrightarrow{\ \operatorname{AC}\ }
                  \operatorname{AOD}(\mathcal O)
   $$
   is a bijection, with the weak cycle the single coefficient one there. An empty diagram set in the prescribed signature gives the empty packet by (29). This gives the asserted AC conclusion after Theorem 12.5. In Counting v4 it gives the painting count of (7.11) and the inputs for the AC calculation of (7.16). It does not identify the distributional wavefront set in (7.12).
4. For the second formulation in [A08](../../../../papers/BMSZ_correction.tex#L83), take the smooth contragredient of each simple unitary history in the ordinary tensor recursion. The $\sigma$ twist and its separating invariant bilinear pairing in [AH7](hom.md#ah7-the-second-tensor-factor) give a smooth realization of this contragredient. Indeed compact orthogonality pairs each isotype perfectly with its dual and the spaces are finite dimensional. Any prescribed smooth contragredient in the category has the same restricted dual. The pairing with a compact type factors through the corresponding dual projection by averaging, and separation in both variables gives the finite-dimensional isomorphism. By AS6 the two realizations are isomorphic. Reindexing the small-group relations by $\sigma$ gives the Hom recursion on the nose at the level of the relations after transport. Taking closures and the chosen completed tensor products preserves this isomorphism. The ordinary tensor with the original input still fails at the three-box test.

The same comparison identifies the one-parity complex linear module of AQ7 with the normalized **smooth** induction used in Counting, and supplies smooth simplicity and membership for the linear-group inductions in AI6. The sections here are smooth moderate Fréchet representations. To check moderate growth directly on a real flag use compact frames and orthogonalize their translates in the positive norm. The singular values of the translated frames lie between $\|g^{-1}\|^{-1}$ and $\|g\|$. On a quotient by earlier columns the least length is bounded below by the same lower bound, by minimizing over earlier columns. Thus every normalization denominator and its inverse are polynomially bounded in $H(g)$. Derivatives of any fixed order along the compact coordinates obey such bounds by differentiating Gram–Schmidt. For the isotropic flag use $S$ on the partner frame and positive orthogonal projection to the residual signed spaces, as in AI2. Residual compact charts use a finite cover with bounded derivatives on smaller charts, and the normalized character and its derivatives are bounded by powers of $H$ by the determinant bounds. This proves (57) on section seminorms for scalar inputs and for moderate residual representations by the product and chain rules, using finitely many continuous Lie derivatives there. Equivalently the compact derivatives of a translated section are combinations of the fixed Lie derivatives with coefficients from the inverse adjoint action, reducing the estimate to its supremum norm and the compact-coordinate value formula. Smoothness on compact charts follows from those same decompositions and compactness. No smooth existence theorem separate from these concrete constructions is used.

For [#435](https://github.com/jiajunma/unipotentrepn/issues/435) the proposed targets are `BMSZ.AC.Smooth.analytic_coefficient`, `pair_closure`, `typeA_closed_injection` and `extend_pair_map`. For [#411](https://github.com/jiajunma/unipotentrepn/issues/411) combine them in `BMSZ.AC.TypeA.smooth_packet_cycle_bijection` with the lower construction and the independent upper bound. The general existence question of [#40](https://github.com/jiajunma/unipotentrepn/issues/40) and the remaining obligations for arbitrary smooth categories in [#393](https://github.com/jiajunma/unipotentrepn/issues/393) have broader scope.
