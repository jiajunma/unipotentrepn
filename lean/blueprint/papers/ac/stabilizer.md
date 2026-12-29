# The full stabilizer class of normalized induction

[AC companion](README.md) · [#347](https://github.com/jiajunma/unipotentrepn/issues/347) · [Signed formula](signed.md) · [The bundle convention](../AC.md#ac06-top-fibres-and-additivity)

The paper needs the dimensions in (9.38). This refinement computes the class **before** taking those dimensions. It applies to the same classical range and the same possibly nonscalar Levi extension. The extension data on the compact linear factor matter here. This is an additional natural-language result, with its own formalization task.

## R1. Input and output

Use a joint good filtration from C2. At a top signed source point $y\in\mathfrak p'$ let
$$
 C_y^H(X)=\sum_j\big[(J'^j\operatorname{gr}X/J'^{j+1}\operatorname{gr}X)_y^{\rm fib}\big]
       \quad\text{in }R(H_y)
$$
where $J'$ is the ideal of the reduced source orbit bound, and $(-)_y^{\rm fib}$ means tensoring with the residue field. Here and below $R(U)$ means the integral group of finite-dimensional rational representations modulo short exact sequences. Use the full compact Levi $H$ of C1, with the action on $\mathfrak p'$ through its smaller matrix factor. Restriction gives the ordinary source class. The extra compact action comes from the extension and cannot in general be reconstructed from the ordinary source class. The same filtration comparison as [AC07](../AC.md#ac07-independence-of-the-good-filtration) works $H$-equivariantly, using both compact actions throughout. For a target top point $x$ denote the class defined with the target powers by $C_x^K(I)\in R(K_x)$.

In the [chain model](eigenflags.md#g1-a-chain-model-and-its-intrinsic-bottom-spaces) let $R\subset K_x$ be the inverse image of the transformations acting by one matrix on each multiplicity space $M_d$ and identically on the chain variable. The matrix must preserve $\beta_d$ and commute with $S_d$. Let $\mathcal B_x$ be the set of individually stable graphs of [D2](signed.md#d2-which-complex-graphs-can-contribute), indexed by their flags. The group $R$ acts on it. For each representative $i$ of an $R$-orbit in $\mathcal B_x$ let $R_i$ be its stabilizer. Use the block path $x_i(s)$ of D3 **before** the correction of the tangent coordinate, and choose $k_i\in K$ and $y_i\in\mathfrak p'$ with
$$
 x_i(1)=\operatorname{Ad}(k_i)(a+y_i).
$$
The residual point $y_i$ is in the source top shape. The maps $h_i(r)=k_i^{-1}r k_i$ on $R_i$ have values in $H_{y_i}$ by R3.

**Formula.** Let $\pi_x:K_x\to R$ be the diagonal projection of R2. Then
$$
 C_x^K(I)=
 \pi_x^*\left(\sum_{i\in R\backslash\mathcal B_x}
     \operatorname{Ind}_{R_i}^{R}\, h_i^* C_{y_i}^H(X)\right).
 \tag{R}
$$
The induction inside the sum is the finite-index operation on representations. It takes one copy of the given space per coset, with the transport determined by the stabilizer action. The empty sum is zero. Every equality in (R) is an equality of classes. It need not split the original filtration as a representation of the entire stabilizer.

## R2. Why the diagonal subgroup suffices

On $T^j M_d$ let $\lambda(z)$ act by $z^{d-1-2j}$ for $z\ne0$. Opposite exponents pair in (G1), so this is an isometry commuting with $L$. It centralizes the matrix image of $R$. In the double cover use $\lambda(z^2)$ to lift the cocharacter by a monomial square root of its determinant. Commuting matrices have commuting lifts in the square-root model.

A map between blocks of lengths $d$ and $b$ commuting with $x$ is determined on $M_d$ by terms landing in $T^\ell M_b$ with $\ell\ge\max(b-d,0)$, since $T^d$ kills its image. The weight of that term under conjugation by $\lambda$ is $b-d-2\ell\le0$, with equality only at $b=d,\ell=0$. It follows that
$$
 \pi_x(g)=\lim_{z\to0}\lambda(z)^{-1}g\lambda(z)
$$
exists for each $g\in K_x$, retains the equal-length diagonal terms, and fixes the sheet value. It preserves the form, commutes with $L$ and $x$, and is regular by the matrix expression. Thus it is a retraction onto $R$. The limit is unchanged by using the squared cocharacter.

For any finite-dimensional rational $K_x$-module we require a little care. The cocharacter just used normalizes $K_x$ and need not itself centralize $x$. The following elementary argument avoids equipping an arbitrary module with an extra grading. Write $U=\ker\pi_x$. It is a subgroup of the upper unitriangular matrices in a suitable basis, by the strict weights above. In the cover its sheet coordinate is $1$. For any $u\in U$ the curve $u^z=\sum_{j\ge0}\binom zj(u-1)^j$ in matrix coordinates is polynomial and lies in $U$ since the equations hold at all nonnegative integers. Its image under any rational representation is polynomial in $z$. Finite differences at integers show that the representing matrix of $u$ is unipotent. Indeed the $m$th forward difference at zero is its difference from the identity raised to the $m$th power, which vanishes for large $m$.

A group of upper unitriangular matrices is nilpotent, since a commutator of maps strictly advancing the flag by $a,b$ advances it by at least $a+b$. Thus the image of $U$ in every nonzero finite-dimensional module has a nonzero fixed space. To prove this induct on dimension. If the image is nontrivial, its last nontrivial lower central group contains a nonidentity central unipotent. Its fixed space is proper, nonzero and invariant under the image. Apply induction. Since $U$ is normal, the full $U$-fixed space is $K_x$-stable. Pass to the quotient and repeat. Every factor obtained this way factors through $\pi_x$. Hence restriction $R(K_x)\to R(R)$ and inflation along $\pi_x$ are inverse maps on classes. This proof applies to disconnected stabilizers.

The matrix group of $R$ is a product of full orthogonal, symplectic and general linear groups by D1. Indeed use the two isometry groups on orthogonal signs or one general linear group on a pair of dual signs. The sheet is either absent or the inverse image under the determinant square root. A compact real form is Zariski dense by the same polar and chart argument as C8 after putting each form in standard coordinates. Thus finite-dimensional rational representations split by compact averaging and their characters determine their classes by coefficient orthogonality. For the finite-index subgroups $R_i$, the flag stabilizers are closed and their finitely many cosets are open and closed. Finite-index transport is therefore algebraic as well as exact.

## R3. A constant representation along each flag

The block paths in [D3](signed.md#d3-deformations-inside-the-cartan-slice) have the following two properties.
$$
 r x_i(s)r^{-1}=x_{ri}(s),\qquad
 x_i(z^2)=z^2\operatorname{Ad}(\lambda(z))x_i(1).
 \tag{R1}
$$
For the first property the ordinary blocks act on the chain variable tensored with the identity of $M_d$. The form correction is natural for isometries of the multiplicity form. In a symmetric plane the two complementary isotropic lines specify the operator with eigenvalues $1,-1$ without choosing the sizes of the two generators. Transport sends that ordered pair to the corresponding ordered pair. The same applies to $D$ on the four-space. Thus $R_i$ centralizes the entire path. At $s=1$ it centralizes both parts of the Jordan decomposition, since the semisimple part is the polynomial from C5. This proves the assertion about $h_i$.

For the second property let $s=z^2$. In the ordinary block a chain step has conjugation weight $-2$ and the extra arrow from $T^{d-1}$ to $T^{d-2}$ has weight $2$ with coefficient $s^2$. The coefficient of a term lowering the index by $2j$ in the form correction $C_s$ is proportional to $s^{2j}$. Indeed this is the coefficient of $T^{d-1}$ on reducing $T^{d-1+2j}$ by the defining polynomial of D3. Thus $C_s=\operatorname{Ad}(\lambda(z))C_1$ and the same holds for its binomial square root. In the exceptional four-space the diagonal, upper right and lower left blocks in bottom, top order have conjugation weights $0,-2,2$. Their scalar dependence is $s,1,s^2$, as required. The length-one block has weight zero with coefficient $s$ if selected, or is the zero operator. These checks prove (R1).

Choose the projection to $T_x$ in G6 equivariant for $R$ and the involution. Such a projection exists by averaging over the compact form and the commuting involution. Choose the complement to $\mathfrak k_x$ in $\mathfrak k$ equivariantly for $R$ as well. The unique solution in D3 killing the coordinate $w_+$ now commutes with $R_i$ by uniqueness and is transported to the corresponding solution for $ri$. Write $g_i(s)$ for this correcting element. It lies in the sheet through $1$. After extending the fraction field of $\mathbf C[[s]]$ to contain the needed roots, the corrected point is
$$
 \operatorname{Ad}\big(g_i(s)\lambda(z)k_i\big)(sa+s y_i).
$$
Every $r\in R_i$ is conjugated back by this product to $h_i(r)$, since the two preceding factors commute with $R_i$. These expressions only require field extension to **compare representations**. The base parameter on each graph still has order one.

Now take one homogeneous source layer $N=J'^j\operatorname{gr}X/J'^{j+1}\operatorname{gr}X$ in D4. The ideal $J'$ is homogeneous, by scalar stability of the nilpotent shape and the Cartan slice. Scaling degree $n$ by $s^{-n}$ identifies its fibre at $y_i$ with the fibre at $s y_i$. In fact for a homogeneous linear coordinate $u$, the evaluation relation $u-u(y_i)$ is sent to $s^{-1}(u-u(s y_i))$ times the scaled vector. This identification commutes with the stabilizer. The evaluation in C5 at the corrected point is therefore the $R_i$-representation $h_i^* N_{y_i}^{\rm fib}$ over the enlarged field. The sign of the action follows from $F(kh)=\sigma(h)^{-1}F(k)$, since left translation by a stabilizer evaluates at the inverse translate. The two inversions cancel.

## R4. Comparing characters without a flatness assumption on the original family

Complete the lattice for $N$ as in D4, obtaining $M$ at $(x,0)$. All the finite jets at this point are rational for the stabilizer. Equivariance of the parameter choice lets $R$ act on the quotient
$$
 D=M/(w_+)M
$$
over $\mathbf C[[s]]$ with $s$ fixed. By D4 this module is finite free. The representation on $D/sD$ has as its class the sum of the reduced top fibres for the special module. Indeed each completed reduced layer at $s=0$ is free over $\mathbf C[[w_+]]$. Quotient by $w_+$ is exact on these successive sequences, since each free quotient admits a module splitting. The resulting maps are equivariant, with no equivariance required of the splittings.

For each $r\in R$ the trace of its action on $D$ belongs to $\mathbf C[[s]]$. Over the generic field the module decomposes by the idempotents of D2, permuted by $R$. In one orbit the stabilizer of a representative acts by the representation in R3. Choosing one transporter per coset identifies the sum of those spaces with its finite-index induction. Thus for every $r$ the generic trace is the **constant** trace of the right side of (R) on this source layer. This includes elements permuting two different flags, whose off-diagonal part contributes zero to the trace. Equality over the field extension implies equality in the power series ring by injectivity. Set $s=0$ and use the character criterion from R2.

Sum over the source layers and use C7, S1 and S2 to transfer the equality to the restriction of $C_x^K(I)$. Inflation along $\pi_x$ now proves (R). By [the orbit bundle equivalence](../../../CombUnipotent/Homogeneous/ClassicalClasses.lean) this also proves the assertion for equivariant homogeneous bundle classes. Replacing $k_i$ by another choice conjugates $h_i$ and the residual fibre by the corresponding $H$-element. Changing a transporter gives the usual change of basis in the induced representation. All other auxiliary choices give the same class because the left side is intrinsic. Central deck elements belong to every $R_i$, are unchanged by conjugation, and act on each summand through the given extension.

## R5. Checks

* Taking dimensions in (R) gives one copy of the source rank per stable graph, exactly the count in D4. If the source top bound is strict, every summand vanishes.
* For the orthogonal plane with zero middle, $\kappa=1$ and target signature $(1,1)$, $R=\mathrm O(1)\times\mathrm O(1)$ acts transitively on the two isotropic lines. The stabilizer is the diagonal subgroup. A character of this subgroup gives its two extensions, each once, in the induced class. A change of the compact linear character changes which two extensions occur while preserving rank two. This illustrates why retaining $H$ in R1 is necessary.
* In the symplectic four-space exception the split pair gives the two involution eigenlines in a symmetric multiplicity plane. Changing the sign on only one eigenspace exchanges its two isotropic lines. It therefore permutes the flag summands in (R). For a genuine cover, the lift acts with the prescribed central sign on the fibres while its permutation is exactly the underlying matrix permutation.

Suggested formalization order for [#347](https://github.com/jiajunma/unipotentrepn/issues/347) is `diagonal_retraction`, `stabilizer_restriction_injective`, `equivariant_flag_paths`, `branch_fibre_action` and `induced_stabilizer_class` in `BMSZ.Theory.LeviExtension`. Proving the weak theorem first permits the character argument to reuse the free module of D4.
