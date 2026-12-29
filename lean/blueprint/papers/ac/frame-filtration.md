# The parabolic annihilator bound using only matrix frames

[AC companion](README.md) · [#601](https://github.com/jiajunma/unipotentrepn/issues/601) · [#602](https://github.com/jiajunma/unipotentrepn/issues/602) · [#603](https://github.com/jiajunma/unipotentrepn/issues/603) · [The stable parabolic ideal](parabolic-core.md) · [JAMS 9.5](https://doi.org/10.1090/jams/1082)

The aim is a good filtration on the quotient by the parabolic core. It suffices to test words at matrices $g\in G$ with values in the fixed Levi symbol algebra, retaining that algebra's nilpotents. The data in order are

1. a finite module in degree zero obtained by clearing powers of variables,
2. lower triangular representatives of flags on finitely many pivots,
3. the two filtrations on the parabolic core quotient,
4. a count of distinct evaluations if a top length is needed.

The first three parts through HF4 prove the upper bound used in 9.5, before any multiplicity calculation. HF5–HF6 apply to the mixed maximal ideal. All scalar rings and matrix spaces are over $\mathbf C$ unless a different field is indicated.

## HF1. One degree in a graded domain

Let $A$ be a finite type domain over $\mathbf C$ and $C$ a domain generated over $C_0=A$ by a finite list of degree-one elements $u_i$ in a nonnegative grading. Assume at least one $u_i$, say $u$, is nonzero. The set of $\alpha\in\operatorname{Frac}C$ such that
$$
             \alpha C_d\subseteq C_d
          \qquad \text{for all sufficiently large } d
 \tag{HF1}
$$
is a finite $A$-module. The threshold may depend on $\alpha$.

Indeed this is an $A$-module, and each such $\alpha$ is integral over $A$. Take one $d$ in the valid range. The nonzero finite $A$-module $C_d$ contains $u^d$. Write multiplication by $\alpha$ on a list of generators as a matrix over $A$. Its monic characteristic polynomial at $\alpha$ kills all these generators, by the adjugate identity. It therefore vanishes in the fraction field. Also $\alpha\in C[1/u]$ since $\alpha u^d\in C_d$.

Here is a common finite module for **all** these elements. Choose a polynomial subring $P\subseteq A$ over which $A$ is finite. For completeness, start with any finite list of generators of $A$. If they are dependent, take a nonzero polynomial relation. A linear change with the top homogeneous part nonzero on the last direction makes it monic in the last generator after scalar division. This makes the ring finite over the algebra of the remaining generators. Repeating proves the assertion, including the case $P=\mathbf C$.

Put $K=\operatorname{Frac}P$. Localize $C[1/u]$ at $P\setminus0$. The result is a nonzero finite type $K$-algebra. Evaluate it at **one** maximal ideal to get a finite extension $L/K$. To see finiteness, the same normalization over the infinite field $K$ writes the residue field as finite over a polynomial ring. This polynomial ring must be a field. In an integral extension that is a field, the monic equation of the inverse of any nonzero base element expresses that inverse in the base by multiplication by a suitable power. Thus there are no variables. The evaluation is injective on the module (HF1). Each nonzero difference in it is algebraic over $K$ by integrality over $P$ and has nonzero constant term in its minimal polynomial, so cannot map to zero. All its images are integral over $P$, by transitivity of integral dependence. Explicitly, adjoining one such element to the finite $P$-module $A$ again gives a finite $P$-module.

The integral elements of $L$ lie in a finite $P$-module. Choose a $K$-basis $b_i$ of $L$ scaled by nonzero elements of $P$ to make each $b_i$ integral, clearing the denominators of its monic equation. For integral $z$ all $\operatorname{Tr}_{L/K}(zb_i)$ are in $P$. Indeed the characteristic roots are integral by the monic equations, their sum is in $K$, and $P$ is integrally closed by unique factorization. The pairing is nondegenerate since any nonzero $v$ pairs with $v^{-1}$ to $[L:K]\ne0$. In the trace-dual basis these traces are the coordinates of $z$. This proves the bound. Noetherianity and the injection give finite generation over $P$ and hence over $A$.

## HF2. High-degree products in an arbitrary ambient module

Let $R$ be a finite type algebra, $S=R[U_1,\ldots,U_m]$ with $m\ge1$ and variables of degree one. Take a nonnegative graded $S$-module $H$, possibly very large. Assume a vector of $H_0$ killed by all monomials of some fixed degree is zero. Let $B$ be a finitely generated graded submodule. Then
$$
 \mathcal E(B)=\{v\in H_0:\ \exists d,\ \forall\text{ monomials }T
                \text{ of degree }d,\ Tv\in B_d\}
 \tag{HF2}
$$
is finite over $R$. The predicate persists in all larger degrees by factoring monomials. It is equivalent to a separate power of each $U_i$ sending $v$ into $B$, since a sufficiently large monomial is divisible by one of those powers.

Choose a finite filtration of $B$ by graded submodules from zero to $B$, with successive quotients a graded domain $C=S/\mathfrak p$ whose generator is placed in degree $e\ge0$. To construct it, in each nonzero remainder choose a nonzero homogeneous element with maximal annihilator among such elements. Its annihilator is homogeneous and prime. For homogeneous $a,b$ with $ab$ killing the vector and $b$ failing to kill it, maximality applied to its multiple by $b$ forces $a$ to kill it. Leading nonzero components modulo the annihilator give primality for arbitrary elements. Adjoin the cyclic submodule and continue. The ascending chain condition on $B$ stops the construction.

Apply $\mathcal E$ along this filtration. It starts at zero by the separation hypothesis. For adjacent terms $B'\subset B''$ and $v\in\mathcal E(B'')$, write $a_T\in C_{d-e}$ for the image of $Tv$ at all sufficiently large $d=\deg T$. If all variables vanish in $C$ these images are eventually zero, so $v\in\mathcal E(B')$. Otherwise choose $u$ the nonzero image of one variable $U$. Set
$$
             \alpha(v)=u^e a_{U^d}/u^d\quad\text{in }\operatorname{Frac}C .
$$
The value is independent of $d$ in range by compatibility with multiplication by $U$. The map is $R$-linear by using a common range for any finite sum. For any monomial $T$ of degree $d$ in range compute $U^d T v=T U^d v$ modulo $B'$. Writing $\bar T$ for the image in $C$ gives
$$
                     \bar T\,\alpha(v)=u^e a_T .
$$
The factor $u^e$ exactly restores degree $d$. Thus $\alpha(v)$ satisfies (HF1), since the $\bar T$ span $C_d$ over $C_0$. Its kernel consists precisely of $\mathcal E(B')$, by the identity and $u\ne0$. Now use HF1 with $A=C_0$, a quotient of $R$. Noetherianity makes the image finite over $R$. Lifting generators through the finite filtration proves (HF2).

Only the small submodule $B$ needs to be Noetherian. In particular no reducedness assumption on the coefficient ring or the action on $H$ is needed. Integrality alone would be insufficient here. In $\mathbf C[t,\epsilon]/(\epsilon^2)$ the elements $\epsilon t^j$ are integral over $\mathbf C$ and linearly independent. The shifted domain argument is what controls each layer.

## HF3. A spanning list of flag pivots

Use the full general linear, orthogonal and symplectic groups and the flags of [PJ1](parabolic-core.md#pj1-a-left-ideal-at-each-flag). In a skew algebra include the orthogonal complements of the prescribed planes, so the block sizes are symmetric. Omit duplicate steps. By bases of paired vectors put the form matrix on the reverse diagonal with entries $\pm1$, using opposite signs on opposite positions for an alternating form. This is possible also on the middle space, by hyperbolic pairs and a last unit vector in odd orthogonal dimension. Use the standard positive Hermitian form in this basis. Then $g^\dagger\in G$ whenever $g\in G$, since the form matrix is real and unitary and its inverse is itself up to sign. In the linear case there is no complement condition. In products use all the flags independently.

For each proper positive flag dimension $d$ take $w_d=e_1\wedge\cdots\wedge e_d$. Let $w$ be their tensor product, using $w=1$ for an empty list. Write $gw$ for the exterior tensor action. Choose finitely many $g_i\in G$ such that $g_i w$ form a basis of the span of all $gw$. Put
$$
              p_i(g)=(g_i w)^\dagger gw=w^\dagger(g_i^\dagger g)w.
$$
The $p_i$ have no common zero by positive definiteness. The tensor $gw$ is a fixed linear combination of the $p_i(g)$ with vector coefficients, by inverting the Hermitian Gram matrix. These assertions hold on the whole group, including its different components. For each $i$ put $h=g_i^\dagger g$. Then $p_i(g)$ is the product of the leading $d$-rowed minors of $h$ at the block cuts.

When $p_i(g)\ne0$ write $h=l b$ in ordinary block elimination, $l$ lower unitriangular and $b$ upper block triangular. Invert the first pivot block, subtract its multiples below, then continue. Each new leading determinant is a ratio of two successive nonzero leading determinants. Uniqueness follows by the trivial intersection of the two triangular groups with these conventions. For a form matrix $J_0$ the automorphism $h\mapsto J_0^{-1}h^{-t}J_0$ preserves each of those triangular groups since the block list is symmetric. Both factors are therefore fixed by uniqueness, so $l\in G$ and $b$ belongs to the flag stabilizer $P$. Thus $g=k_i b$ with $k_i=(g_i^\dagger)^{-1}l$.

Both $k_i$ and $k_i^{-1}$ are polynomial in $p_j(g)/p_i(g)$. In fact the first $d$ columns of $h$ times the inverse of their top $d$ rows give a matrix with identity top block. Each lower entry is, up to its determinant sign, a one-row replacement minor divided by the leading minor. Multiply numerator and denominator by all the other leading minors. The numerator is a coordinate of $h w$ and therefore a linear combination of $p_j(g)$. Doing the same normalization with $l$ gives the identical block of columns. The last block of columns within these first $d$ columns is unchanged by normalization of $l$, because the inverse of the top $d$ rows there is lower unitriangular. This recovers every strict lower block of $l$ at its own cut. The inverse of $l$ is a finite geometric sum. This proves the polynomial claim, including the trivial case with no cuts.

For example for a single isotropic line in dimension three include both cuts $1,2$. The product of the two leading minors suffices. No division by a coordinate of the line outside this chart or extraction of a square root of a determinant is involved.

## HF4. The filtration on the common quotient

Take the letters, parabolic left ideal $L_0$, fixed quotient $T=U/L_0$ and two-sided core quotient $D=U/K(J)$ of PJ1. Use only the PBW description before its flag charts. Set $R=\operatorname{Sym}\mathfrak g$, and write $C=\operatorname{gr}T$, a quotient ring of $R$ with the actual Levi equations and free radical block. Use the auxiliary filtration
$$
 F_jD=\{[u]:\ \text{for all }g\in G,\ [\operatorname{Ad}(g^{-1})u]\in T_{\le j}\}.
$$
As in [PJ2](parabolic-core.md#pj2-the-filtration-given-by-all-flags) the transported class modulo $T_{\le j-1}$ gives an injection of $R$-modules
$$
 \operatorname{gr}_F D\hookrightarrow W=\mathbf C[G]\otimes C,\qquad
 r\longmapsto r_g=\text{image of }\operatorname{Ad}(g^{-1})r\text{ in }C
                  \quad\text{for the scalar action of }R.
 \tag{HF4}
$$
Here one can use the coordinate ring of regular matrix functions on $G$, with inverse entries allowed. The image of a symbol $v$ is a function $v(g)$ with values in the fixed graded component of $C$. Indeed for each representative of original order $a$, the transported section in $T_{\le a}$ has polynomial coefficients in matrix and inverse entries. Project to order $j$ by any linear extension from $T_{\le j}$ in a containing finite level. The result at every group element is independent of the extension. Equality in $W$ is detected by such evaluations by linear coordinates on the finite coefficient span, even if $C$ has nilpotents. The definition of $F$ proves injectivity on each level, and the separate matrix degrees in $C$ give injectivity on the sum. The symbol of $1$ goes to $1$. The covariance law is $v(gb)=b^{-1}v(g)$ for $b\in P$ acting by the given conjugation on $C$.

To use HF2 introduce one auxiliary indeterminate $z$, unrelated to word degree. Take $H=W[z]$, graded by $z$, with $S=R[U_i]$ acting by (HF4) and $U_i\mapsto p_i z$. Let $B=S\cdot1\subset H$. The $p_i$ have no common zero, so the separation condition holds by evaluation on $G$. This argument uses the actual $C$-valued functions. We claim every $v$ in (HF4) as an image of $\operatorname{gr}_F D$ lies in $\mathcal E(B)$.

Fix $i$. On $p_i(g)\ne0$, $v(k_i)$ is polynomial in the pivot ratios with coefficients in $C$ by HF3. Lift these finitely many coefficients to elements of $R$. For each such lift $a$ the polynomial $\operatorname{Ad}(k_i)a$ in $R$ has coefficients polynomial in the same ratios. Under the scalar map of (HF4) it gives
$$
        \text{image of }\operatorname{Ad}(g^{-1})\operatorname{Ad}(k_i)a
                 =b^{-1}(\text{image of }a)\quad\text{in }C .
$$
Consequently $v(g)=b^{-1}v(k_i)$ is polynomial in $p_j(g)/p_i(g)$ with coefficients in the image of $R$ under (HF4). Multiply by $p_i^d$ with $d$ **strictly larger** than the total degree in ratios. The right side becomes homogeneous of degree $d$ in the pivots with every monomial divisible by $p_i$. Both sides now vanish also where $p_i=0$. This is an identity in $W$. Multiplication by $z^d$ gives $U_i^d v\in B$. Do this for every $i$, then apply HF2.

Thus $\operatorname{gr}_F D$ is a submodule of a finite $R$-module and is finite. It is graded by its original order. Lifting homogeneous generators proves $F$ good by induction from its zero negative levels, including finiteness of its individual levels. Its annihilator is precisely the kernel of $R\to W$, by the presence of $1$ and the scalar action. Evaluation and the Nullstellensatz give
$$
          V(\operatorname{gr}_{\rm PBW}K(J))
        =\overline{\{\,\operatorname{Ad}^*(g)y:
                         g\in G,\ y\in V(\ker(R\to C))\,\}} .
 \tag{HF4a}
$$
Indeed an equation on the right maps to a nilpotent of $W$, and the two good filtrations have the same support by [B6](cycles.md#b6-independence-and-exact-sequences-for-pair-modules). This proves the closure formula with the ordinary PBW filtration. It works without a projective presentation, a closed-image theorem, or a reduced equation for the input.

For [JAMS 9.5](parabolic-core.md#pj6-the-entire-extension-in-proposition-95) apply [PJ4](parabolic-core.md#pj4-evaluation-for-the-normalized-real-action) up to (PJ7), which uses only evaluation. For the entire Levi extension use the two separate annihilators in PJ6. After the antipode and the normalizing shift the linear symbol is still zero on points and the middle symbol is bounded by the given closure. Take the full stable core on the Levi, which preserves that bound. Then (HF4a) and [I2](insertion.md#i2-complex-bounds-and-attainment) prove the asserted annihilator bound. This uses only the inequalities at an ordinary complex flag. The filtration on the **induced representation** and its individual top ranks are computed independently by [C7](compact.md#c7-identifying-both-axes) and [Y7](minors.md#y7-comparing-the-actual-representations).

## HF5. Distinct evaluations bound generic length

Here is a useful consequence of the same filtration. Let $R$ and $W$ be finite type complex algebras with a homomorphism $R\to W$. Let $\mathfrak p$ be a minimal prime of the kernel. Assume $W_{\mathfrak p}$ is reduced, where localization inverts $R\setminus\mathfrak p$. Let $N\subset W$ be a finite $R$-submodule. On some nonempty relatively open subset of $V(\mathfrak p)$ assume that, above each complex point $x$, evaluation on $N$ at complex points of $W$ over $x$ gives at most $a$ distinct functionals. Then
$$
                \operatorname{length}_{R_{\mathfrak p}}N_{\mathfrak p}
                          \le a .
$$

In fact $\mathfrak p R_{\mathfrak p}$ is the radical of the localized kernel. Reducedness makes it the kernel itself. Hence $W_{\mathfrak p}$ is a finite type algebra over the residue field $K=\operatorname{Frac}(R/\mathfrak p)$ and this length is dimension over $K$. Suppose $a+1$ elements of $N$ are independent there. In the algebra after extending scalars to an algebraic closure $\Omega$ of $K$, they remain independent by vector space bases. This algebra is reduced. For one simple finite extension, tensoring the injection of a reduced algebra into the product of its prime fraction fields remains injective by a finite basis. Over each such field the defining polynomial stays square-free by its Bézout identity with the derivative in characteristic zero. Hence the extension still injects into a product of reduced algebras. Iterate and use that every tensor involves only finitely many algebraic scalars.

The element evaluations at $\Omega$-points now separate that $(a+1)$-dimensional span by the Nullstellensatz. Thus $a+1$ evaluations give a nonzero determinant. They lie over the **same** generic point. This would also occur at a complex point of the given open subset. Indeed choose a nonempty principal open in it relative to $V(\mathfrak p)$. Use $a+1$ lists of the finitely many generator coordinates of $W$, require the relations of $W$, common values on generators of $R$, the equations of $\mathfrak p$, and invert both that principal function and the determinant by extra variables. These complex polynomial equations have a solution in $\Omega$, so their ideal is proper and there is a complex solution. This contradicts the evaluation bound. This proof allows the fibre above every closed point to have positive dimension.

## HF6. What one flag gives

Apply HF5 with $W$ of (HF4), $N=\operatorname{gr}_F D$ and $\mathfrak p$ the generic prime of a component meeting an open full orbit $\mathcal O$ of (HF4a). Assume that for every top point the incidence has at most $a$ distinct flags, and that the Levi symbol algebra is reduced at every corresponding Levi point. We obtain length at most $a$ for the ordinary PBW quotient at $\mathfrak p$.

To check this, localize first on a principal open of the ambient matrix space meeting the component inside the top and avoiding the other components and boundary in the image closure. Such opens exist by taking the complement of their finite closed union and restricting to the chosen component. Every complex point of $W$ there is a pair $(g,y)$ with the stated Levi condition. Near it the second factor is reduced since it is polynomial in free radical coordinates over the local Levi model of [PJ1](parabolic-core.md#pj1-a-left-ideal-at-each-flag). The group is reduced as used in HF4. A tensor of reduced finite type complex algebras is reduced, since it is separated by evaluations on pairs of points. To see separation, take linearly independent second coefficients and test the first coefficients by all evaluations, then use independence and the Nullstellensatz. For the second factor one can localize on a reduced principal neighbourhood, since the nilradical is finitely generated. Thus every localization at a maximal ideal on this open is reduced. This gives reducedness there, by testing the annihilator of any nonzero nilpotent at a maximal ideal, and hence at $\mathfrak p$.

Over a fixed top $x$, two such pairs with the same flag have $g'=gb$ and $y'=\operatorname{Ad}^*(b^{-1})y$ for some $b\in P$. Their evaluations on $N$ coincide by the covariance in HF4. This proves the hypothesis on the number of evaluations. Apply HF5, then use the generic length comparison of B6. An infinitesimal test on the flag fibre is unnecessary here. Reducedness at the generic point of the **total** algebra is essential. With $R=\mathbf C[t]$ and $W=N=R/(t^2)$, one closed point gives one evaluation and the length is two.

In particular if $a=1$, the ordinary PBW quotient has precisely the reduced ideal locally at the whole top. The length is positive by (HF4a). A cyclic quotient of length one is the residue field there. The finite module given by the radical ideal modulo the defining ideal therefore vanishes at every such generic prime. Its support is closed and invariant under the full group. If it met the top it would contain that orbit and its generic points. The same proof applies to any fully invariant quotient of $D$ of the same support, since the ordinary quotient map is strict. In [PB2](mixed-pbw.md#pb2-one-flag-for-each-added-bad-pair) the flag is forced by the **point** calculation $E=\ker x\cap x^q V$ of [I3](insertion.md#i3-one-power-forces-all-flags-and-kills-their-vertical-tangent). In [PB3](mixed-pbw.md#pb3-the-kernel-flag-in-type-a) the flags are the kernels of the powers. The calculation works on both components in the very even case.

For [#601](https://github.com/jiajunma/unipotentrepn/issues/601) use `BMSZ.AC.HighDegree.finite_saturation_zero`. The proof can take $H$ simply as a list of spaces with commuting degree-raising maps. For [#602](https://github.com/jiajunma/unipotentrepn/issues/602) use `BMSZ.AC.ParabolicCore.pivot_cover`, `finite_frame_filtration` and `bound_from_frames`. The extra requirement of [#603](https://github.com/jiajunma/unipotentrepn/issues/603) concerns `generic_length_le_values` and `one_flag_local_ideal`. The [library table](library.md) lists the commutative algebra starting points. Retain [PJ2–PJ3](parabolic-core.md#pj2-the-filtration-given-by-all-flags) for the closed projection and the projective alternative.
