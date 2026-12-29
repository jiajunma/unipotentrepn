# Parabolic induction with a general Levi cycle

[AC companion](README.md) · [#508](https://github.com/jiajunma/unipotentrepn/issues/508) · [#509](https://github.com/jiajunma/unipotentrepn/issues/509) · [#511](https://github.com/jiajunma/unipotentrepn/issues/511) · [JAMS §§4.1 and 9.6](https://doi.org/10.1090/jams/1082) · [Counting v4 §§2.4–2.6](https://arxiv.org/abs/2205.05266v4)

Here the symbols on the linear blocks can be **nonzero**. This extends the zero-section calculation used for (9.38). We reduce the calculation of a full stabilizer class to finite-dimensional inducing factors using exterior powers over the integers. The only new boundary test needs two adjacent columns of a zero-one matrix.

## LA1. Data and answer

Use one of the six [groups in C1](compact.md#c1-the-actual-groups). Use the full orthogonal action in ordinary types $B,D$ until LA7. Fix a real parabolic stabilizing a totally isotropic flag, with successive complex dimensions $n_1,\ldots,n_l$ of the quotients, in order from the smallest plane. Write $G_0'$ for the residual real group and $H$ for the complexified compact Levi. The other real Levi factors are $\mathrm{GL}_{n_h}(\mathbf R)$ or $\mathrm{GL}_{n_h/2}(\mathbf H)$ as in C1. Use the product cover with matching deck signs in type $M$.

Let $X$ be a finite-length Harish-Chandra module for this Levi. Use normalized compact induction as in C3 and W3. For any given smooth realization this gives the compact-finite module of normalized real induction. Bound its **input** symbol by the product of the following complex orbit closures.

* Use a partition $\mu^h$ of $n_h$ with columns $c^h_1\ge\cdots\ge c^h_{l_h}>0$ on block $h$. Use even columns in the quaternionic case.
* Use a classical shape $\nu$ on the residual term. A zero-dimensional residual module space for the defining matrices is allowed. The representation of its group can still be nonzero.

Use complex trace on the original defining spaces. An upper bound on the input annihilator suffices by [B2](cycles.md). Work with the **joint** top classes $C^H_{(y_1,\ldots,y_l,y')}(X)$ of [R1](stabilizer.md#r1-input-and-output), now including the linear symbols. Each $y_h$ has one possible compact-complex orbit by [A2](linear.md#a2-the-nilpotent-orbits-on-the-slice). The point $y'$ ranges over the signed orbits of shape $\nu$. Split by deck sign before the calculation.

Concatenate the lists $c^1,\ldots,c^l$ in their given order, then read the resulting list **backwards**. Apply [I1](insertion.md#i1-the-insertion-rule) once per entry, starting with $\nu$. Write $e_j\in\{0,1\}$ for the exceptional indicators at these steps, $D$ for the resulting complex shape, and $F$ for a candidate signed target of that shape.

1. The induced symbol and the annihilator are bounded by $\overline{\mathcal O_D}$. This is the closure induced from the stated product of complex orbits.
2. Invert the signed steps (I') on $F$. Each inverse is unique when it exists. If a test fails, the coefficient is zero. Otherwise denote the resulting signed residual orbit by $F'$. Then
   $$
     m_F(\operatorname{Ind} X)
        = \left(\prod_j (1+e_j)\right) m_{(\mu^1,\ldots,\mu^l,F')}(X).
     \tag{LA}
   $$
   Here $m$ is the sum of ranks of the ideal layers. In particular the formula is valid when the given product is just an upper bound.
3. For the **strong** answer, expand each linear stabilizer factor of the input class into virtual finite-dimensional classes on its column blocks by LA4. Starting at $F'$ with the residual class and these additional actions, apply [formula (R)](stabilizer.md#r1-input-and-output) in the same order as the insertions. In each step carry the unused compact actions by the identity on them. Extend by addition and subtraction. This uses only the joint top classes, is independent of the expansions and keeps the whole central action.

The empty list gives identity induction. The method works at singular character parameters. No simplicity assumption on a restricted Lie module is used.

## LA2. A linear flag with a specified list of dimensions

Let $T$ be nilpotent of size $n$ and $c$ a decreasing list of positive column heights with sum $n$, for a shape $\mu$. Consider flags
$$
  0=U_0\subset U_1\subset\cdots\subset U_b=\mathbf C^n,
  \qquad\dim(U_j/U_{j-1})=c_j,\qquad T U_j\subset U_{j-1}.
  \tag{1}
$$
They exist precisely for the power bounds $\operatorname{rank}T^j\le\sum_{i>j}c_i$. Indeed $U_j\subset\ker T^j$, which proves necessity and uniqueness when the ranks are exact. Conversely prepare a zero-one array with column sums $c_j$ and row sums the Jordan lengths of $T$. Begin with left-justified rows of $\mu$. Perform the one-box transfers of A2 down to the required row list. For each transfer from a longer to a shorter row, move a one in a column where the shorter row has zero. Such a column exists by the strict inequality of lengths. This proves existence, including transfers into empty rows. In each Jordan row, from the kernel end upwards, put the vectors in the successive columns carrying a one. Span $U_j$ by the vectors assigned to the first $j$ columns. Moving one step by $T$ moves to a strictly earlier column or to zero.

If a rank drops there is a **projective line** of flags. Let $S_j$ consist of the rows used in column $j$. If $S_j\supset S_{j+1}$ for every $j$, all rows are left justified, giving exactly $\mu$. Thus there are adjacent columns and rows $u\in S_j\setminus S_{j+1}$ and $v\in S_{j+1}\setminus S_j$, since $|S_j|\ge |S_{j+1}|$. Write $a,b$ for their assigned vectors at these two columns. In $U_j$ omit $a$ and adjoin any line in $\langle a,b\rangle$. Both images under $T$ already lie in $U_{j-1}$. Also $T U_{j+1}$ has no $a$ component, since the row $u$ misses column $j+1$. So every line works, and the choices give different flags. This proof uses no restriction on equal heights.

## LA3. Refinement and exclusion of the boundary

Consider the complex flag incidence. At the central parameter require the skew matrix $x$ to stabilize the flag, its transformations on the successive isotropic quotients to satisfy the linear bounds, and its transformation on the middle orthogonal quotient to lie in the prescribed residual closure. At parameter $s$ subtract $s\alpha_h$ on quotient $h$ before imposing its bound, with $\alpha_1>\cdots>\alpha_l>0$ fixed. The conditions on the opposite quotients follow by skewness. The incidence projects to a closed set in $(x,s)$ by [G2](eigenflags.md#g2-the-family-before-any-rank-cutoff), applying the projective elimination there to one plane at a time. In particular the flags are retained at a limit, with all the input bounds. Finite unions of stricter product bounds can be used in this assertion.

At $s=0$ refine each successive quotient by (1) and take inverse images in the flag. All these new planes are isotropic since the original planes were. Conversely forgetting the refinements gives the required bounds by LA2. Hence the central projection equals that of the refined flag with zero transformations on each linear layer. In the order of construction in LA1, [I2](insertion.md#i2-complex-bounds-and-attainment) applies successively. More explicitly, at the first outer plane the remaining flag is a flag of its orthogonal quotient. Its possible transformations on that quotient form the preceding induced closure, by induction. All upper blocks of the outer step are free. This gives exactly $\overline{\mathcal O_D}$. This closure is also the closure of all conjugates of the original input orbits plus the original radical. For fixed flags use the block diagonal plus arbitrary strictly upper part, with the input orbits dense in their closures, then translate by the group. A simultaneous maximal rank locus is open, and attained over the original input orbits by the next paragraph. This proves the complex induction claim.

Over a top $x$, I2 forces equality of the preceding ranks at every step. By [I3](insertion.md#i3-one-power-forces-all-flags-and-kills-their-vertical-tangent) there are just $1+e_j$ possible outer planes at that step. Repetition gives finitely many refined flags and exact residual shape. Any linear rank drop in the unrefined flag would give infinitely many refinements by LA2, holding the other flags fixed. This proves equality of **all** the input shapes. In particular the special projection for every strictly smaller product misses the top. The same proof applies to any bounded input supported off the joint top. There are only finitely many smaller shapes, and a point of smaller shape on a factor belongs to its own complex orbit closure inside the given bound.

For the complex top over a prescribed unrefined flag and prescribed input points, begin with any top lift from I2 and forget its refinements. The equality just proved puts all its input points on the specified orbits. Transitivity on flags and the action of the Levi now give the assertion. This argument separates the finite complex flag test from any count of signed branches.

## LA4. Lifting a linear coefficient by exterior powers

Work first on one ordinary linear factor without a cover. The primitive spaces of the self-adjoint matrix of A2 are $M_i$ of dimension $c_i-c_{i+1}$. Its compact-complex stabilizer has the retraction of [R2](stabilizer.md#r2-why-the-diagonal-subgroup-suffices), with diagonal product of the isometry groups of $M_i$. Use $R$ for the integral representation group with tensor product. The following fact supplies the needed surjection integrally.

**Isometry groups.** For the full orthogonal or symplectic group of a space $V$ over $\mathbf C$, every class is an integral polynomial in $[\bigwedge^a V]$. Here are elementary character details. Restriction to compact matrices detects equality by C2 and polar density. A compact orthogonal matrix is an orthogonal sum of real rotation planes and real lines of signs $1,-1$, by the unitary spectral theorem and conjugation. Pair equal real signs, reserving a single prescribed line in odd dimension and the pair $1,-1$ in determinant minus and even dimension. In compact symplectic type pair each unit eigenvector with its quaternionic mate at the reciprocal eigenvalue and repeat on the invariant complement. This gives the following lists with variable pairs $t_i,t_i^{-1}$.

* For symplectic and even orthogonal determinant plus there are just pairs. In odd orthogonal determinant plus add one $1$.
* In even orthogonal determinant minus reserve $1,-1$ and use one fewer pair. In odd orthogonal determinant minus reserve $-1$.

These lists test all compact conjugacy classes. Permuting the pairs or interchanging members is allowed in the full group, with a sign adjustment on a symplectic mate. A character on either list is an integral Laurent polynomial in the $t_i$. Indeed decompose into the monomial weights of the diagonal torus, by comparing Laurent coefficients in the representation law. A commuting fixed reflection acts on each weight by an involution and thus has integral trace. Invariance under each inversion makes the polynomial a polynomial in $u_i=t_i+t_i^{-1}$ over $\mathbf Z$, by the recurrence for $t^j+t^{-j}$. Permutations give symmetry. Symmetric integral polynomials are integral polynomials in the elementary symmetric functions. Subtract the product of elementary functions having the given largest lexicographic monomial, with its coefficient, in each homogeneous degree. Its exponents are the successive differences of that decreasing monomial's exponents, and iteration terminates in the finite degree list.

On any one list the exterior characters generate this symmetric ring. Divide the exterior series by the known factors $1\pm z$ of the reserved lines, recursively on coefficients with constant term one. What remains is
$$
 \prod_{i=1}^r(1+u_i z+z^2)
    =\sum_{b=0}^{r} e_b(u) z^b(1+z^2)^{r-b}.
$$
Successive coefficients through $r$ recover $e_b$ by integral subtraction. This proves the symplectic assertion. In the orthogonal case first match the character on determinant plus by such a polynomial. On determinant minus the difference has **even Laurent coefficients**. Use the same moving pairs there with the reserved lines all positive for the identity test. This is a subtorus of determinant plus. The difference has virtual multiplicity zero on every weight of this torus. The trace of the reflection on such a virtual weight is even, since the trace and dimension of any involution agree modulo two. Thus half the difference on determinant minus is itself a symmetric integral Laurent polynomial invariant under inversions. Express it by the same exterior procedure on that list and multiply by $1-\det$. This corrects the difference on both components, and $\det=\bigwedge^{\dim V}V$. The trivial group in dimension zero has only the unit class and needs no correction. Dimensions one and two permit the empty list of moving pairs.

**Column blocks.** On the compact groups of the column factors take restrictions of finite-dimensional polynomial representations of $\mathrm{GL}_{c_j}(\mathbf C)$, realized on the actual real or quaternionic linear groups. The complex defining module is available also for the quaternionic group by its matrix embedding. Induce along the linear flag of sizes $c_j$. Formula [(7) and AI4](type-induction.md#ai4-one-path-and-its-diagonal-action) give its top class by restriction to the primitive groups. On the defining module of column $j$ that restriction is
$$
          W_j=\bigoplus_{i\ge j} M_i .
          \tag{2}
$$
Indeed the length-$i$ row has one primary vector from exactly the first $i$ blocks. The constant factors in the primary forms do not change the action. Given the exterior classes of $W_j$ and $W_{j+1}$, the identity
$$
 \sum_{a\ge0}[\bigwedge^a W_j]z^a
   =\left(\sum_{a\ge0}[\bigwedge^a M_j]z^a\right)
       \left(\sum_{a\ge0}[\bigwedge^a W_{j+1}]z^a\right)
$$
recovers all exterior classes of $M_j$ integrally, coefficient by coefficient. The isometry group calculation proves the required generation. Finite-dimensional classes on a product of reductive factors are sums of external products. Decompose on one compact form and let the commuting group act on each multiplicity space, then use density. The unipotent kernels may first be removed by R2. This also proves generation with commuting residual coefficients.

In type $M$ use the product description in [W3](witness.md#w3-induction-on-an-algebraic-module-without-a-globalization) on every linear block and the residual factor. On a genuine block tensor off the one-dimensional character $w$, $w^2=\det$ on the compact orthogonal group and $w^2=\operatorname{sgn}\det$ on the real linear group. It has zero Lie derivative and trivializes the deck action after untwisting. An even regular coefficient descends since the coordinate ring in $w$ has basis $1,w$ over the matrix ring. Compute as above and restore $w$ on every column factor. Their product is the original sheet under the compact block map. The common deck kernels now act trivially. No division by the degree of the cover occurs.

**The symbol group.** For the bound on this linear factor, two virtual equivariant symbols giving the same top class differ in [the group of S1](specialization.md#s1-what-a-class-remembers) by a class represented on the strict boundary. To see this, filter by powers of the reduced ideal and split the resulting restrictions on the open orbit into simple bundle factors by finite composition series of the fibres. Use [B3](cycles.md) to pass between fibres and bundles and the principal-open pullback of S1 to lift the filtrations. Equal classes give equal simple multiplicities by intersection refinement. For each matched pair pull back the graph of an isomorphism on the orbit. Both projections have kernels and cokernels supported off that orbit, proving the assertion by subtraction. The argument works on a union of open orbits as well, peeling one at a time. Thus any linear symbol may be replaced modulo the boundary by a virtual sum of symbols of the actual induced modules just constructed. Only the column **inputs** to that induction are finite dimensional. Their symbols are their compact classes at zero by the constant good filtration.

## LA5. The full Levi symbol and its specialization

Use the refined positive definite orthogonal splitting of the real isotropic flag as in C1, with successive blocks $E_h$, residual space $V'$ and the opposite blocks $LE_h$ in reverse order. Let $A$ act by $\alpha_h,0,-\alpha_h$ on these pieces. Adapted orthonormal frames prove compact transitivity as in C1 and the nonnegative part for $\operatorname{ad} A$ is the parabolic. Let $Z_h$ denote a symbol on $E_h$ in the ordinary trace convention of A1. The trace-dual inclusion $\iota$ of the noncompact Levi has blocks
$$
 \iota(Z_1,\ldots,Z_l,y')=
  \left(\tfrac12 Z_1,\ldots,\tfrac12 Z_l,\ y',
       -\tfrac12 Z_l^{\,t},\ldots,-\tfrac12 Z_1^{\,t}\right)
 \tag{3}
$$
where transpose uses the $B$-duality of opposite blocks. Indeed a Levi Lie element has opposite component $-U_h^t$, so both blocks together contribute $\operatorname{tr}(Z_h U_h)$. Since $Z_h$ is self-adjoint for $B(L-,-)$, (3) anticommutes with $L$. This factor of two disappears if the linear pairing is itself taken to be twice trace. Nonzero rescaling does not change a homogeneous symbol class at the transported point by the degree map of R3.

Use the normalized jets of W3 with the actual full Levi action and the varying twist
$$
            \prod_h |\det_{\mathbf C}(g_h)|^{2z\alpha_h}.
$$
Its derivative in the exponent is $\operatorname{tr}(A\,\cdot\,)$ by the same two-block calculation. Take a joint good filtration generated using all Levi Lie directions. Compact multiplicities are finite, and the compact actions, including the sheets, are locally algebraic. The proofs of [C3–C4](compact.md#c3-compact-finite-normalized-sections) now give finite free compact isotypes over the two parameters. With $s=tz$, the symbol action on
$$
 \mathcal P^\times(N)=(\mathbf C[K]\otimes N)^H[s,s^{-1}],
 \qquad N=\operatorname{gr}X,
$$
uses the matrix
$$
             x=\operatorname{Ad}(k)\big(sA+\iota(y)\big).
             \tag{4}
$$
Indeed in the splitting into compact, Levi and radical terms only the twist and Levi symbols survive, and (3) is orthogonal to the compact and radical terms. The Lie argument applies to pair modules by W3. For smooth realizations compact restriction and the same differentiation give precisely the ordinary sections. Exactness on either compact-finite construction follows by averaging over $H$.

Here are the checks for applying [C5–C7](compact.md#c5-finiteness-away-from-zero).

* On a reduced support use a polynomial $p(T)$ congruent to $\beta$ modulo $(T-\beta)^m$ for $\beta=0,\pm\alpha_h$ and $m\ge\max(1,\dim V)$, obtained by the Euclidean algorithm. Its odd part works as well. Then $p(x/s)=\operatorname{Ad}(k)A$. This recovers the base and subtracting its multiple by $s$ recovers the transported symbol. The base is closed by the square-free annihilating polynomial and the traces of its projectors. Indeed the paired spaces in the skew slice are in perfect duality and exchanged by $L$. The same choice of isometric bases as in C5 transports all these spaces at once. The centralizer equations on matrices over a ring force block diagonality by the distinct scalars, hence give exactly $H$, including its sheet.
* The invariants, finite generation and fibre calculations of C5 apply with $\iota$ in place of the middle inclusion. In the substitution step use the linear inverse of $\iota$ on its image, extended linearly off it. Filter by powers of the radical of the input annihilator in the commutative symbol ring and use exact averaging on those sequences. This proves finiteness and the transported support also for thickenings. For an arbitrary finite equivariant $N$ on the input bound the same argument works. By LA3 the special support is contained in the target bound, and misses its top for symbols supported on the strict input boundary.
* C6 uses finite compact multiplicities of the actual induction, the compact lattice and finite length of its auxiliary quotient. All are available here. For a compact test $T$ the multiplicity is computed by $\operatorname{Hom}_H(T,X)$. On the auxiliary quotient the target is exactly one of C1, so the criterion of C6 applies unchanged. Consequently the actual pair induction is finite length, also at $z=0$. C7 and [S2–S4](specialization.md#s2-specialization-in-one-parameter) give
  $$
       [\operatorname{gr}\operatorname{Ind} X]
           = \partial_s[\mathcal P^\times(\operatorname{gr}X)] .
       \tag{5}
  $$

The right side defines an additive map on the **whole** equivariant symbol group for the input bound. For a general $N$ use (4), averaging and S2 alone. The central support assertion follows from closure in S2 and LA3. The equality in (5) can be read on this smaller support by S1, including when there are several signed orbits over one complex shape. Thus top coefficients of (5) factor through the joint input coefficients by the graph argument in LA4. The annihilator bound follows by [P7](annihilator.md#p7-passage-to-a-full-pair-and-to-extensions).

## LA6. Reduction to actual finite-dimensional column inputs

First reduce a finite-length joint Levi module to external products. Pull back to the product before any common central quotient. A simple factor $X_1$ has a definite deck sign on each cover. For the first linear factor take a nonzero vector in an isotype of the product of the remaining compact groups. Its first-factor pair span is finitely generated, since the first compact span of this vector is finite. It stays in the chosen isotype of the other factors and has finite first compact multiplicities by joint admissibility. Thus it has finite length by [A3](linear.md), untwisting a linear sheet as in LA4. Choose a simple first-factor submodule $U$. Its endomorphisms are scalar. Restrict to a nonzero finite isotype, choose an eigenvalue and use the invariant kernel. There is an evaluation map
$$
       U\otimes\operatorname{Hom}_{1}(U,X_1)\longrightarrow X_1
$$
where the subscript denotes first-factor pair maps. A map is determined by its restriction to a finite compact generating space of $U$, so the other compact action on it is locally finite. The image is a nonzero joint submodule and therefore all of $X_1$. Evaluation is injective. For a finite independent list of maps, any nonzero kernel on copies of $U$ contains a simple submodule. One projection identifies that submodule with $U$, and all its projections are scalar maps, giving a forbidden linear dependence. The Hom space is then simple on the remaining factors by tensoring submodules. It is admissible by testing a fixed nonzero first compact type and is finitely generated by the pair span of any nonzero vector. Iterate on the remaining factors. The common central relations impose just the matching signs. A composition series, exact induction and [B4–B6](cycles.md) now give the reduction. There is no forgetting of the compact action in this argument.

On external products the product filtration has symbol the tensor of the symbols by choosing vector-space complements of the filtration steps. Tensoring with a fixed symbol on another factor is exact over $\mathbf C$. A boundary term stays on the joint boundary, and the joint top fibre is the external product by successive ideal filtrations. Replace each linear symbol by the virtual sum of LA4. Equality modulo boundary can be passed through (5), so **only actual normalized linear inductions from finite-dimensional column modules remain to be evaluated**. This also proves independence of lifts. One may choose a different expansion with the same joint class, since the difference on the open union vanishes and hence its induced top vanishes.

We verify transitivity on pair modules. Suppose the direct parabolic $Q$ refines $P$ by a parabolic of its Levi, with compact groups $K\supset H\supset H_1$. In the right-covariant, left-translation convention of C3, the maps on compact sections are
$$
         f\longmapsto F,\qquad F(k)(u)=f(ku),\quad u\in H,
         \qquad F\longmapsto [k\mapsto F(k)(1)].
$$
Both maps are regular by multiplication and evaluation. The $H_1$ covariance in $u$ and $H$ covariance in $k$ prove the two inverse identities. All coefficients lie in finite compact spans by regularity. For the Lie action split $Y_k=\operatorname{Ad}(k^{-1})Y=Z+U+N$ as in C4. At $ku$ the compact part $\operatorname{Ad}(u^{-1})Z$ differentiates $f(k\exp(tZ)u)$, the outer compact term. The radical part stays in the outer radical. Split $\operatorname{Ad}(u^{-1})U$ by the inner parabolic. Its compact term differentiates in $u$ and the remaining action is the inner inducing action. The outer half trace is invariant under $H$, vanishes on the inner compact and inner radical, and adds to the inner half trace by the determinant computation of [F2](blocks.md#f2-inducing-in-stages-on-the-actual-sections). Hence C4 gives identical derivatives. This proves transitivity on the given algebraic modules and agrees with F2 on smooth inputs. It applies on the product covers and descends by covariance.

We can now group stages in the other order, first adjoining the innermost column to the residual module, then the next. At each stage the currently used linear action is finite dimensional and its symbol is zero. Apply [I5](insertion.md#i5-lengths-and-checks) and (R). Any remaining external factors commute with these operations by exactness of tensoring over the field, or can be left aside until used. This proves LA1(3). On dimensions each step contributes the degree $1+e_j$ when its inverse test succeeds. Indeed (I') reads $W$ from length $q+2$, restores $W+(e,e)$ at $q>0$ and shifts back all longer rows, with length $q+1$ prescribed. Reapply (I') to check validity. No two residual signed inputs merge. Multiplying the degrees and taking the signed sum of the virtual input dimensions proves (LA).

## LA7. Determinant one and tests

For real special orthogonal groups use the actual compact and complex determinant-one subgroups, allowing the real group to be disconnected. Use a selected special residual closure in place of the full one. The following version also specifies the count when a full output or input splits.

**Orientations.** Over an odd length the complex orbit and the ordinary signed orbit stay single by [F4](blocks.md#f4-the-determinant-one-calculation). For positive very even shapes use the orientation of the maximal isotropic plane $F(x)$ of F4. At a very even output of one insertion the input has only even lengths. In fact an exception in orthogonal type has $q$ even and creates two odd lengths. At $e=0$ every existing odd length stays odd, including after any extension. Thus at this output $e=0$ and the unique flag is the entire prescribed bottom space of I3. On a selected length $2d$ the bottom position belongs to the flag, and the next $d-1$ positions lift the lower half of the shortened chain. On an unselected length the lower half is unchanged. Consequently
$$
       F(x)=\pi_E^{-1}F(\bar x)\ \subset E^\perp
$$
also at arbitrary insertion depth. This determines the lifted orientation, starting from the middle orientation or, for the first maximal plane above zero, from the chosen flag. The determinant-one graph charts and upper-block density argument of [F5](blocks.md#f5-support-on-the-selected-closure-and-the-individual-ranks) put the whole incidence in this special closure. Indeed over the fixed plane and prescribed middle one constructs the lifts on paired chains as in I2, then transports the plane, dual plane and middle together to the prescribed decomposition. On the affine upper blocks the top is thus nonempty open. Take closure there and over the middle orbit. Iterate on the refined flag of LA3. If the output has an odd length, the full complex bound already gives the special bound.

**Specialized sections.** For nonzero residual size, induce the residual input by the index-two extension and use the first restriction argument of F4. For zero size use the two compact cosets of F4. The argument works for pair modules by restriction and covariance of the jets, with the compact group meeting both cosets. This proves finite length of the chosen induction from the full-group result. In LA5 use the special compact column and its actual centralizer. When the compact base splits it is distinguished by the orientation of the sum of the positive eigenspaces, recovered by the projectors. This sum is maximal exactly when there is no residual space. With residual space present the compact residual reflection makes the base transitive already under the special subgroup. Thus the chosen base is closed and LA5 applies, using the known finite generation in C7. The case of the zero-dimensional full space uses identity induction. For $D^*$ the compact group and the real group already have determinant one, and F4 gives the special comparison directly.

**Branch test.** At a single scalar-column step take the surviving paths of I4 and D3 at the prescribed signed point. Keep a path precisely when its semisimple coordinate at $s=1$ belongs to the chosen compact-complex base of $A$. Use a transporter $k_i$ in that compact complexification and read the **actual** middle signed orbit there, including its orientation. A different choice changes the middle by the chosen compact Levi. Use its actual input coefficient, zero off the given bound. Replace $R$ in (R) by the determinant-one part of the diagonal stabilizer. Sum over its orbits on the retained paths. The retraction of R2 preserves determinant by its limit, so this computes the full class for the special group. To verify the test, the generic corrected path in R3 uses a Cayley element through the identity and the chain cocharacter, both of determinant one. Thus membership of the semisimple coordinate and the transported middle orbit are exactly the tests at one. The fibre decomposition over the generic field in [D4](signed.md#d4-why-a-surviving-graph-contributes-its-source-length-once) discards the other semisimple component and uses zero fibres for a missing middle orbit. The tangent projection uses the same Lie algebra, and the lattice, trace comparison and induction over the finite set in R3–R4 apply to the selected subset. This proves the special rule without dividing an unknown strong character by two. Iterate this rule after the linear replacement. LA2–LA4 are unchanged because the total determinant on each linear block and its dual is one. For the restricted bad-parity flags the rank version simplifies precisely as in F5.

**Checks.**

* For a zero symbol on a linear block of size $\kappa$ there is just one column $\kappa$. The restriction in (2) is the defining action on $M_1$. This gives (R) directly, and [D5](signed.md#d5-the-complete-formula) in the range of JAMS 9.5. For the linear representations in [F1](blocks.md#f1-input-and-conclusion) we may take their original one-dimensional inducing blocks and use F3, so at every step $1+e_j=1$.
* At $\mu=(2,1)$ the columns are $(2,1)$ and the primitive groups in real linear type are two copies of $\mathrm O_1$. The first primitive sign is the virtual difference $[W_1]-[W_2]$, of dimension $2-1=1$. A strict drop to $(1,1,1)$ allows every two-plane at the first stage. LA3 shows why a summand on that boundary cannot change the answer.
* For the full split orthogonal target of signature $(4,4)$ and zero residual size, use the real linear factor of size four with shape $(2,1,1)$ and columns $(3,1)$. A rank-one example is the linear induction from the two trivial blocks by AI4. Insert $1$ and then $3$. The first step gives columns $(2)$ and one split pair of one-chains. The second gives $(4,2,2)$, a split pair of three-chains and a split pair of one-chains. Both steps have $q=0$, $b=1$, $e=1$. Thus the full top coefficient is **four**. At the first step for the determinant-one group the two maximal lines have opposite orientations, so exactly one survives the chosen base test. At the second there is a residual reflection and both paths survive for this input. The special rank is two.
* Empty flags, the zero representation, an empty signed top and central signs with residual rank zero are covered by the identity, zero classes and the product rule on the covers.

For a port use `BMSZ.AC.Parabolic.strict_flag_iff_rank`, `flag_line_of_rank_drop` and `top_requires_exact_levi` for [#508](https://github.com/jiajunma/unipotentrepn/issues/508). For [#509](https://github.com/jiajunma/unipotentrepn/issues/509) take `exterior_coefficients`, `column_restriction_surjective` and `symbol_mod_boundary`. For [#511](https://github.com/jiajunma/unipotentrepn/issues/511) take `joint_specialization`, `induced_top_class` and `induced_top_rank`. The weak formula can use the integral lifting result once and apply dimensions. The determinant-one test uses the same paths and restricts the group of transporters.
