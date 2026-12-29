# The complex incidence and its local branches

[AC companion](README.md) · [#337](https://github.com/jiajunma/unipotentrepn/issues/337) · [#284](https://github.com/jiajunma/unipotentrepn/issues/284) · [JAMS (9.33)–(9.35)](https://doi.org/10.1090/jams/1082) · [A06](../../../../papers/BMSZ_correction.tex#L60)

All spaces and flags on this page are complex. Write $G$ for the **full** isometry group of $(V,B)$ and $G'$ for that of the middle space in [C1](compact.md#c1-the-actual-groups). The symmetry of $B$ is $\epsilon$. A flag means one isotropic $\kappa$-plane $E$ together with $E^\perp$. We write $E_0$ for the original fixed plane. The grading by $L$ will be imposed only after the complex branches are known. In particular the flags here have no reality or grading constraint.

## G1. A chain model and its intrinsic bottom spaces

For nilpotent $x$ skew for $B$ put
$$
 D_d=\ker x\cap x^{d-1}V,\quad c_d=\dim D_d,\quad
 m_d=c_d-c_{d+1},\quad r_j=\operatorname{rank}x^j=\sum_{d>j}c_d .
$$
Here $c_d$ is a column height and $m_d$ is a row count. Indeed the difference $\operatorname{rank}x^{d-1}-\operatorname{rank}x^d$ is the dimension of $D_d$ by restriction of $x$. Use the orthogonal sum of the following chain blocks, with $x=T$.
$$
 V_d=\mathbf C[T]/(T^d)\otimes M_d,\qquad
 B(T^i u,T^j v)=(-1)^i [i+j=d-1]\,\beta_d(u,v).
 \tag{G1}
$$
The form $\beta_d$ has symmetry $\epsilon(-1)^{d-1}$, and the bottoms $T^{d-1}M_d$ give $D_d/D_{d+1}$. In particular the rows of even length occur with even multiplicity for $\epsilon=+1$, and the rows of odd length do so for $\epsilon=-1$.

Here is a construction which also works with $Lx=-xL$. Take $d$ maximal. On $V/\ker x^{d-1}$ the form $B(u,x^{d-1}v)$ is well defined and perfect by skewness. Take lifts of a basis, respecting $L$ when present by splitting eigenspaces. Their chains are independent, by successively applying powers of $x$ starting at $d-1$. Their Gram matrix is zero past the anti-diagonal and invertible on it. Hence their span is nondegenerate. On this span let $B_0$ be (G1) using the anti-diagonal just obtained. Write $B(u,v)=B_0(Cu,v)$. The operator $C$ is self-adjoint for $B_0$, commutes with $x$ and with $L$ when present, and is the identity modulo terms increasing the chain index. The last assertion follows by pairing with the opposite anti-diagonal, or from the two triangular Gram matrices. The finite binomial polynomial for $C^{-1/2}$ changes the basis to (G1). Remove this summand and repeat on its invariant orthogonal complement. This proves existence and also classification by the row counts over the full isometry group, using ordinary congruence of nondegenerate forms. It includes the two connected pieces that can occur for an even orthogonal space. See also [the project classification](../../../CombUnipotent/Analysis/IntegralMarkOrbitClassify.lean).

## G2. The family before any rank cutoff

For a closed $G'$-stable set $Y$ of nilpotent middle matrices consider triples
$$
 (x,s,E),\qquad x\in\mathfrak g,\quad x|_E=s\,1,\quad
 \bar x\text{ on }E^\perp/E\ \in Y .
 \tag{G2}
$$
The last condition uses any isometry with the fixed middle space. Skewness gives stability of $E^\perp$ and scalar $-s$ on $V/E^\perp$. In a Witt decomposition for $E$ the matrix is upper triangular with diagonal $(s,\bar x,-s)$ and arbitrary strictly upper skew part. Thus over a chart of the isotropic Grassmannian the incidence is a product with $\mathbf A^1\times Y\times\mathfrak n$. To see the chart, use a dual isotropic complement and write a nearby plane as a graph $u\mapsto (u,Au,Cu)$. Isotropy fixes the symmetric part in the equation
$$
 B(Cu,v)+B(u,Cv)=-B(Au,Av).
$$
The remaining part is free. Extend the graph frame by the identity on the dual plane and send a middle vector $w$ to $w$ plus the unique dual-plane vector pairing with $u$ to cancel $B(w,Au)$. This gives a regular isometry on the chart, proving the product assertion. Dual isotropic complements exist by first lifting the dual basis and then subtracting half its Gram matrix. These constructions give transitivity under $G$ and realize the full middle group in the stabilizer.

Give the incidence the reduced structure. Its projection to $(x,s)$ has closed image $Z$. For an elementary proof, put the flags in projective space by the line of their top exterior power. A nonzero $\kappa$-vector represents a plane exactly when the kernel of wedging a vector with it has dimension at least $\kappa$. Indeed choose that many independent kernel vectors, extend to a basis and inspect the exterior coefficients. The criterion is closed by minors and gives the usual affine graph charts. Isotropy and (G2) are closed on these charts and hence on the whole product. On an affine base their equations may be represented by homogeneous polynomials in the projective variables. Homogenize each chart equation and multiply by the chart coordinate to vanish outside the chart. A fibre is empty precisely when the homogeneous ideal contains every monomial of some common degree, by the Nullstellensatz at the cone vertex. Surjectivity of the coefficient matrix in that degree persists on a principal open by a maximal minor. Thus the complement of the projection is open.

For $s\ne0$ the three diagonal spectra are disjoint. The generalized eigenspace decomposition, obtained by the coprime polynomials $T-s,T^N,T+s$ for $N\ge\dim V$, gives an orthogonal middle summand and a dual pair of opposite eigenspaces. The flag is recovered as $\ker(x-s)$, regularly on the constant-rank charts by minors. Thus projection is an isomorphism there onto
$$
 Z_{s\ne0}=\{(\operatorname{Ad}(g)(sa+y),s):g\in G,\ y\in Y,\ s\ne0\}.
$$
One may also recover the positive projector from $q=(x/s)^{m+1}$ in C5 by $(q^2+q)/2$. For fixed flag, middle and strictly upper term, varying $s$ shows that every central triple is in the closure of that open part. Hence $Z$ is its closure. Its central image as a set is exactly
$$
 G\cdot (Y+\mathfrak n).
$$
This proof makes no assertion that the scheme fibre of the image is reduced.

**The fixed-flag estimate.** Apply this construction to
$Y=\overline{G'\cdot\operatorname{Supp}\operatorname{gr} X}$. By [(C')](compact.md#c7-identifying-both-axes) every point of $\operatorname{Supp}\operatorname{gr} I$ belongs to the above image. In the fixed decomposition, the middle point in $Y$ may be replaced by the dense set $G'\cdot\operatorname{Supp}\operatorname{gr}X$ before taking closure. Indeed for fixed upper term and $g$ the substitution of the middle is regular. The factor $G'$ acts inside the fixed Levi and normalizes $\mathfrak n$. Thus
$$
 \operatorname{Supp}\operatorname{gr} I\ \subseteq\
 \overline{G\cdot\big((0,\operatorname{Supp}\operatorname{gr} X)+\mathfrak n\big)} .
 \tag{G3}
$$
The zero in this formula is the linear-factor symbol from [#241](https://github.com/jiajunma/unipotentrepn/issues/241). Using the original identification of $E_0$ and its middle, this is precisely [`SupportInclusion`](../../../CombUnipotent/LeviExtension/InducedBound.lean) for the joint filtration, and [`Weak.induction_inclusion`](../../../CombUnipotent/Analysis/IntegralCycleFamilyParabolicVariety.lean) for a scalar linear action. Changing the good filtration preserves the support by S4. For an identification $e$ only assumed to carry the smaller skew algebra into the middle skew algebra, $e y e^{-1}$ has the same Jordan dimensions as the isometric transport of $y$. The two are conjugate by the **full** middle group by G1. This is enough because that group acts inside the Levi. Compare [the moving flag calculation](../../../CombUnipotent/LeviExtension/MovingFlag.lean) and [the joint saturation](../../../CombUnipotent/LeviExtension/Saturation.lean). This checks the scope for [#284](https://github.com/jiajunma/unipotentrepn/issues/284) independently of the orbit and multiplicity computation.

## G3. The corrected complex table

For a shorter argument uniform in the insertion depth, [I2–I3](insertion.md#i2-complex-bounds-and-attainment) use a single power rank and the induced pairing on its bottom space. They prove G3, G4 and the vertical tangent step of G6 together. The following calculation uses only the small powers in the range of 9.5.

Now take $Y=\overline{\mathcal O'}$ with source columns $c'_j$, $u=c'_1$ and $r'_j=\sum_{d>j}c'_d$. Put $\delta=\kappa-u$. From here on assume $\kappa\ge c'_2$. At $s=0$ one has
$$
 r_1\le \min(r'_1+2\kappa,\dim V'+\kappa),\qquad
 r_2\le \min(r'_1+\kappa,\dim V'),\qquad
 r_{j+2}\le r'_j\quad(j\ge1).
$$
Indeed $xV\subset E^\perp$, $xE=0$ and $\operatorname{rank}(x|_{E^\perp})\le \kappa+r'_1$. Bound $r_1$ by adding the codimension of $E^\perp$ or using $E\subset\ker x$. Bound $r_2$ by restriction to $E^\perp$ or by factoring through the middle. More generally $x^{j+2}$ factors as $x$ into $E^\perp$, projection, $\bar x^j$, then $x$ out of the quotient. On $Y$ the middle ranks can only drop by the minors. Finally $r_1$ is even in orthogonal type and $r_2$ even in symplectic type, since the corresponding bilinear form $B(-,x^j-)$ is alternating.

Taking the indicated minima and lowering an odd bound when required gives the following simultaneous candidate maxima. For $j\ge4$ put $c_j=c'_{j-2}$. The first three columns are as follows. The choice of table depends on $\epsilon$, including in quaternionic type.

| Complex group | Condition | $(c_1,c_2,c_3)$ |
|---|---|---|
| Orthogonal $B,D,D^*$ | $\delta\ge0$ even | $(\kappa,\kappa,u)$ |
| Orthogonal $B,D,D^*$ | $\delta\ge0$ odd | $(\kappa+1,\kappa-1,u)$ |
| Orthogonal $B,D,D^*$ | $\delta<0$ | $(u,\kappa,\kappa)$ |
| Symplectic $C,M,C^*$ | $\delta\ge0$ | $(\kappa,\kappa,u)$ |
| Symplectic $C,M,C^*$ | $\delta<0$ even | $(u,\kappa,\kappa)$ |
| Symplectic $C,M,C^*$ | $\delta<0$ odd | $(u,\kappa+1,\kappa-1)$ |

For example in the last case $r'_1+\kappa=\dim V'+\delta$ is odd. The drop in $r_2$ adds one to $c_2=r_1-r_2$ and subtracts one from $c_3=r_2-r_3$. The first two columns of the second case come from lowering $r_1$ instead. In the last case $u-c'_2$ is even and at least $-\delta$, so it is at least $1-\delta$ and $c_3\ge c'_2$. The other column inequalities and the required even row multiplicities follow by subtraction. The zero source diagram is allowed. See the [project column calculation](../../../CombUnipotent/Orbit/Induction.lean).

## G4. Every flag over a top matrix

Take a matrix $x$ with the candidate columns. Such a matrix exists by G1. If a triple of G2 lies above it at zero, the equalities $r_{j+2}=r'_j$ for $j\ge1$ force **all** middle ranks to equal $r'_j$. Hence $\bar x$ lies in $\mathcal O'$. In particular a middle orbit on the boundary cannot reach the top.

Let $\pi:E^\perp\to E^\perp/E$ be projection. The inequalities
$$
 \operatorname{rank}x^3\le\operatorname{rank}(\pi x^2)
       \le\operatorname{rank}\bar x
$$
are now equalities. The map induced by $x$ is injective on $\operatorname{im}(\pi x^2)$. Consequently $D_3\subset E$, since $D_3=x^2V\cap\ker x$. As $E\subset\ker x$, G1 writes $E$ as the direct sum of these long bottoms and a subspace $E_{\mathrm{sh}}$ of $M_1\oplus T M_2$. The subscript $\mathrm{sh}$ on $E_{\mathrm{sh}}$ means short chains in this paragraph. The long blocks in the middle have lengths $d-2$ for $d\ge3$. Their ranks already exhaust $\operatorname{rank}\bar x=r_3$. Thus the middle action on the short summand is zero.

Identify $TM_2$ with $M_2$ and let $Q=E_{\mathrm{sh}}\cap TM_2$, $P_1=\mathrm{pr}_{M_1}E_{\mathrm{sh}}$. The condition on $P_1$ is isotropy for $\beta_1$. The condition for zero middle action on short blocks is
$$
 Q^{\perp_{\beta_2}}\subseteq Q.
$$
Indeed a top coefficient in $M_2$ of a vector perpendicular to $E_{\mathrm{sh}}$ must be perpendicular to $Q$. Conversely for such a coefficient the remaining equations against lifts of $P_1$ can be solved by an $M_1$ component because $\beta_1$ is perfect. Applying $x$ then gives exactly $TQ^{\perp_{\beta_2}}$. In the following table all dimensions and choices are forced. The word “ordinary” includes both complex symmetries when they agree in the given range.

| Case | $\dim M_1$ | $\dim M_2$ | $\dim E_{\mathrm{sh}}$ | $E_{\mathrm{sh}}$ |
|---|---:|---:|---:|---|
| $\delta\ge0$, ordinary | $0$ | $\delta$ | $\delta$ | all $TM_2$ |
| $\delta\ge0$ odd, orthogonal | $2$ | $\delta-1$ | $\delta$ | $TM_2$ plus an isotropic line in $M_1$ |
| $\delta<0$, ordinary | $-\delta$ | $0$ | $0$ | zero |
| $\delta<0$ odd, symplectic | $-\delta-1$ | $2$ | $1$ | $T$ times an isotropic line in $M_2$ |

In the second case $\dim P_1\le1$ forces all of $TM_2$ into $E_{\mathrm{sh}}$. In the last case $\dim Q\ge1$ forces $E_{\mathrm{sh}}=Q$. Thus there is no extra graph choice. Both exceptional multiplicity spaces carrying the choice have **symmetric** nondegenerate form in dimension two, so have exactly two isotropic lines over $\mathbf C$. In coordinates the equation is $uv=0$ in the projective line and the roots are simple.

Conversely every plane listed is isotropic, is killed by $x$ and gives the required middle. Indeed its long blocks give $r_{j+2}=r'_j$ for all positive $j$, its short blocks have zero middle action and the total middle dimension is $\dim V'$. This proves attainment of all the bounds. For every prescribed plane and every prescribed middle in $\mathcal O'$ the same ranks occur, by moving the plane and then applying the full middle isometry group. In the remaining affine space $\mathfrak n$ the maximal ranks are nonempty open conditions and therefore dense. It follows by taking closures over the middle and moving the flag that the central image is the closure of this full top orbit $\mathcal O$. This proves the definition (9.33) and the table without using a general orbit induction theorem. Compare [full-group induction](../../../CombUnipotent/Orbit/FullInduction.lean). In particular this argument also works when a connected orthogonal group would split the diagram.

Simple tests are $\mathcal O'=\{0\}$ on a zero-dimensional space and $\kappa=1$. In a symplectic plane the target is a two-chain with the unique flag $\ker x$. In an orthogonal plane $x=0$ with two isotropic lines. A symplectic middle plane with zero action and $\kappa=1$ instead gives target $(2,2)$ in row notation. Here $E$ is a line in the kernel of the square-zero matrix, and the middle vanishes precisely at the two isotropic lines of the symmetric $\beta_2$.

## G5. Elementary local algebra for the projection

We now prove the local assertions needed for **lengths**. Counting flags as points, by itself, is insufficient. All completions below are of local rings at named complex points. One can work with compatible systems of quotients by powers of their maximal ideals.

1. A closed projective incidence with a finite fibre of points is finite over an open neighbourhood of that base point. Choose a homogeneous linear coordinate $h$ nonzero on every one of the finitely many points. In G2's surjectivity test include $h$ among the equations. It persists on an open neighbourhood, so the incidence is entirely in the chart $h=1$. Every monomial of a common degree is a sum of incidence equations and $h$ times polynomials of the preceding degree. In that chart all sufficiently high monomials reduce to lower degree, proving module finiteness.
2. Completion is exact on finite modules here. For $F\subset M$ finite over a Noetherian ring and an ideal $\mathfrak m$, the graded module $\bigoplus (\mathfrak m^jM\cap F)t^j$ is a submodule of the finite Rees module of $M$ over the algebra generated by the finitely many $\mathfrak m t$ generators. It has finitely many homogeneous generators. If their degrees are at most $b$, then $\mathfrak m^jM\cap F\subseteq\mathfrak m^{j-b}F$ for $j\ge b$. The two filtrations on $F$ are cofinal, giving the kernel assertion. A compatible sequence in the quotient lifts successively by correcting an arbitrary next lift by a representative in $F$. This proves surjectivity. A finite presentation now identifies completed modules with scalar extension to the completed ring. The power series rings here are Noetherian. For an ideal take lowest homogeneous terms, lift a finite homogeneous generating set of their ideal in the polynomial ring and reduce successive lowest degrees. The resulting coefficients of each of the finitely many lifts converge degree by degree, so these lifts generate the ideal.
3. A finite algebra over the local base completes to the product of its local completions over the point. Modulo the maximal ideal it is a finite-dimensional commutative algebra. The radical there is nilpotent by finite generation of the nilradical and the fact that all primes are maximal. Hence the extended base ideal and the intersection of the finitely many maximal ideals give cofinal powers. Apply the Chinese remainder theorem to the powers of these comaximal ideals. Because $Z$ is the reduced image, its local ring injects into the finite algebra of the incidence after the shrinking in step 1. Completion retains injectivity by step 2. Its cokernel is killed by a power of $s$, since the finite map is an isomorphism for $s\ne0$ and the cokernel is finite.
4. A map of complete local complex algebras with the same residue field which is surjective on cotangents is surjective when the rings are the completions here. Successively lift homogeneous polynomials of degrees $1,2,\ldots$ in representatives of a spanning family of the maximal ideal modulo its square. In particular a substitution of formal series with invertible linear part has an inverse, found one degree at a time. A local ring map from the formal power series ring whose cotangent map is surjective and which has a composite with invertible linear part back to that power series ring is an isomorphism.

For an affine algebra and a complex point, the completion is represented by the power series ring in translated ambient coordinates modulo the extended equations. This follows by step 2 from a polynomial presentation, since polynomials modulo successive powers of the coordinate ideal are truncated series. First-order tangent computations therefore amount to maps into $\mathbf C[e]/(e^2)$. The letter $e$ in G6 denotes this square-zero parameter.

## G6. The parameter has order one on each branch

The incidence calculation at each flag is proved in [#433](https://github.com/jiajunma/unipotentrepn/issues/433). The Lean proof uses the [full vanishing ideal](../../../CombUnipotent/Orbit/Eigenflag/ChartSeparation.lean) in a graph chart and the [regular family](../../../CombUnipotent/Orbit/Eigenflag/FamilyIncidence.lean) obtained by a Cayley transform. It gives [the completed local ring](../../../CombUnipotent/Orbit/Eigenflag/CompletedIncidence.lean) with its projected coordinates and [the scalar class of order one](../../../CombUnipotent/Orbit/Eigenflag/CompletedParameter.lean). G5 and G7 identify the completed image with the union of these graphs.

Fix $(x,0)$ over the top stratum. Let $T_x=[\mathfrak g,x]$ and take any linear projection $p:\mathfrak g\to T_x$ that is the identity on $T_x$. Put $w=p(X-x)$ for the moving matrix $X$. For each flag $E_i$ of G4 we claim that $(w,s)$ are formal coordinates on the incidence at $(x,0,E_i)$.

**The orbit directions.** At $s=0$ any first-order deformation $X=x+eA$ in the incidence has the same ranks as $x$ in the following precise sense. All upper minors of every $X^j$ vanish and a maximal minor is a unit. The chart product in G2 is reduced modulo $s$ and the upper equations hold on all its points by G3, hence in its coordinate ring. Row and column elimination at a unit minor splits off an identity block with zero remaining block. Thus each kernel lifts its reduction surjectively. Lift each generating vector of a $d$-chain to $\ker X^d$. Its powers give a basis lifting the old one. The resulting intertwiner $g=1+eD$ need not preserve $B$, but $g^*g$ commutes with $x$ since both operators are skew. Here $*$ is the bilinear adjoint. Replacing $g$ by $g(g^*g)^{-1/2}$ gives a skew infinitesimal change of basis, by the square-zero binomial formula. This shows $A\in T_x$. Conversely all these directions occur by conjugating both $x$ and the plane. The identical proof applies on the reduced orbit itself. It proves that the completed orbit has coordinates $w$ by G5.4, using Cayley conjugation from a complement of $\mathfrak g_x$ in $\mathfrak g$ for the inverse test.

**No infinitesimal motion of the flag at fixed $x$.** It suffices to work at $s=0$ and fix $X=x$ after the preceding conjugation. The middle matrix still has a split image of rank $r'_1$, by upper minors and a unit minor. The composite
$$
 V\xrightarrow{\pi x^2}\operatorname{im}\bar x\xrightarrow{x} V
$$
has a unit minor of this rank since it is $x^3$. Its second arrow is injective, by splitting or reducing a left inverse at the minor. Thus the constant space $D_3$ remains in the moving plane over the dual numbers. Divide out this direct summand. The middle on the short blocks stays zero because the long blocks already give a unit minor of rank $r'_1$ and all larger minors vanish. The same argument works for rank zero with the empty minor.

In the ordinary cases the short plane is either zero or the entire short kernel. In the second row of G4 it is a graph from $TM_2\oplus P_1$ to the opposite isotropic line in $M_1$. Pairing its $TM_2$ lifts with the lifted generator of $P_1$ kills their graph coefficients. Pairing the latter generator with itself kills its coefficient since $2$ is a unit. In the last row write the lifted line as spanned by $Tq+v$ with $v\in M_1$ and $q$ primitive in the free plane $M_2$. Every top vector perpendicular to $q$ gives a vector in $E^\perp$. Its $x$-image lies in the lifted line because the short middle action is zero. Such images include a primitive pure bottom vector, so $v=0$ and $q^\perp$ is its own line. The simple equation $uv=0$ in the line chart admits no first-order change there. This exhausts the cases.

**The remaining direction.** For a fixed flag choose any Witt splitting extending it and let $a_i$ be $(1,0,-1)$ in that splitting. The line $x+s a_i$ with fixed flag lies in the incidence. Together with Cayley conjugation on a complement to $\mathfrak g_x$ it gives a map from $\dim T_x+1$ formal variables to the incidence. Its composite with $(w,s)$ has invertible linear part, since the commutator identifies that complement with $T_x$ and $s$ is unchanged. The earlier tangent computations show that the kernel of $(dw,ds)$ on the tangent space is zero. The coordinates are therefore an isomorphism by G5.4. In particular the parameter is $s$ itself on every branch. No root of $s$ is needed to separate the flags.

## G7. The union of graphs

Write $\widehat Z$ for the completion of the coordinate ring of $Z$ at $(x,0)$. By G5 and G6 there is an inclusion, an isomorphism on inverting $s$,
$$
 \widehat Z\ \hookrightarrow\
 \prod_{i:E_i\text{ in G4}}\mathbf C[[w,s]] .
$$
The individual maps are surjective since $w,s$ are ambient functions. Each graph has the same specialization, the completed top orbit in its coordinates. The kernels of these surjections are the distinct minimal primes. Their intersection is zero, and the factors are disjoint after inverting $s$. This description also proves finiteness of the completed image over $\mathbf C[[w,s]]$ by Noetherianity. It allows the graphs to meet along $s=0$. Passing to a linear fixed locus may introduce further torsion there. The calculation must first separate the graphs over $s\ne0$, then specialize a lattice without $s$-torsion as in [S2](specialization.md#s2-specialization-in-one-parameter).

Here is a way to check the assertion about the common restriction. In $Z$ impose $s=0$ and take the reduced locus $Y$. Every power rank on $Y$ is at most the corresponding power rank of $x$, by G3 and attainment. The minors therefore put the matrix velocity at $x$ in the orbit directions by the commutator criterion of G6. The chosen retraction is the identity on these directions. Consequently the orbit coordinates separate the dual-number points of $Y$ at $x$.

Restrict each graph to $s=0$ in its own series ring. The target $\mathbf C[[w]]$ is reduced, so each map from the ordinary image ring factors through $\mathbf C[Y]$ by the Nullstellensatz. These maps agree on the coordinates $w$. Write $I$ for the point ideal of $Y$ and $J$ for the variable ideal of the target. Since $I$ is generated modulo $I^2$ by the coordinates, agreement modulo $J^n$ improves to agreement modulo $J^{n+1}$ by subtracting the constant term and expanding products. Separatedness gives equality on $\mathbf C[Y]$ and density gives equality on $\widehat Z$. This argument leaves room for nonreduced structure in $\widehat Z/(s)$.

### The common prime and the full length

Put $A=\widehat Z$, $D=\mathbf C[[w,t]]$ and write $v:A\hookrightarrow D^I$ for the family above. The given scalar $s$ maps to the diagonal element $t$. The [common restriction](../../../CombUnipotent/Orbit/Eigenflag/BranchesSpecialize.lean) makes $\mathfrak p=v_i^{-1}((t))$ independent of $i$. This is a prime containing $s$. To prove equality with $\sqrt{(s)}$, take the uniform bound $t^nD^I\subset v(A)$. If $a\in\mathfrak p$, write $v(a)=ty$ and choose $b\in A$ with $v(b)=t^ny^{n+1}$. Then $a^{n+1}=sb$ by injectivity. The common section gives the inverse to the induced [isomorphism](../../../CombUnipotent/Orbit/Eigenflag/LocalReducedFibre.lean) $A/\mathfrak p\simeq D/(t)$.

For the [length](../../../CombUnipotent/Orbit/Eigenflag/LocalSpecialLength.lean), retain the entire quotient by $(s)$. View $D^I$ as an $A$-module through $v$. The map $g:D^I\to A$ defined by $vg(y)=t^{n+1}y$ exists and is unique. It is linear, and $gv$ is multiplication by $s^{n+1}$. Both maps are injective. If $c(f)$ denotes the length of the cokernel at $\mathfrak p$, the exact sequence of cokernels for two injections gives $c(gv)=c(v)+c(g)=c(vg)$. Applying the same formula to powers gives
$$
 (n+1)\ell_{\mathfrak p}(A/sA)
  = (n+1)\ell_{\mathfrak p}(D^I/tD^I).
$$
One may cancel the positive finite factor even for extended lengths. The common identification of the reductions identifies the module on the right with $(A/\mathfrak p)^I$ before localization. Hence the length on the left, after cancellation, is $|I|$. This [lattice comparison](../../../CombUnipotent/Orbit/Eigenflag/LatticeLength.lean) allows intersections of the graphs at $s=0$.

### The empty column

If $\kappa=0$ and $\kappa\ge c'_2$, every middle column after the first vanishes. The plane has dimension zero, so the two end terms of the rank loss formula vanish. The middle bound in degree one forces the matrix to be zero. Conversely the central flag works at every value of the scalar. Restriction to the scalar line identifies the ordinary image ring with $\mathbf C[t]$ and the point ideal with $(t)$. Indeed the given scalar maps to $t$ and the kernel consists of all polynomials vanishing on the image. The [completed ring](../../../CombUnipotent/Orbit/Eigenflag/EmptyCompletion.lean) is $\mathbf C[[t]]$. It has one branch and the scalar has order one. In symplectic type the first column is even by the parity rule, so neither exceptional case occurs. This includes $V=0$.

### Verification status for G1–G7

The [special image](../../../CombUnipotent/Orbit/Eigenflag/SpecialImage.lean) and [maximal power ranks](../../../CombUnipotent/Orbit/Eigenflag/CentralMaximum.lean) are checked at arbitrary insertion depth. For $\kappa\ge c'_2$, the [uniform theorem](../../../CombUnipotent/Orbit/Eigenflag/TopSpecialization.lean) identifies the number of admissible planes, the number of minimal primes of the completed image and the generic length of its full special fibre. The common value is two for a positive odd orthogonal excess or a positive odd symplectic deficit, and one in every other case. The coordinate ring is the quotient by all polynomials vanishing on the complex image, using the full isometry group. The [symmetric locus](signed.md#d2-which-complex-graphs-can-contribute) and the [module support comparison](https://github.com/jiajunma/unipotentrepn/issues/284) have separate obligations.

The proof index below points to the checked modules. Each batch has a source revision in the [verification ledger](../VERIFICATION.md) and per-declaration evidence in [replays.tsv](../replays.tsv).

| Batch | Checked step |
|---|---|
| [R198](https://github.com/jiajunma/unipotentrepn/commit/228c14df)–[R199](https://github.com/jiajunma/unipotentrepn/commit/dbe10ce5) | Proves [G4 at the ordinary points](../../../CombUnipotent/Orbit/Eigenflag/Ordinary.lean) and the exclusion of the entire middle boundary. [#352](https://github.com/jiajunma/unipotentrepn/issues/352) is complete in R198–R199. [The count over (9.33)](../../../CombUnipotent/Orbit/Eigenflag/InducedFibre.lean) gives exactly two flags in either exceptional case and one elsewhere. |
| [R202](https://github.com/jiajunma/unipotentrepn/commit/30ac4fe9) | Proves [the vertical tangent calculation in G6](../../../CombUnipotent/Orbit/Eigenflag/InfinitesimalFlag.lean) directly from the dual-number minors ([#367](https://github.com/jiajunma/unipotentrepn/issues/367)). |
| [R203](https://github.com/jiajunma/unipotentrepn/commit/0a79c1ef) | Proves the [orbit tangent criterion](../../../CombUnipotent/Orbit/Eigenflag/OrbitVelocity.lean) directly from the minors of the powers ([#369](https://github.com/jiajunma/unipotentrepn/issues/369)). |
| [R204](https://github.com/jiajunma/unipotentrepn/commit/2fca09f2) | Proves the [ambient rank equations](../../../CombUnipotent/Orbit/Eigenflag/AmbientMinors.lean) without assuming reducedness of the incidence. A projection minus its adjoint lifts the scalar parameter ([#373](https://github.com/jiajunma/unipotentrepn/issues/373)). |
| [R205](https://github.com/jiajunma/unipotentrepn/commit/2bbd972a) | Proves the [differential is an isomorphism](../../../CombUnipotent/Orbit/Eigenflag/LieCoordinates.lean) for every projection on the Lie algebra. |
| [R208](https://github.com/jiajunma/unipotentrepn/commit/de699bd3) | Proves the [formal coordinate test](../../../CombUnipotent/Orbit/Eigenflag/FormalCoordinates.lean) of G5.4 and the [power series case](../../../CombUnipotent/Orbit/Eigenflag/SeriesCoordinates.lean) ([#395](https://github.com/jiajunma/unipotentrepn/issues/395)). |
| [R209](https://github.com/jiajunma/unipotentrepn/commit/3b1a0313) | Proves the [formal graph test for polynomial equations](../../../CombUnipotent/Orbit/Eigenflag/PolynomialChart.lean). |
| [R210](https://github.com/jiajunma/unipotentrepn/commit/3a9d6a20) | Proves the [polynomial completion comparison](../../../CombUnipotent/Orbit/Eigenflag/PolynomialCompletion.lean) and the [coordinate test on the completed ring](../../../CombUnipotent/Orbit/Eigenflag/CompletedEquation.lean) with all coordinate classes prescribed ([#401](https://github.com/jiajunma/unipotentrepn/issues/401)). |
| [R211](https://github.com/jiajunma/unipotentrepn/commit/f0793b5f) | Realizes the actual [incidence equations](../../../CombUnipotent/Orbit/Eigenflag/GraphIncidence.lean) and [rank tests](../../../CombUnipotent/Orbit/Eigenflag/ScalarMinors.lean) using the graph chart. |
| [R212](https://github.com/jiajunma/unipotentrepn/commit/e8c338d9) | Proves the [dual polynomial calculus](../../../CombUnipotent/Orbit/Eigenflag/VectorValue.lean). |
| [R213](https://github.com/jiajunma/unipotentrepn/commit/748f0070) | Deduces [all tangent equations](../../../CombUnipotent/Orbit/Eigenflag/ChartTangent.lean) for the full vanishing ideal and proves [separation](../../../CombUnipotent/Orbit/Eigenflag/ChartSeparation.lean) by the projected coordinates ([#414](https://github.com/jiajunma/unipotentrepn/issues/414)). |
| [R214](https://github.com/jiajunma/unipotentrepn/commit/742a84b8) | Proves [regular expansion](../../../CombUnipotent/Orbit/Eigenflag/RegularExpansion.lean) and the [regular family criterion](../../../CombUnipotent/Orbit/Eigenflag/RegularChart.lean) ([#420](https://github.com/jiajunma/unipotentrepn/issues/420)). |
| [R215](https://github.com/jiajunma/unipotentrepn/commit/758bc950) | Proves the [inverse variation](../../../CombUnipotent/Orbit/Eigenflag/InverseVariation.lean) at every unit ([#429](https://github.com/jiajunma/unipotentrepn/issues/429)). |
| [R216](https://github.com/jiajunma/unipotentrepn/commit/52c7bc48) | Constructs the [isometric family](../../../CombUnipotent/Orbit/Eigenflag/CayleyConjugation.lean) and computes its [projected first variation](../../../CombUnipotent/Orbit/Eigenflag/ProjectedFamily.lean). |
| [R217](https://github.com/jiajunma/unipotentrepn/commit/f147e74d) | Proves the [completed incidence theorem](../../../CombUnipotent/Orbit/Eigenflag/CompletedIncidence.lean) and [scalar order one](../../../CombUnipotent/Orbit/Eigenflag/CompletedParameter.lean) at each top flag ([#433](https://github.com/jiajunma/unipotentrepn/issues/433)). |
| [R218](https://github.com/jiajunma/unipotentrepn/commit/b3e24edb) | Proves [splitting over a finite fibre](../../../CombUnipotent/Orbit/Eigenflag/FiniteFibreCompletion.lean) from the actual points ([#441](https://github.com/jiajunma/unipotentrepn/issues/441)). |
| [R219](https://github.com/jiajunma/unipotentrepn/commit/bc2dfe4f) | Proves [the completed image inclusion](../../../CombUnipotent/Orbit/Eigenflag/CompletedImage.lean) and scalar power bound for finite inclusions that become surjective off the parameter zero locus ([#443](https://github.com/jiajunma/unipotentrepn/issues/443)). |
| [R220](https://github.com/jiajunma/unipotentrepn/commit/6ec346d9) | Proves [the graph calculation](../../../CombUnipotent/Orbit/Eigenflag/GraphsOfFinite.lean) with common coordinates on each branch ([#448](https://github.com/jiajunma/unipotentrepn/issues/448)). |
| [R221](https://github.com/jiajunma/unipotentrepn/commit/0f6bb384) | Proves [the projective chart criterion](../../../CombUnipotent/Orbit/Eigenflag/FiniteProjectiveChart.lean) by homogeneous reduction and Nakayama ([#455](https://github.com/jiajunma/unipotentrepn/issues/455)). |
| [R222](https://github.com/jiajunma/unipotentrepn/commit/2e225a87) | Proves [closedness of the image](../../../CombUnipotent/Orbit/Eigenflag/ProjectiveImage.lean) and [finiteness from geometric avoidance](../../../CombUnipotent/Orbit/Eigenflag/FiniteConeChart.lean) for a projectivized closed cone ([#465](https://github.com/jiajunma/unipotentrepn/issues/465)). |
| [R223](https://github.com/jiajunma/unipotentrepn/commit/01b0ab5b) | Proves [Plücker reconstruction](../../../CombUnipotent/Orbit/Eigenflag/PluckerReconstruction.lean) and the bracket criterion for each plane ([#470](https://github.com/jiajunma/unipotentrepn/issues/470)). |
| [R224](https://github.com/jiajunma/unipotentrepn/commit/3f4a2d51) | Proves [closedness on the graph chart](../../../CombUnipotent/Orbit/Eigenflag/ChartClosed.lean) and [regular specialization](../../../CombUnipotent/Orbit/Eigenflag/ChartSpecialization.lean) of the moving plane ([#475](https://github.com/jiajunma/unipotentrepn/issues/475)). |
| [R225](https://github.com/jiajunma/unipotentrepn/commit/93bfd638) | Proves [closedness of the actual image](../../../CombUnipotent/Orbit/Eigenflag/IncidenceImage.lean) for every scalar ([#476](https://github.com/jiajunma/unipotentrepn/issues/476)). |
| [R226](https://github.com/jiajunma/unipotentrepn/commit/6cca9c8e) | Identifies the [central fibre](../../../CombUnipotent/Orbit/Eigenflag/SpecialImage.lean) and [Jordan rank maxima](../../../CombUnipotent/Orbit/Eigenflag/CentralMaximum.lean) at every insertion depth ([#485](https://github.com/jiajunma/unipotentrepn/issues/485)). |
| [R227](https://github.com/jiajunma/unipotentrepn/commit/eef354ed) | Supplies the [common finite affine chart](../../../CombUnipotent/Orbit/Eigenflag/FiniteTopChart.lean) at the central matrix ([#489](https://github.com/jiajunma/unipotentrepn/issues/489)). |
| [R228](https://github.com/jiajunma/unipotentrepn/commit/322f9ca8) | Gives [polynomial recovery](../../../CombUnipotent/Orbit/Eigenflag/RecoverSliceCoordinates.lean) on principal neighbourhoods away from zero ([#505](https://github.com/jiajunma/unipotentrepn/issues/505)). |
| [R229](https://github.com/jiajunma/unipotentrepn/commit/aaee5d23) | Proves [surjectivity on the punctured open](../../../CombUnipotent/Orbit/Eigenflag/SliceAway.lean) by clearing denominators ([#507](https://github.com/jiajunma/unipotentrepn/issues/507)). |
| [R230](https://github.com/jiajunma/unipotentrepn/commit/b0e08b0d) | Proves the [finite inclusion and isomorphism away from zero](../../../CombUnipotent/Orbit/Eigenflag/FiniteImageInclusion.lean) using the geometric vanishing ideals ([#514](https://github.com/jiajunma/unipotentrepn/issues/514)). |
| [R231](https://github.com/jiajunma/unipotentrepn/commit/87166271) | Identifies the [complete character fibre](../../../CombUnipotent/Orbit/Eigenflag/CharacterFibre.lean) over the origin ([#523](https://github.com/jiajunma/unipotentrepn/issues/523)). |
| [R232](https://github.com/jiajunma/unipotentrepn/commit/681dcbf7) | Compares the [tensor and graph coordinates](../../../CombUnipotent/Orbit/Eigenflag/GraphSliceEquiv.lean) by inverse polynomial maps ([#526](https://github.com/jiajunma/unipotentrepn/issues/526)). |
| [R233](https://github.com/jiajunma/unipotentrepn/commit/33eda097) | Identifies the [pointed coordinate rings](../../../CombUnipotent/Orbit/Eigenflag/BasedGraphEquiv.lean) and preserves every pullback from the base ([#528](https://github.com/jiajunma/unipotentrepn/issues/528)). |
| [R234](https://github.com/jiajunma/unipotentrepn/commit/4b08a52b) | Transports [completed point algebras](../../../CombUnipotent/Orbit/Eigenflag/LocalizedCompletion.lean) through localization and a change of chart ([#540](https://github.com/jiajunma/unipotentrepn/issues/540)). |
| [R235](https://github.com/jiajunma/unipotentrepn/commit/c9ca06cb) | Proves the [common series coordinates](../../../CombUnipotent/Orbit/Eigenflag/CompletedGeometricBranch.lean) at every geometric point, with the scalar of order one ([#546](https://github.com/jiajunma/unipotentrepn/issues/546)). |
| [R236](https://github.com/jiajunma/unipotentrepn/commit/fe070261) | Proves [the actual completed graph family](../../../CombUnipotent/Orbit/Eigenflag/LocalBranches.lean) and [the minimal prime count](../../../CombUnipotent/Orbit/Eigenflag/LocalBranchCount.lean) from the top rank hypotheses ([#554](https://github.com/jiajunma/unipotentrepn/issues/554)). |
| [R237](https://github.com/jiajunma/unipotentrepn/commit/0e9c1383) | Proves [uniqueness from the cotangent test](../../../CombUnipotent/Orbit/Eigenflag/PointedAgreement.lean) and its [extension to completions](../../../CombUnipotent/Orbit/Eigenflag/CompletedPointAgreement.lean) ([#566](https://github.com/jiajunma/unipotentrepn/issues/566)). |
| [R238](https://github.com/jiajunma/unipotentrepn/commit/b25dd479) | Proves [tangent separation on the reduced central locus](../../../CombUnipotent/Orbit/Eigenflag/CentralLocusTangent.lean) using the ambient power bounds ([#570](https://github.com/jiajunma/unipotentrepn/issues/570)). |
| [R239](https://github.com/jiajunma/unipotentrepn/commit/cf857704) | Proves the [reduced comparison](../../../CombUnipotent/Orbit/Eigenflag/CompletedCentralAgreement.lean) using the Nullstellensatz and cotangent agreement ([#578](https://github.com/jiajunma/unipotentrepn/issues/578)). |
| [R240](https://github.com/jiajunma/unipotentrepn/commit/73813cbe) | Establishes [agreement modulo the original scalar](../../../CombUnipotent/Orbit/Eigenflag/BranchesSpecialize.lean) on all completed classes ([#582](https://github.com/jiajunma/unipotentrepn/issues/582)). |
| [R241](https://github.com/jiajunma/unipotentrepn/commit/f908a360) | Computes the [reduced fibre](../../../CombUnipotent/Orbit/Eigenflag/LocalReducedFibre.lean) and its prime ideal in the completed image ([#588](https://github.com/jiajunma/unipotentrepn/issues/588)). |
| [R242](https://github.com/jiajunma/unipotentrepn/commit/b29f6a5a) | Proves [invariance of localized lengths](../../../CombUnipotent/Orbit/Eigenflag/LatticeLength.lean) under a bounded change of lattice ([#594](https://github.com/jiajunma/unipotentrepn/issues/594)). |
| [R243](https://github.com/jiajunma/unipotentrepn/commit/31ea541d) | Proves the [generic length of the full scalar fibre](../../../CombUnipotent/Orbit/Eigenflag/LocalSpecialLength.lean) is two in the exceptional cases and one otherwise for positive top insertions ([#604](https://github.com/jiajunma/unipotentrepn/issues/604)). |
| [R244](https://github.com/jiajunma/unipotentrepn/commit/071b6566) | Proves the [uniform specialization theorem](../../../CombUnipotent/Orbit/Eigenflag/TopSpecialization.lean) including an [empty column](../../../CombUnipotent/Orbit/Eigenflag/EmptyBranch.lean) with parameter order one ([#609](https://github.com/jiajunma/unipotentrepn/issues/609)). |
