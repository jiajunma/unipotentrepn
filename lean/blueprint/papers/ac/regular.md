# Regular descent and the open joint scheme

[AC companion](README.md) · [#362](https://github.com/jiajunma/unipotentrepn/issues/362) · [JAMS §§8.2–8.7](https://doi.org/10.1090/jams/1082) · [Rank and tangent proofs](../AC.md#ac08-which-closure-is-used)

This page treats **all** regular descents of Definition 8.6, allowing arbitrarily large excess. We give one matrix proof of the scheme assertions for both the moving and the fixed target. It uses finite local rings obtained by truncation, so the argument may be implemented with matrices, polynomials and submodules. The project already has [a proof by vector fields](../../../CombUnipotent/Analysis/IntegralInfinitesimalReduced.lean) of 8.10 and [a fixed-fibre calculation](../AC.md#ac15-restriction-base-change-and-the-first-layer) for 8.11. The lifting assertion J3 below is a useful alternative.

## J1. Rank transport on points

Use $W,V,f,x=f^*f,y=ff^*$ of [T1](doubling.md#t1-a-point-of-the-joint-space). Write $\mathcal O$ for the full target orbit, $N=\dim W$, $n=\dim V$, $r_j$ for its power ranks with $r_0=N$, and $r=r_1$. Set $d=n-r$. The regular cases are
$$
 d=0 \qquad\text{or}\qquad d>0,\quad N+r_2=2r .
$$
Indeed $r_{j-1}-r_j$ is column $j$. The second condition says there is no length-one chain. The full descended orbit $\mathcal O'$ has ranks $r'_0=n$ and $r'_j=r_{j+1}$ for $j\ge1$ by T2. A bar below means reduced Zariski closure. We use the [proved full classical closure order](../../../CombUnipotent/AC/Boundary.lean) of [#39](https://github.com/jiajunma/unipotentrepn/issues/39), with the [five elementary changes](../AC.md#ac09-realizing-one-change-of-rows). In particular all the rank bounds, including eventual zero, characterize the full closure. Both special orthogonal components of a very even shape are included.

On the full Hom space $x^{j+1}=f^*y^j f$ gives the bounds for $j\ge1$ if $y\in\overline{\mathcal O'}$. For $d=0$ use $\operatorname{rank}x\le n=r$. For $d>0$ the rank of $y$ is at least $2\operatorname{rank} f-N$ since $f^*$ has the rank of $f$ and at most $\dim\ker f$ is lost. Hence
$$
 \operatorname{rank}x\le\operatorname{rank} f
 \le (N+r_2)/2=r .
$$
Conversely embed $W/\ker x$ with the form of T1 into $V$, possible whenever $x\in\overline{\mathcal O}$ since $\operatorname{rank}x\le r\le n$. The resulting $f$ has nondegenerate image and $y$ acts there by the quotient of $x$. Thus $\operatorname{rank}y^j=\operatorname{rank}x^{j+1}$ for $j\ge1$. This proves the equality of images in 8.7. On the polarization only the inclusion is needed. The source signature test of T2 decides existence for a specified signed target.

At a top $x\in\mathcal O$ the inequalities force $\operatorname{rank} f=r$ for every $f$ satisfying the source bounds. Since $\ker f\subseteq\ker x$ they coincide. Thus the image is nondegenerate, and $y$ has exactly its top type. Conversely nondegenerate representatives exist by T1 on the full space. They form one full joint orbit by identifying the two images and matching orthogonal complementary bases. On the polarized space the corresponding statement holds separately over each nonempty signed target. Excluding the target boundary leaves just this joint locus on the inverse image of the closed source bound. This is 8.9. It also shows that the inverse image over a target top point is already the same **set** if the source bound is restricted to its open top.

For the module assertion in 8.5 let
$$
 R=\mathbf C[\mathfrak p_W],\quad R'=\mathbf C[\mathfrak p_V],
 \quad A=\mathbf C[X],
 \qquad I=I(\overline{\mathcal O}\cap\mathfrak p_W),
 \quad I'=I(\overline{\mathcal O'}\cap\mathfrak p_V).
$$
The ring maps to $A$ pull back by the moments on $X$. More generally assume only the moment inclusion of 8.5. Then $IA\subseteq\sqrt{I'A}$ by the Nullstellensatz. For generators of $IA$ choose positive powers $m_j$ in $I'A$. Taking $b=1+\sum(m_j-1)$ gives $I^bA\subseteq I'A$. If $(I')^cM=0$, then $I^{bc}$ kills $A\otimes_{R'}M$, its compact coinvariants with the vacuum twist and every further quotient. This proves the commutative assertions of 8.5 and 8.8. For the annihilator bounds use [IT1–IT4](ideal-transfer.md) with the full moment inclusion. This direct proof applies the right-ideal calculation to the source annihilator. The graded projections of [V7](passage.md#v7-what-the-maps-imply-for-cycles) and the two implications of [8.2](annihilator.md) give a second proof of the algebraic and smooth assertions. For a Lie module already given abstractly use the weighted algebraic quotient alone.

## J2. Proving a rank bound over a ring with nilpotents

Fix a joint point $f_0$ over a target top point $x_0$, and $y_0=f_0f_0^*$. Work over a commutative local $\mathbf C$-algebra $D$ with residue field $\mathbf C$ and nilpotent maximal ideal $\mathfrak n$. Suppose $f$ reduces to $f_0$ and the $(r_{j+1}+1)$-minors of $y^j$ vanish in $D$ for **all** $j\ge1$. These are equations, stronger than the corresponding bounds on the closed point. We will show
$$
 \operatorname{rank}_D f=r,\qquad
 \operatorname{rank}_D x^j=r_j\quad(j\ge1)
 \tag{J2}
$$
in the sense of a split matrix equivalent to $\operatorname{diag}(1,\ldots,1,0,\ldots,0)$.

Here is the matrix rule. If a square block of size $t$ is invertible and all $(t+1)$-minors vanish, row and column elimination leave only this invertible block. Indeed each entry of the complementary Schur block times the invertible determinant is one of the given minors. This includes $t=0$ with determinant one. Kernels and images of such a matrix are free direct summands and commute with reduction. The same argument on grading blocks applies when a homogeneous matrix has split rank. Alternatively take the grading projections on its kernel and image. Each direct summand of a finite free module over $D$ is free, by lifting bases of it and of its complement modulo $\mathfrak n$ and testing the determinant.

For $d=0$ a full-size minor of $f$ is a unit and the first equality of (J2) follows. Suppose $d>0$. Decompose $V=U\perp D_0$ at the original point, $U=\operatorname{im} f_0$, and write $f=(u,v)$ in these two rows. Then $u:W_D\to U_D$ is onto with a right inverse, and $u^*$ is split injective. In the block matrix
$$
 y=\begin{pmatrix}u u^*&u v^*\\ v u^*&v v^*\end{pmatrix}
$$
the block $P=u u^*$ has split rank $r_2$. It has such a minor at the closed point and larger minors vanish by hypothesis. Its kernel therefore has rank $r-r_2=N-r$. The restriction
$$
 u^*:\ker P\longrightarrow \ker u
$$
is an isomorphism. It is injective modulo $\mathfrak n$ between spaces of the same dimension, and both sides are free of the same rank. Next $v u^*$ kills $\ker P$. Indeed every row of $v u^*$ lies in the row span of $P$ by applying the elimination rule to the **first block column** of $y$ with the pivot minor of $P$. Consequently $v$ kills $\ker u$. Write $v=\ell u$ by a right inverse of $u$. Thus $f$ is a split surjection followed by the graph embedding of $\ell$. This is the missing deduction of the rank of $f$ over a nonreduced base.

In both cases its image has nondegenerate form since the Gram matrix is invertible modulo $\mathfrak n$. The identity $x=f^*f$ gives $\ker f=\ker x$ and the rank $r$ for $x$. For higher powers use $x^{j+1}=f^*y^j f$. All oversized minors vanish by expansion of minors of a product, and the required lower minors are units by reduction. This proves (J2), with eventual nilpotence as an equation in $D$.

## J3. Simultaneous conjugation

**Lifting assertion.** Under J2 there exist isometries $k,h$ of $W_D,V_D$ reducing to the identity such that
$$
 x=k x_0 k^{-1},\qquad f=h f_0 k^{-1},\qquad
 y=h y_0 h^{-1}.
 \tag{J3}
$$
If $f$ is polarized choose graded isometries. If $x=x_0$ take $k=1$. If $y=y_0$ the last equation gives $h$ in the centralizer. All statements have the obvious interpretation with size zero.

For each chain of $x_0$ of length $j$ lift its head to $\ker x^j$ using (J2). In the polarized case choose the grading of the original head by projection. These vectors and their strings under $x$ form a basis since they do after reduction. The resulting change of basis $a$ satisfies $a x_0=x a$ and is graded where required. By skewness $a^*a$ commutes with $x_0$. The matrix $a^*a-1$ has entries in $\mathfrak n$, so the binomial series with exponent $-1/2$ is finite here. Then $k=a(a^*a)^{-1/2}$ is an isometry with the same intertwining equation, reducing to one. If $x$ was fixed, skip this construction.

Now $f k$ and $f_0$ have common kernel $\ker x_0$ and induce the same form on the quotient. Hence $f_0w\mapsto fkw$ is an isometric embedding $U_D\to V_D$. It is graded when both $f_0$ and $f$ reverse the grading. To extend it, project $D_0$ onto the orthogonal complement of the new image. This projection is an isomorphism onto that complement by reduction. Normalize it by the same inverse square root of its adjoint times itself. The two maps together give $h$ in (J3). The grading commutes with the required Gram endomorphisms because each compared form has the same grading multiplier on its two spaces.

Two useful consequences are immediate.

1. Take $D=\mathbf C[\varepsilon]/(\varepsilon^2)$ and hold $y$ fixed. The equation on a variation $b$ is $bf_0^*+f_0b^*=0$. Writing $k=1+\varepsilon a$, $h=1+\varepsilon a'$ yields $b=a'f_0-f_0a$, with $a,a'$ skew and $[a',y_0]=0$. Every such expression satisfies the equation by multiplication. This proves exactness in 8.19 and 8.20. When $d=0$, $f_0^*$ is injective so $bf_0^*$ is arbitrary and the skew projection is onto. With grading the same proof gives 8.21. The fixed-middle equation is $b=i\eta_W L_V b L_W^{-1}$ as in A02.
2. The **scheme** defined locally by the pulled back source rank minors has a single orbit as its formal neighborhood at $f_0$, in the precise sense that every solution over such a $D$ is given by (J3). With fixed $x_0$ only the source action is needed. This is more than a statement about tangent vectors.

## J4. Two reducedness statements

Use the moving-target scheme $X\times_{\mathfrak p_V}(\overline{\mathcal O'}\cap\mathfrak p_V)$ away from the inverse image of the target boundary. Its ring on a principal chart is a localization of $A/I'A$. For the fixed target $x_0$ use instead
$$
 B=A/(I'A+\mathfrak m_{x_0} A).
$$
At a closed point $f_0$ of either scheme consider its local ring $D_\infty$ with maximal ideal $\mathfrak m$. Apply J3 to the tautological matrix over each $D_\infty/\mathfrak m^j$. The source minors belong to the radical orbit ideal, so their pullbacks vanish. The closed point is joint top by J1. For the fixed-target chart $x=x_0$ holds as an equation.

Let a regular function on the chart vanish at every closed point. On the isometries near $1$ use Cayley parameters of skew matrices, graded when required. Composing the function with $(k,h)\mapsto hf_0k^{-1}$ gives zero on the open complex parameter set on which the formulas are defined, using only $h$ in the fixed case. After denominators are cleared its numerator is the zero polynomial. This follows by testing along lines or by repeated univariate polynomial identity. Every isometry reducing to $1$ over a truncated ring lies in that Cayley chart, since $k+1$ is invertible and $(k-1)(k+1)^{-1}$ is skew. All the denominators are units at the specified point. By J3 the given function is zero in every truncation.

For clarity, $\bigcap_j\mathfrak m^jD_\infty=0$. Apply the intersection argument of [G5.2](eigenflags.md#g5-elementary-local-algebra-for-the-projection) to this intersection as a finite ideal $F$ in the Noetherian local ring. For large $j$, $F=F\cap\mathfrak m^j\subseteq\mathfrak m F$, so Nakayama gives zero. Thus the function vanishes in every local ring at a closed point and hence everywhere. Otherwise its annihilator would lie in some maximal ideal where its germ survived. If the affine fixed fibre has no closed points, the ring is zero by the weak Nullstellensatz. This proves 8.10 and 8.11 independently of any claim that a quotient of a reduced ring stays reduced. It proves the same local result using the power minors alone.

One can also read smoothness here without a separate homogeneous-space theorem. By the dual-number case of J3 the differential of the orbit parametrization surjects onto the tangent space of the scheme, with the indicated group variables. Restrict the Cayley parameters to a linear complement of its kernel. Choose ambient linear forms dual to a basis of the tangent space. On this parameter subspace their pullbacks have invertible linear part. They give a formal inverse by solving degrees successively. In the completed local ring those forms generate the maximal ideal by Nakayama, and hence yield a surjection from the corresponding power series ring. Its composite with substitution of the Cayley parameters is an isomorphism, so the surjection is an isomorphism too. This proves smooth coordinates at each point, including on the fixed fibre.

For the general tangent criterion 8.18 one can use [AC13](../AC.md#ac13-a-tangent-test-with-a-possible-cokernel) or the following local argument. In a smooth ambient formal chart choose $c$ functions in the fibre ideal with independent differentials, where $c$ is the codimension of the smooth reduced fibre. This choice is possible under exactness at the middle term. Complete them to a coordinate system using $m$ linear functions independent on the reduced tangent, where $m$ is the fibre dimension. By the formal inverse argument the quotient by just the $c$ functions is a series ring in the $m$ remaining variables. Its surjection to the completed reduced fibre is an isomorphism since those variables there are also local coordinates, by smoothness and independent differentials. The intermediate scheme quotient is therefore reduced with the same defining ideal locally, by exactness and separation of completion. Conversely a reduced scheme fibre has this reduced tangent space, and the linearized fibre equations are exactly the kernel of the differential. No surjectivity of that differential is assumed.

## J5. Evaluation on an actual fibre

For a finite equivariant $R'$-module $M$, write
$$
 C(M)=(A\otimes_{R'} M\otimes\zeta)_{K_V}.
$$
It is a finite $R$-module by [8.3 on the prescribed covers](../../../CombUnipotent/AC/CompactVacua.lean), with the elementary finiteness argument in [AC04](../AC.md#ac04-why-the-image-filtration-is-good). Suppose first $I'M=0$. The ideal $I$ kills $C(M)$ off the target boundary. On the joint top this follows by J4 before taking coinvariants since $I$ vanishes on all closed points of the pullback. Outside the whole target bound use J1. Equivalently, after localizing at any top target, the claim can be tested at closed points above it by first localizing on a target principal open excluding the boundary. On this open a nonzero class in the pullback would survive at some closed point. Such opens exist by taking a product of minors witnessing every required lower rank bound, with an empty product allowed. Localization at their pullbacks commutes with coinvariants, since these are cokernels of differences of $R$-linear maps. This proves 8.15.

For any bounded target module whose localization off the boundary is killed by $I$, all the higher $I$-layers vanish at the top. Its zeroth layer has the same fibre as the original module since $I\subseteq\mathfrak m_{x_0}$. This proves 8.13. For $C(M)$ that fibre is
$$
 C(M)(x_0)=\left(B\otimes_{R'/I'} M\otimes\zeta\right)_{K_V}.
 \tag{J5}
$$
Indeed scalar extension and coinvariants commute by the universal property of a quotient. The tensor product presentation is evaluation at $x_0$ on the target and reduction by $I'$ on the source. By J4 its scalar ring $B$ is reduced, and its closed points form either the empty set or a single $K_V$-orbit by J1.

Here is a direct proof of invariant evaluation for this specific orbit. The project proves the more general 8.14 for transitive affine actions by [invariant evaluation](../../../CombUnipotent/AC/Evaluation.lean) in [#53](https://github.com/jiajunma/unipotentrepn/issues/53). In the nonempty case put $Z=\operatorname{Spec} B$ and let $T$ be a finite equivariant module there. Its fibres have constant dimension by transitivity. It is locally free. Lift a basis of one fibre and shrink to a principal open where the lifts generate by Nakayama. The same number of vectors then forms a basis in every closed fibre on that open. Coefficients of every relation vanish at all closed points and hence vanish in the reduced ring. In particular a global section is determined by its fibre values. Evaluation at $f_0$ is consequently injective from invariants to invariants under the kernel $H_{f_0}$ of T1.

For surjectivity fix a vector $v\in T(f_0)^{H_{f_0}}$ and a lift $\tilde v\in T$. At $f=h f_0$ prescribe the fibre value $h v$, independent of $h$. We verify regularity without assuming an algebraic section of the orbit map.

* The variable embedding $\operatorname{im} f_0\to V$, $f_0 w\mapsto f w$, is regular. Use a fixed right inverse of $f_0$ onto its image. The required equations hold on closed points, hence in $B$. The orthogonal projection onto its complement is regular, given by one minus the embedding times its adjoint.
* Near any closed point take a basis of this complement there and project its constant vectors by that projection. They remain a frame after a minor is inverted. Choose the initial basis graded. Where the grading has multiplier $-1$, turn the two frames into dual bases by an inverse pairing matrix. For multiplier $1$ work separately on each sign. For an alternating form use paired elimination with unit pivots, choosing the initial basis in pairs. For a symmetric form use orthogonal elimination with unit diagonal entries and adjoin square roots of those units to normalize the lengths. The initial basis can be chosen orthonormal at the tested point. These operations extend the variable embedding to a graded isometry over a finite free extension of a principal-open ring. In type $M$ also adjoin the square root of its invertible positive-block determinant. Denote the resulting lift by $h$.
* The vector $h\tilde v$ is a section over this extension by local algebraicity of the action. Apply the normalized trace of the finite free extension on its scalar coefficients. Each adjoined root has equation $z^2=u$ with $u$ a unit. Over a closed point the trace divided by rank is an average over the two choices at each step. Every choice gives the same **fibre value** $h v$. We have therefore constructed a section on the original open with the prescribed fibres. On overlaps such sections agree by local freeness and reducedness. They glue, equivalently by the elementary module calculation on a finite principal cover in [S1](specialization.md#s1-what-a-class-remembers). Uniqueness on fibres also makes the section invariant.

This argument uses actual representations of the subgroup fixing a point and covers all components. For the reductive group $K_V$ and the preimage $H_{f_0}$ of the graded isometry group of the complement, averaging on a compact form identifies invariants with coinvariants. Such a compact form is obtained by the chosen bases and is dense by [V1](passage.md#v1-an-elementary-compact-approximation). In the finite cover take both lifts. The identification is natural for equivariant maps. The target stabilizer acts on the evaluation through a partner in the source group. More explicitly, an invariant section $s$ satisfies $s(hf)=h s(f)$. For a target $k$ choose $h$ with $h f_0=f_0 k$. Then the action of $k$ on the value at $f_0$ is the action of $(k,h)$ there. Partners differ by $H_{f_0}$ and normalize it. On invariants and coinvariants the comparison intertwines these actions since the map from invariants to coinvariants is the canonical inclusion followed by projection.

Apply evaluation to $T=B\otimes_{R'/I'}M\otimes\zeta$ in (J5). It gives precisely $(M(y_0)\otimes\zeta)_{H_{f_0}}$, including the target action. For an empty fibre it gives zero. This is the formula of [T1](doubling.md#t1-a-point-of-the-joint-space) and proves 8.12. The first step of J5 is indispensable here. An ordinary fibre of a nonreduced module need not compute its cycle.

## J6. The two kernels of the upper bound

Now suppose $(I')^cM=0$ and put $M_i=(I')^i M/(I')^{i+1}M$. Right exactness of $C$ gives surjections
$$
 C(M_i)\twoheadrightarrow U_i/U_{i+1},\qquad
 U_i=\operatorname{im}\big(C((I')^i M)\longrightarrow C(M)\big).
$$
Indeed the canonical map from $C((I')^i M)$ onto the indicated quotient kills the image from the next submodule. Call their kernels $D_i$. The endpoint submodules are $C(M)$ and zero. By additivity of the cycle within the common bound, J5 yields
$$
 \vartheta\,\operatorname{AC}_{\mathcal O'}(M)
 =\operatorname{AC}_{\mathcal O}(C(M))
   +\sum_{i<c}\operatorname{AC}_{\mathcal O}(D_i).
 \tag{J6}
$$
This proves 8.16. For $M=\operatorname{gr}E$ let $D$ be the kernel of $C(M)\twoheadrightarrow\operatorname{gr}A(E)$ in [V7](passage.md#v7-what-the-maps-imply-for-cycles). Replace the first term on the right by
$\operatorname{AC}_{\mathcal O}(A(E))+\operatorname{AC}_{\mathcal O}(D)$.
This proves the cycle inequality of 8.17 because every kernel contributes an effective class. For the other assertion apply [IT3](ideal-transfer.md#it3-specialization-to-the-given-algebraic-lift) with the inclusion of J1. All equalities hold in the full group of stabilizer representations. Add the two analytic kernel classes in exactly the same way to obtain (10.2). The [formal quotient comparison](../../../CombUnipotent/AC/QuotientBound.lean) also allows independent good filtrations on the individual modules by filtration independence. These deductions use only regularity and the given orbit bounds.
