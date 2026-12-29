# Lifting a pair module at a unique flag

[AC companion](README.md) · [#627](https://github.com/jiajunma/unipotentrepn/issues/627) · [#15](https://github.com/jiajunma/unipotentrepn/issues/15) · [#18](https://github.com/jiajunma/unipotentrepn/issues/18) · [Counting v4 2.20 and §9](https://arxiv.org/abs/2205.05266v4) · [JAMS 2.3](https://doi.org/10.1090/jams/1082) · [The parabolic core](parabolic-core.md) · [Compatible fractions](projective-sections.md)

We pass from a pair module to differential operators on a partial flag with a possibly noncommutative coefficient algebra. At a singular character this passage can lose information on the boundary. We will prove the exact comparison needed on the **open top** by lowering the order of a relation. All modules on spaces below mean compatible local modules on a finite chart cover, as in [DL1](differential.md#dl1-extension-from-an-open).

## FL1. The algebra and the normalization

Use $G,P,L,N$ as in [PJ1](parabolic-core.md#pj1-a-left-ideal-at-each-flag), with projective flag space $X=G/P$. The compact complexification $K$ acts through $G$, possibly with a sheet. Let $B$ be a proper quotient of $U(\mathfrak l)$ by an $L$-stable two-sided ideal, with its quotient word filtration. Write $b$ for its map on letters, extended to $\mathfrak p$ by zero on $\mathfrak n$. Set
$$
       \tau(A)=b(A)+\rho_{\mathfrak n}(A)1,\qquad
       \rho_{\mathfrak n}(A)=\tfrac12\operatorname{tr}_{\mathfrak n}
                                                (\operatorname{ad}A).
$$
This Lie map extends to parabolic words and factors through Levi words. It is $P$-equivariant for the Levi quotient action on $B$ and its commutator is the infinitesimal action there.

Take a local frame $e(x)\in G$ carrying the base point to $x\in X$, from the pivot charts of PJ1. The algebra on this chart is
$$
              \mathcal A = D_X\otimes_{\mathbf C}B
$$
with order one on derivatives and Levi letters, zero on functions. For a constant $Y\in\mathfrak g$ put
$$
 \begin{aligned}
       v_Y(x)&=\left.\tfrac{d}{dt}\right|_0\exp(-tY)x,\\
       a_Y(x)&=\operatorname{Ad}(e(x)^{-1})Y+e(x)^{-1}de_x(v_Y),\\
       \alpha(Y)&=v_Y+\tau(a_Y).
 \end{aligned}
 \tag{FL1}
$$
Here $v_Y$ also denotes the corresponding derivation. The exponential can throughout be read modulo $t^2$. The expression $a_Y$ lies in $\mathfrak p$, since
$$
         (1-tY)e(x)= e(x+t v_Y)(1-t a_Y)\pmod {t^2}.
$$
The $v_Y$ preserve brackets as pullback derivatives. The bracket identity for $a$ is
$$
       a_{[Y,Z]}=v_Y a_Z-v_Z a_Y+[a_Y,a_Z].
$$
For instance differentiate $e^{-1}Ze$ along $v_Y$ to get $[e^{-1}Ze,e^{-1}de(v_Y)]$, and use
$d(e^{-1}de)(v_Y,v_Z)=-[e^{-1}de(v_Y),e^{-1}de(v_Z)]$ by the product rule. This proves (FL1) gives an action of $U=U(\mathfrak g)$.

Changing $e$ to $ep$ for a regular $P$-valued function $p$ transports the algebra by
$$
     f\mapsto f,\qquad c\mapsto\operatorname{Ad}(p^{-1})c\quad(c\in B),
     \qquad \partial\mapsto\partial+\tau(p^{-1}\partial p).
 \tag{FL2}
$$
Indeed the derivative of the transported coefficient is cancelled by the new commutator, and the derivative bracket holds by the same product rule. Successive changes multiply in order, and $a_Y$ changes to $\operatorname{Ad}(p^{-1})a_Y+p^{-1}v_Y p$. Thus the algebra and its filtered map glue. Left translation of frames gives an algebraic $G$-action with the same transformation rule. The lifted infinitesimal action on the algebra is the commutator with $\alpha(Y)$. This follows by applying (FL2) to the infinitesimal change of frame in (FL1), first on functions and coefficients, then on derivatives. No power of a determinant of half-integer exponent was used as a function on the frame group.

The functions and the global Lie letters generate $\mathcal A$ on every chart, strictly in order. At a point, the letters $\operatorname{Ad}(e)A$ with $A\in\mathfrak p$ have zero field and supply $\tau(A)$, with the variable coefficients taken on the left. Taking $Y=-de(\partial)e^{-1}$ in this sense gives the derivative $\partial$ with $a_Y=0$. Products can be reordered with functions first by differentiating coefficients. This proves the assertion also as a **left function span** of global words at each finite level.

On any open $K$-orbit corresponding to a real flag, (FL1) in a compact frame gives exactly the compact action of [C3–C4](compact.md#c3-compact-finite-normalized-sections). Indeed the compensator is $1-t a_Y$, its inverse acts by $1+t\tau(a_Y)$ in the covariance, and one differentiates the compact variable by $v_Y$. The stabilizer is the compact Levi. The half modulus vanishes infinitesimally on it. Thus an algebraic module for that stabilizer with coefficient algebra $B$ and differential $b$ gives the normalized compact-finite sections on the orbit by transport. This also checks the sign in the presence of a nonzero inducing differential.

## FL2. The map at the top

Write $S$ for the enveloping antipode and use the ideal $J=S(\ker\tau)$ in $U(\mathfrak l)$, with $\tau$ here on Levi words. This is an invariant ideal. At the original point the map to an operator evaluated with functions on the **left** is onto all jets of derivatives with coefficients in $B$. Its kernel is exactly the right ideal $S(L_0)$ of PJ1 for $J$.

Indeed the evaluation of $\alpha(Y)$ for $Y\in\mathfrak p$ on the left of any operator is $\tau(Y)$ times the evaluation of the operator. The right ideal is therefore killed. In the opposite PBW order the quotient vector space is $B$ tensored with the ordered opposite-radical monomials. Evaluation is triangular in the number of opposite letters. The term with that many derivatives uses the corresponding product of tangent vectors, which form a basis in degree one. Their ordered monomials give a basis of the symmetric powers. This proves the claim including injectivity with arbitrary coefficients in $B$. Transport to every flag and use the polynomial identity test for operator coefficients on each chart. It follows that
$$
           D=U/S(K(J))\ \hookrightarrow\ \Gamma(X,\mathcal A)
 \tag{FL3}
$$
is the exact image algebra with its **quotient** filtration on the left. The induced map is filtered. Global strictness is not required.

In the associated graded algebra (FL1) gives precisely the incidence (PJ2), with Levi algebra $\operatorname{gr}B$. Indeed the letters in the parabolic project to the Levi symbols, and opposite letters give free derivative coordinates up to an invertible tangent matrix and addition of Levi symbols. The shift disappears and $S$ acts by degree signs on symbols, preserving homogeneous ideals. This calculation gives an isomorphism on chart rings, including nilpotents. Let $R=\operatorname{Sym}\mathfrak g$. Write $\pi$ for projection of this incidence to $\mathfrak g^*$. It is projective by the flag coordinates of [PS1](projective-sections.md#ps1-local-equations-and-sections).

We use the following hypotheses on an invariant open top $\mathcal O$ of the support of $\operatorname{gr}D$.

1. At each $y\in\mathcal O$ there is exactly one flag in the incidence, given regularly in $y$ on pivot opens.
2. The incidence is reduced there and $\operatorname{gr}D$ is reduced there.

Then $\pi$ gives an isomorphism over this top, with coordinate algebra $\operatorname{gr}D$ restricted from the base. The inverse given by the flag formula and the identity agree on complex points in both compositions, hence on rings by reducedness. One may shrink to principal affine opens of the ambient space meeting the support only on the top. In particular at corresponding primes the map of local rings from $\operatorname{gr}D$ to $\operatorname{gr}\mathcal A$ is an isomorphism. At a top point in a chart, even localization of that chart ring just by base elements outside the base prime gives the same local ring, since the inverse image point lies in the chart.

These hypotheses are available for all the successive bad columns of [PB2](mixed-pbw.md#pb2-one-flag-for-each-added-bad-pair) **together**. Use one isotropic flag, the scalar zero differential on the indicated linear blocks, and the preceding greatest quotient on the good residual block. The normalization in FL1, followed by $S$ in the definition of $J$, gives the negative half modulus in [PB1](mixed-pbw.md#pb1-the-central-scalar-on-a-parabolic-quotient). On the residual quotient the antipode preserves the ideal by the central formulas and maximality. Thus (FL3) has the required full invariant character, since the ambient antipode preserves that evaluation as well. By [HF4](frame-filtration.md#hf4-the-filtration-on-the-common-quotient) its PBW support is the parabolic closure. The ordered insertions of PB2 give precisely this closure and every step at a top point forces the preceding top and a unique plane, given by a kernel intersected with a power image. These are regular in the ranks in use, by pivot minors, also on the successive quotients. The incidence is reduced there by the product chart and the residual assertion of PB2. Now [HF6](frame-filtration.md#hf6-what-one-flag-gives) gives length one and local reducedness of $\operatorname{gr}D$ itself on the top. This also works for ordinary flags in type A by the kernel flags of [PB3](mixed-pbw.md#pb3-the-kernel-flag-in-type-a). In the full orthogonal case keep all flag components. The one over a given very even point has its prescribed orientation by [F5](blocks.md#f5-support-on-the-selected-closure-and-the-individual-ranks).

## FL3. A filtered tensor at a top point

Here is the local algebra assertion used in lifting. Give $D$ its word filtration. On an affine chart put $A=\mathcal A(\text{chart})$ with its order filtration. Suppose a prime $\mathfrak q$ of $\operatorname{gr}A$ lies over $\mathfrak p$ of $\operatorname{gr}D$, with the local ring condition in FL2. For a finite left $D$-module $M$ with a good filtration take the image of the sum filtration on $A\otimes_D M$. The natural surjection
$$
       \operatorname{gr}A\otimes_{\operatorname{gr}D}\operatorname{gr}M
               \longrightarrow \operatorname{gr}(A\otimes_D M)
 \tag{FL4}
$$
is an isomorphism after localization at $\mathfrak q$.

To prove this take a strict presentation
$$
           F_2\xrightarrow{d_2}F_1\xrightarrow{d_1}F_0
                                \longrightarrow M\longrightarrow 0
$$
by finite filtered free modules with integer shifts. It need only be exact at $F_1,F_0,M$. Lift homogeneous generators of each successive graded kernel, with subspace filtrations on the kernels. Finiteness follows from Noetherianity and strictness from induction on the order, which is bounded below. The graded sequence is exact at these terms. Put $G_i=A\otimes_D F_i$ and use the same letters for the induced maps. The graded sequence of the $G_i$ is exact at the middle $G_1$ after localization, by the local ring condition.

Take $w=d_1 y$ of exact order $p$ in $G_0$ with $y$ of order $q\ge p$ in $G_1$. We show its initial symbol lies in the localized image of $\operatorname{gr}d_1$. For $q=p$ this is immediate. Otherwise the leading symbol of $y$ is a graded cycle. There exist a homogeneous $s\notin\mathfrak q$ and a homogeneous $z$ such that
$$
                    s\,\operatorname{in}(y)=(\operatorname{gr}d_2)z.
$$
Indeed clear the localization denominators, then take a homogeneous part of the multiplier outside the prime and the corresponding part on the right. Take filtered lifts $b,\tilde z$. Then $b y-d_2\tilde z$ has order at most $q+\deg s-1$ and maps to $b w$. If the initial symbol of $w$ is already zero at the prime the claim holds. Otherwise $s\,\operatorname{in}(w)\ne0$, so $b w$ has order exactly $p+\deg s$ with that symbol. Induct on the order difference and divide by $s$ **only in the localized graded ring**. This proves the claim. The reverse inclusion of graded images in the initial submodule holds directly. The quotient filtration from $G_0$ is the tensor filtration by strictness of $F_0\to M$. This proves (FL4).

Thus if the symbol of $M$ meets the top, $\mathcal A\otimes_D M$ is nonzero. The construction is compatible with localization in chart functions. For instance use the finite presentation and localize its cokernel, observing that the transition operators commute with right multiplication by the global words. This proof needs no flatness assertion for $A$ away from the top.

## FL4. Global sections see exactly the top

Let $\mathcal F$ have a compatible good filtration, bounded below, with each level finite over chart functions. Locally $\operatorname{gr}\mathcal F$ is a finite module on the incidence of FL2. Filter global sections by sections of each level. The filtration is exhaustive by the finite chart cover. There is an injection
$$
    \operatorname{gr}\Gamma(X,\mathcal F)
                       \longrightarrow \Gamma(X,\operatorname{gr}\mathcal F),
 \tag{FL5}
$$
since a leading term vanishes globally exactly when it vanishes on every chart. We show that the right side is finite over $R$ and that (FL5) is an isomorphism at every prime over the open top.

For finiteness we detail the module version of [PS1–PS3](projective-sections.md#ps1-local-equations-and-sections). Use the finite standard projective charts of the incidence over $R$, extending by zero on empty charts. Finitely many refinements by principal opens make no change by the gluing proof of PS1. A generator on chart $i$ of the compatible module extends after a twist of degree $n$ to a global tuple. In projective coordinates $X_j$ use its original value on $i$ and multiply that value by $(X_i/X_j)^n$ on the overlap with $j$. For sufficiently large $n$ these values lift to chart $j$. Increasing $n$ further and multiplying the lifts by the extra powers of $X_i/X_j$ kills all differences in the transition equations, since they vanish over chart $i$. This is a section after twisting, hence gives a map from a free projective shift to the module. Use one such map per local generator, obtaining a surjection. Repeat with its local kernels, finite over the chart rings. Use ambient projective charts throughout, viewing the incidence equations as annihilating the modules. Their graded free shifts are therefore the ones of the **ambient** polynomial ring over $R$. Equivalently, an inclusion of the incidence in a chart replaces a module over a quotient ring by the same module over that chart ring.

These presentations suffice for the proof of PS3 since exactness of the complexes on each chart intersection follows by localization. The Laurent calculation of PS2 and descent in the intersection degree give finiteness of the module of sections, also with the matrix grading by taking homogeneous parts. Thus the left side of (FL5) is finite by Noetherianity, bounded below with finite components. The filtration on $\Gamma$ is good. In the equivariant case use stable levels. The action on a finite global level is algebraic. Indeed taking compatible tuples over $K$ is tensoring the kernel diagram for that level with $\mathbf C[K]$, by exactness over the field. Apply the algebraic action to a section on this product. The same proof works on restrictions of the finite cover and gives local finiteness on the union of the levels.

For the equality at a top prime $\mathfrak p$, we first recall why the degree-one alternating cohomology of the chart complex of $\operatorname{gr}\mathcal F$ vanishes after localization there. Intersections outside the unique flag chart can be discarded after shrinking on the base. More precisely choose a standard chart through the unique flag. Over the local base the inverse incidence is affine and lies in this chart by FL2. The other standard charts there are principal opens in this one. A compatible alternating one-cocycle is a coboundary by taking its components with this chart as the first entry. This argument also holds after refining a cover. We give the elementary affine version for clarity. If $f_i$ cover an affine ring and $c_{ij}$ is an alternating cocycle on double intersections, multiply each $c_{ij}$ by $f_i^n$ so it lifts on $j$. Increase the common power to ensure the equations $f_i^n(c_{ik}-c_{ij})=f_i^n c_{jk}$ on $j,k$ for the chosen lifts, which hold on inverting $f_i$. Summing over $i$ with coefficients expressing $1$ in the ideal of the $f_i^n$ gives the coboundary. Thus a refinement may always be joined back over each original chart after solving there first.

Now take a homogeneous section $v$ on the right in (FL5), of order $p$. Lift on the charts to order at most $p$. The overlap differences have order at most $p-1$. If their current bound is $q<p$, the symbols in order $q$ form an alternating cocycle. By the preceding vanishing, some homogeneous base element $s\in R\setminus\mathfrak p$ times this cocycle is a coboundary. Existence of a homogeneous choice follows by taking components after clearing denominators. Multiply all the lifts on the left by a global Lie word combination of order at most $\deg s$ with symbol $s$ in $R$. Correct the new lifts in order $q+\deg s$ by lifting the subtracting tuple. The leading section is now $sv$ in order $p+\deg s$, and the differences have bound $q+\deg s-1$.

Each correction increases the gap between the two bounds. It can also raise their absolute orders, so one more finiteness argument is needed.

Let $Z_l$ in the right side of (FL5) consist in degree $p$ of symbols admitting lifts with differences of order $\le p-l$, $l\ge1$. Then $Z_1$ is the entire module. Write $Z_\infty$ for the image of (FL5). To avoid any stabilization assumption on a descending sequence, use the ascending sequence $B_l$ inside the degree-one cohomology of the graded complex. In order $q$, take the classes represented by order-$q$ symbols of differences of tuples of order $\le q+l$, whose differences have order $\le q$. Thus $B_0=0$. This is an ascending sequence of graded $R$-submodules since every scalar symbol lifts to a global word combination. Its ambient module is finite by the same PS2–PS3 argument as above. Hence it stabilizes at some $l_0$. For $l>l_0$ and a lift as in $Z_l$ put $q=p-l$. The leading differences of this lift represent a class in $B_l=B_{l-1}$. They can therefore be removed in order $q$ using a tuple of order at most $p-1$, adding an order-$q$ correction for an ordinary graded coboundary. This proves $Z_l=Z_{l+1}$ for all $l>l_0$. In each fixed degree the filtration is bounded below, so these modules equal $Z_\infty$. For the finitely many earlier steps, the multiplication and correction above prove $(Z_l)_{\mathfrak p}=(Z_{l+1})_{\mathfrak p}$. This proves (FL5) on the top.

The injection and finiteness alone give the upper bound on lengths used below. The equality also detects whether a nonzero local flag calculation contributes on the open top. It makes no assertion of exactness for global sections on a general singular block.

## FL5. Recovering the original simple

We apply FL1–FL4 to a mixed flag of FL2, or to the type A flag specified there. The following two properties of $D$-modules are essential.

* Every finitely generated pair module over $D$ has finite length. It has nilpotent symbol support by FL2. Use [B2](cycles.md#b2-good-filtrations-and-the-symbol-module) and compact multiplicity finiteness as in [C2](compact.md#c2-compact-coefficients-multiplicities-and-the-levi), or [A3](linear.md#a3-a-finite-set-of-compact-types-detects-all-subquotients) in type A. At an orthogonal index-two restriction the proof still applies by compact induction to the full pair, or the finite-orbit and trace proof directly.
* Every nonzero such module has a positive weak coefficient somewhere on $\mathcal O$ by the fixed invariant character, the support bound and [N2](detection.md#n2-detecting-any-nonzero-bounded-module) or [AM4](type-a-minors.md#am4-detection-with-only-a-symbol-bound). For determinant one one can take the union in the full group, counting each compact component at its own point. The central and growth argument uses the stable core and retains validity on this subgroup.

In particular every simple pair module $M$ killed by the prescribed greatest ideal is a $D$-module, by (FL3), its character and maximality among proper stable ideals. Take a compact-stable good filtration on $M$ and form
$$
                       \mathcal L(M)=\mathcal A\otimes_D M .
$$
It carries the transported compact action. Its derivative is the action of $\alpha(Y)$ on the left, since the commutator on $\mathcal A$ and the action on $M$ cancel the right-hand letter in the balanced tensor. This is called the strong action, with any deck signs retained. The tensor filtration is compatible by (FL2), good by (FL4), and has finite levels over functions. The preceding detection property and FL3 show that $\mathcal L(M)$ is nonzero.

For **any** equivariant quotient $\mathcal F$ of $\mathcal L(M)$ take the image filtration. On the top its graded module is a quotient of the transported $\operatorname{gr}M$ by FL3. Thus $\Gamma(\mathcal F)$ is a finite pair module over $D$, and
$$
       m_x\big(\Gamma(\mathcal F)\big)\ \le\ m_x(M)
              \qquad(x\ \text{on any open compact orbit in the top}).
 \tag{FL6}
$$
Indeed (FL5) compares these symbols in the common local rings. At a generic prime of a component of the compact top, take lengths there, zero off the support. They give precisely the ranks of [B4](cycles.md#b4-the-associated-cycle-and-its-additivity) by the filtration by powers of the reduced orbit ideal, with each quotient locally a bundle on the orbit. If the orbit is disconnected use one generic prime per component, which gives the same value by transport. In particular an equality of lengths for all top primes gives equality of the weak coefficients.

The map $M\to\Gamma(\mathcal F)$ sending $w$ to $1\otimes w$ followed by the quotient is nonzero when $\mathcal F\ne0$, since these images generate as a local $\mathcal A$-module. It is then injective by simplicity. By (FL6), additivity and detection on the cokernel it is an isomorphism.

There is a simple equivariant quotient $\mathcal S(M)$ since $\mathcal L(M)$ is Noetherian. On each of finitely many charts this follows from its finite generators and the Noetherian graded algebra by lifting leading symbols of submodules. These local ascending chain conditions give the global one. Two distinct maximal kernels would give a quotient equal to the direct sum of the two simple quotients by the two-submodule identity. Its sections cannot be isomorphic to $M$, by the preceding paragraph. Thus the simple quotient is unique. It has exactly the same symbol lengths on the top as $M$.

Conversely let $\mathcal S$ be a simple strong equivariant module with a compatible equivariant good filtration as above. If its symbol meets the top, FL4 gives $\Gamma(\mathcal S)\ne0$. If it has any nonzero global section, choose a simple pair submodule $M\subseteq\Gamma(\mathcal S)$ by finite length. The evaluation map $\mathcal L(M)\to\mathcal S$ is onto by equivariant simplicity, and the argument of (FL6) gives $\Gamma(\mathcal S)=M$ and $\mathcal S\simeq\mathcal S(M)$. This also shows that such a simple has no global sections when its symbol misses the top. For the recovery argument it suffices to use the forward map, injective on classes because its inverse there is given by sections.

For [#627](https://github.com/jiajunma/unipotentrepn/issues/627) the intended targets are `BMSZ.AC.FlagLift.chart_algebra`, `top_tensor`, `global_sections` and `simple_recovery`. The finite graded argument of FL4 can be shortened to the first two paragraphs when only (FL6) is needed. The comparison is at the actual parabolic flag of a mixed top, in arbitrary order of the bad insertions, and uses no regularity of the infinitesimal character.
