# Mixed unitary reduction and its complete associated cycle

[AC companion](README.md) · [#568](https://github.com/jiajunma/unipotentrepn/issues/568) · [#9](https://github.com/jiajunma/unipotentrepn/issues/9) · [#321](https://github.com/jiajunma/unipotentrepn/issues/321) · [Counting v4 Theorems 2.15, 2.16 and 7.7](https://arxiv.org/abs/2205.05266v4) · [JAMS (2.2), §12.2](https://doi.org/10.1090/jams/1082) · [A08](../../../../papers/BMSZ_correction.tex#L83)

Take $G=\mathrm U(p,q)$ or its determinant-square-root cover, respectively $\delta=0,1$, with genuineness imposed on the cover. Let $c$ be the dual row list of total $N=p+q$. The packet condition uses $I_\lambda$ at $\lambda=\coprod_i\rho_{c_i}$. Use the transpose orbit with columns $c$ in the coefficient of the associated cycle.

The following statements hold on the actual smooth classes in (2.2), and also on their compact-finite pair modules.

* The packet is empty unless the good and bad heights give the multiset decomposition $c=g\sqcup b\sqcup b$ of (2.6) and $p,q\ge t=\sum b_j$. Here $g$ contains all heights of parity $N+\delta$, and $b$ has the other parity.
* Under these conditions its elements are indexed by $\mathscr D(g;p-t,q-t)$ of [UE1](bad-unitary.md#ue1-reading-a-prefix-with-even-deck-bits). They are the normalized inductions of (7.16) and are unitarizable. The signature on the smaller group and the sector are part of this assertion.
* The cycle of each induction consists of one copy of the unique admissible line on **each** of a specified set of signed orbits. These sets partition the signed orbits of the transpose shape in the given signature. The precise rule is (UB1)–(UB2) below.

This recovers the numerical and induction assertions without an assumption on the real wavefront set or an irreducibility theorem for this induction. It also explains why counting all signed orbits at the mixed shape would overcount the representations in general.

## UB1. Indices and inducing representations

Necessity of (2.6)–(2.7) is [UJ3](unitary-parity.md#uj3-nonemptiness-in-the-packet-and-in-the-slice). Conversely suppose those conditions hold. Take the same sector on
$$
 G_g=\mathrm U(p-t,q-t)\quad\text{or its determinant cover}.
$$
Since $N-2t\equiv N\bmod2$, $g$ is good for $G_g$. When $g$ is empty retain the genuine seed on the cover and the trivial seed otherwise. By [AH6](hom.md#ah6-the-paintings-and-the-algebraic-histories) for each $E\in\mathscr D(g;p-t,q-t)$ there is a simple algebraic history $M_E$ with its single line at $E$. They are distinct by the coefficient calculation there. They exhaust the good pair classes already by [UE4](bad-unitary.md#ue4-reassembly) with empty bad part. In particular we can use this upper bound in place of the full conormal chain calculation in AQ6. The painting description in AH6 is a bijection with the labels of (2.5), preserving their signature. The empty label set is allowed.

For each $E$ take the actual smooth good history $\pi_E$ of [AD8](unitary-double.md#ad8-detecting-a-prescribed-first-step) in the Hom convention of [AH1](hom.md#ah1-the-convention-including-both-compact-groups). Its compact-finite module is $M_E$ and it has the invariant positive form. In the ordinary tensor convention use the smooth contragredient as in [AH7](hom.md#ah7-the-second-tensor-factor) and [AS7](smooth.md#as7-applying-this-to-jams-122). As in AS7 every smooth good member gives one of the indicated pair modules by [AS3](smooth.md#as3-closures-subquotients-and-the-graph) and equals the corresponding history up to smooth isomorphism by [AS6](smooth.md#as6-from-a-polynomial-estimate-to-closed-image). Only the existence and compact-finite comparison for these histories, followed by this extension of an isomorphism, are required.

Take the unique smooth $\mathrm{GL}_t(\mathbf C)$ member $\pi_b$ with both parameters from $b$, given by the flag of trivial characters of sizes $b_j$ in [LR2](linear-rigidity.md#lr2-the-actual-normalized-models). At $t=0$ use the scalar on the trivial linear group. The inducing representation is $\pi_b\widehat\otimes\pi_E$. It can be formed as that same scalar flag induction on the linear group with values in $\pi_E$. The identification with the completed projective tensor product follows from the torus series and the compact projection in [F2](blocks.md#f2-inducing-in-stages-on-the-actual-sections). On compact-finite vectors this is the algebraic tensor of the two pair modules. Indeed on each finite sum of compact types for the product the projection onto a product type is the tensor of the two continuous averaging projections. The image of the algebraic tensor under this projection is finite-dimensional, hence closed and equal to the image from the completion by density. Compact-finite vectors are sums of such projected vectors by applying the two compact projections successively.

Use the parabolic $P$ of an isotropic complex $t$-plane. The compact transitivity and real Levi identification of [AI2](type-induction.md#ai2-the-parabolic-its-differential-and-the-family) apply. On the cover its root is
$$
            z=z_g\,\det h/|\det h|,
       \qquad h\in\mathrm{GL}_t(\mathbf C),\qquad z_g^2=\det g_0 .
$$
Thus the deck element is on the residual factor even when $g$ is empty. In these product coordinates the linear Lie action on the input is exactly the one of $\pi_b$. The root is part of the group identification and contributes no extra tensor twist. Let $I_E$ be the compact-finite module of the normalized smooth induction from this representation. The scalar flag description and F2 identify the smooth induction with the corresponding refined isotropic flag induction from the good input. All spaces are smooth moderate Fréchet representations by the chart and compact derivative argument of [C8](compact.md#c8-analytic-and-covering-details) and AI2. Concretely the matrix and its inverse bound the diagonal blocks in the compact factorization. The induced derivatives are bounded by finite lists of input derivative seminorms times powers of these matrix bounds, as in LR2. One may use this refined flag to avoid proving any general assertion about joint growth of completed tensors.

## UB2. All the coefficients before simplicity

Put
$$
           a_i=\#\{j:g_j\ge i\},\qquad
           f_i=\#\{j:b_j\ge i\},\qquad
           d_i=a_i+2f_i .
 \tag{UB1}
$$
These are the rows of the two input transposes and the target transpose, respectively. At a diagram $F$ of rows $d_i$ and signature $(p,q)$ keep the sign of the generator on row $i$, shorten it to $a_i$ and discard it if $a_i=0$. Write $r(F)$ for that signed diagram. A tie in $d$ forces a tie in both $a$ and $f$, so the result is well defined. Each shortening removes the same number of both signs and $r(F)\in\mathscr D(g;p-t,q-t)$. This map is onto. Choose an ordering of generators of each tied length in $E$, extend the rows as indicated and choose arbitrary generator signs for the rows with $a_i=0<d_i$. The result has the prescribed signature. Different choices giving the same diagram are counted only once.

By [AI1–AI6](type-induction.md), $I_E$ has finite length, is bounded by the closure of shape $d$ and has scalar character $\lambda$. Indeed the Levi character contributes the strings of $g$ and the two copies from $b$, unaffected by the opposite reversal and negation. The compact-finite computation gives
$$
 \operatorname{AC}(I_E)
       =\sum_{\substack{F\text{ of rows } d,\ \mathrm{sig}(F)=(p,q)\\r(F)=E}}
             [F,\mathscr L_F],
 \qquad
       \operatorname{rk}_F I_E=[\,r(F)=E\,] .
 \tag{UB2}
$$
For the rank equality apply (7) of AI1. The linear factor has rank one, and the good coefficient is one precisely at $E$. In particular no flag count multiplies these coefficients. To see that the class is the precise line $\mathscr L_F$ of (UJ3), one may compute the pullback in (7). Alternatively every simple factor of $I_E$ is bounded at this same character by additivity of support in a good filtration. Its deck sign is inherited. By [A6](linear.md#a6-detection-on-the-actual-modules) it is killed by $I_\lambda$ and contributes a nonzero cycle. Each contribution at $F$ is a sum of copies of that unique line by [RT3](open-parameters.md#rt3-primitive-characters-in-type-a-and-on-the-covers) and [UJ1](unitary-parity.md#uj1-the-primitive-exponent). Summing gives (UB2) by the rank equality. This last argument uses the ideal condition on simple factors only.

In particular each $I_E$ is nonzero, and the top supports for different $E$ are disjoint. At this stage several different simple factors within one $I_E$ have yet to be ruled out.

## UB3. Counting classes once

Let $d_0=\#\mathscr D(g;p-t,q-t)$. The bound (UE) is at most $d_0$ for the number of **all** simple pair classes in the sector killed by the greatest ideal. By UB2 each of the $d_0$ modules $I_E$ contains at least one such class in a composition series. No class can occur for two different $E$, since it contributes positively at some top orbit and the two supports are disjoint. Thus each $I_E$ has only one distinct class and the list exhausts the packet. If that class occurred twice, additivity at any orbit of its nonzero cycle would contradict the coefficient one there in (UB2). Hence each $I_E$ is simple. If $d_0=0$, the same upper bound alone proves emptiness. This proves the pair assertions even when $r$ is many-to-one.

By AS3 the corresponding smooth inductions are irreducible members with these cycles. Every smooth member has one of these compact-finite modules, and AS6 extends that isomorphism to a smooth one. Distinct inductions have distinct compact-finite modules. Consequently
$$
   \pi_E\longmapsto\pi_b\rtimes\pi_E
$$
is a bijection with the actual source and target of (2.8) and (7.16). Counting the good diagrams by the painting identification yields (7.15) and Theorem 2.15, with the signature shifted by $(t,t)$. The flag form of [LR3](linear-rigidity.md#lr3-the-invariant-form-on-a-normalized-flag), applied to the refined flag and the positive form of the good history, proves unitarity for every member. For $t=0$ take the identity induction and the given positive form. This proves the unitary row of JAMS 2.1 in both sectors. The assertion about the distributional wavefront set in Counting (7.12) is a separate question.

## UB4. Reading examples

1. In the linear sector at signature $(3,2)$ and sorted list $c=(2,2,1)$ take $g=(1)$ and $b=(2)$. There is one good input, of signature $(1,0)$. Formula (UB1) gives rows $(3,2)$. The length-three generator is positive and the other generator has either sign. Both points have coefficient one in **one** simple module. Both lines have zero differential and trivial character by (UJ2)–(UJ3).
2. Take the genuine sector at signature $(2,2)$ and $c=(2,2)$. The sole input on the residual zero space is genuine. The complex factor is trivial on $\mathrm{GL}_2(\mathbf C)$. There is one induced member. Choose zero, one or two positive generators of length two. These give all three coefficients with the genuine lines of [UJ4](unitary-parity.md#uj4-small-checks). Switching the sheet on the zero-dimensional input would give the wrong deck sign on the full group.
3. At signature $(5,3)$ in the genuine sector with $c=(3,2,2,1)$ the good list is $(3,1)$ in signature $(3,1)$. Its transpose has rows $(2,1,1)$. Both length-one signs are positive and the sign at length two is free. Extending to $(4,3,1)$ gives two inductions, one per choice at length four. Their other two generator signs are positive. The primitive exponents for the all-positive choice are computed in UJ4.

For [#568](https://github.com/jiajunma/unipotentrepn/issues/568) use `BMSZ.AC.MixedUnitary.induced_simple`, `induced_strong_cycle` and `packet_equivalence`. The independent inputs to the short counting step are the pair upper bound [UE4](bad-unitary.md#ue4-reassembly), the single-line lower construction of AH6, the actual normalized cycle and character calculation of AI6, and detection in A6. The smooth comparison and positivity can be performed after this count. For the complex inducing factor the boundary test LR1 avoids any restriction on its parity.
