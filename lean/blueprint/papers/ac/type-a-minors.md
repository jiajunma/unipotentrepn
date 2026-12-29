# Type A by power minors in the Weyl algebra

[AC companion](README.md) · [#586](https://github.com/jiajunma/unipotentrepn/issues/586) · [#405](https://github.com/jiajunma/unipotentrepn/issues/405) · [#419](https://github.com/jiajunma/unipotentrepn/issues/419) · [Counting v4 §§2.4–2.5 and 7](https://arxiv.org/abs/2205.05266v4) · [Another proof by a kernel flag](mixed-pbw.md#pb3-the-kernel-flag-in-type-a)

Let $c=(c_1,\ldots,c_s)$ be the positive row lengths of the dual partition, in decreasing order with equality allowed. Put
$$
 n_i=\sum_{j>i}c_j,\qquad N=n_0,\qquad
 \lambda=\coprod_j\rho_{c_j},\qquad
 \rho_b=((b-1)/2,(b-3)/2,\ldots,(1-b)/2).
$$
In $\mathfrak g=\mathfrak{gl}_N$ let $\mathcal O$ have **columns** $c$. Use trace to identify the dual. Take the greatest proper ideal $I_\lambda$ over the indicated shifted character as in [Z1](trace.md#z1-central-projection-and-the-correct-ideal). In the product for complex GL take two copies of all data and use the greatest ideal over the joint character throughout. We prove
$$
 V(\operatorname{gr}I_\lambda)=\overline{\mathcal O},
 \qquad
 (\operatorname{gr}I_\lambda)_e=I(\overline{\mathcal O})_e
       \quad(e\in\mathcal O).
 \tag{AM}
$$
Here localization of an ideal takes place inside the localized ambient polynomial ring. We also prove detection of nonzero pair modules directly from the **symbol** bound. This separates the particular calculations of cycles in type A from any general comparison theorem for annihilator varieties.

## AM1. A strict quotient in doubled word degree

Write $V_i=\mathbf C^{n_i}$, so $V_s=0$. Use the space $E$ of all lists of arrows $X_i:V_i\to V_{i-1}$ and the Weyl algebra $\mathcal W(E)$ of polynomial differential operators. Use $Y_i$ for the matrix of opposite derivatives in trace coordinates. Let $L=\prod_{0<i<s}\mathrm{GL}(V_i)$, acting by change of basis, with Lie algebra $\mathfrak l$. For a linear action with derivative $A$ on $E$, put
$$
 \mu(A)f(X)=-df_X(AX)-\tfrac12\operatorname{tr}_E(A)f(X).
$$
Use the compact averaging, multiplication by invariant lifts and central calculation from [AQ2](quiver.md#aq2-the-reduction-is-nonzero-and-has-the-right-center) to form
$$
 Q=\mathcal W(E)/\mathcal W(E)\mu(\mathfrak l),\qquad
 D=Q^L,\qquad U(\mathfrak g)\longrightarrow D.
$$
This is a left ideal and $Q$ is a right $D$-module. No parity or choice of real form is involved in the algebra map. Here are the details needed when the heights change parity.

* For properness take $p_i$ to be the determinant of the first $n_i$ rows of $X_1\cdots X_i$. All are nonzero at the standard inclusions. In the field of rational functions put $f=\prod_{0<i<s}p_i^{n_{i+1}-n_{i-1}}$. Adjoin $w$ with $w^2=f$, using the free algebra of rank two over the field with this relation. The unit $w$ has derivative $\partial f/(2w)$ for every coordinate partial. These derivations commute since their commutators kill the field and hence $w$. This gives a Weyl action. Pullback on $p_i$ has weight $\det h_i$ at the internal groups, since intermediate changes telescope. The trace at vertex $i$ is $(n_{i+1}-n_{i-1})\operatorname{tr}_{V_i}$. Thus $\mu(\mathfrak l)$ kills $w\ne0$. Even if $f$ is a square, the test is valid.
* For the center, [AH5](hom.md#ah5-the-exact-central-parameter) with $z\mapsto\partial,\ d\mapsto-X$ transfers a symmetric polynomial $p$ on the parameters across the first arrow as $p(-u,\rho_{c_1})$. On $[1]\in Q$ the incoming action transfers to the outgoing action by the antipode, by moving the last letter first in (33) of AQ2. Negation of the shifted parameter by the antipode cancels the minus on $u$. Iterate to the trivial last space. The scalar on $[1]$, hence the image in $D$, is $p(\lambda)$. The same proof works for both external factors independently.
* Filter by one on positions and derivatives, by twice word degree on $U$, by the quotient filtration on $Q$ and the subspace filtration on $D$. The calculation in [AQ3](quiver.md#aq3-surjectivity-by-path-contractions) gives surjectivity on associated graded rings. In particular the odd graded pieces of $D$ vanish. For each $j$ an operator of filtration at most $2j+1$ in $D$ lifts from $U_j$ by successively lifting its highest symbols. All of this uses only invariant contractions for the general linear groups and the internal relations on symbols.

The kernel is proper and contains the required character relations. It is stable under all external matrix changes. In fact any two-sided ideal here is stable, by exponentiating commutators on finite word levels along elementary matrices and diagonal tori, which generate GL. For the torus use its weight projections, polynomials in the diagonal derivatives on a finite level. Thus Z1 gives
$$
 U(\mathfrak g)\twoheadrightarrow D
      \twoheadrightarrow U(\mathfrak g)/I_\lambda.
$$
The second map is strict too, since both filtrations come from the same word levels. In the product take the independent arrow spaces and sum of degrees. Tensor contractions and central evaluations are performed separately, and the same strict maps to the joint quotient result.

## AM2. The symbol equations

Write $P=\operatorname{Sym}\mathfrak g$, with universal matrix $x$ in trace coordinates. Let $J\subset P$ be the ideal of all $(n_j+1)$-rowed minors of $x^j$ for $1\le j\le s$, in each factor. In particular $x^s=0$ in the quotient for $s>0$. We have
$$
                    J\ \subseteq\ \operatorname{gr}I_\lambda .
 \tag{AM2}
$$
Indeed $\operatorname{gr}Q$ is the quotient of the symbol polynomial ring by an ideal containing the entries of $Y_iX_i-X_{i+1}Y_{i+1}$ for $0<i<s$. As the graded of a cyclic filtered left module it has this commutative ring structure. The multiplication on $\operatorname{gr}D$ agrees with multiplication inside it, by the invariant representatives. The outside symbol is $-X_1Y_1$. Associativity and the internal relations give
$$
            (-1)^j x^j=X_1\cdots X_jY_j\cdots Y_1
$$
there. For example, in advancing $j$ by one move the new $X_1$ left through the reverse string by replacing $Y_iX_i$ in order of increasing $i$. The right side factors through a free module of rank $n_j$. Its exterior power of degree $n_j+1$ is zero over the actual commutative ring. All the indicated minors therefore vanish in $\operatorname{gr}D$ and in the last quotient of AM1. Reindexing even degrees gives (AM2) for the ordinary word filtration. This argument allows arbitrary extra initial relations in the reduction.

## AM3. The whole ideal at a top point

By [A2](linear.md#a2-the-nilpotent-orbits-on-the-slice) the zero set of $J$ is $\overline{\mathcal O}$. Its dimension in one factor is
$$
                 d=N^2-\sum_i c_i^2 .
$$
Indeed a commuting matrix has a block of dimension $\min(a,b)$ for each ordered pair of chains of lengths $a,b$, since the image of the generator can be any element killed by the indicated power. Summing by columns and using the orbit calculation of [P3](annihilator.md#p3-dimensions-and-the-maximal-stratum) gives the formula. Add dimensions in the product. The central lower estimate in the last paragraph of [A4](linear.md#a4-the-two-comparisons-of-support) applies to the proper ideal $I_\lambda$ itself, giving dimension at least $d$, with the same product convention. This estimate uses only the trace, determinant order and Euler argument, including for a joint ideal. The boundary has strictly smaller dimension since the full orbit is open dense in its irreducible closure. Thus the variety meets the top, and by stability contains it. This proves the first equality in (AM).

We now prove $J_e=I(\overline{\mathcal O})_e$ without completion. Localize $P/J$ at the point $e\in\mathcal O$, obtaining the local ring $R$. Work with its universal matrix $x$. Each $x^j$ has an invertible pivot minor of size $n_j$ and vanishing next minors. Row and column operations reduce it to an identity block and zero, since each remaining entry is a next minor divided by the pivot determinant up to sign. For $n_j=0$ it is zero. Thus $B_j=\operatorname{im}x^j$ is a free direct summand of $R^N$ of rank $n_j$, with the indicated reduction to the residue field. Include $B_0=R^N$.

The maps $x:B_{j-1}\to B_j$ are surjective. Choose preimages of a basis, or pivot on a maximal minor invertible after reduction. The second description gives free kernels $D_j=B_{j-1}\cap\ker x$ of ranks $c_j$ with the correct reductions. The inclusions $D_{j+1}\subset D_j$ split with free complement by exactly the same minor test on the reductions, which are inclusions since these modules are summands of the ambient space. Start with $D_{s+1}=0$. For each $j$ take a basis of a complement of $D_{j+1}$ in $D_j$ and lift its vectors through $x^{j-1}$ to generators of chains. Their strings have length $j$. On reduction, applying the highest possible power to a relation isolates coefficients of vectors with greatest distance to the bottom, since the selected bottom vectors together form a basis. Descending gives independence. Their number is $\sum j(c_j-c_{j+1})=N$. Hence the matrix of all strings has unit determinant over $R$.

We have proved $x=g e g^{-1}$ for some invertible $g$ over $R$. Any polynomial vanishing on the complex orbit vanishes on this matrix. In fact substitute a matrix of indeterminates and its inverse in the conjugation formula and clear powers of its determinant. The resulting polynomial vanishes on all invertible complex matrices and hence identically over the infinite field. Specialization to $g$ proves the assertion. For a product do this with two indeterminate conjugators over the same ring. It follows that $I(\overline{\mathcal O})_e\subseteq J_e$. The opposite inclusion follows by evaluation on the orbit. Now
$$
    J_e\subseteq(\operatorname{gr}I_\lambda)_e
           \subseteq I(\overline{\mathcal O})_e=J_e
$$
by AM2 and the first equality of (AM). For $N=0$ all ambient rings are scalars and the ideal is zero. For $s=1$ the first power vanishes and the augmentation ideal gives the same check. No assertion about the scheme cut out by power minors on the boundary enters the proof.

## AM4. Detection with only a symbol bound

Take a nonzero finite-length pair module $M$ for one of [the four pairs](linear.md#a1-the-four-matrix-pairs), with the specified scalar action and $S(M)=\operatorname{Supp}\operatorname{gr}M\subseteq\overline{\mathcal O}\cap\mathfrak p$. For instance both hypotheses follow if $I_\lambda$ kills $M$ by (AM2) and the forward annihilator inclusion. Conversely we will deduce the annihilator bound for all such $M$.

For every nonzero subquotient the same hypotheses hold by compatible filtrations. Write $a$ for the dimension of its symbol support, and $R$ for the enveloping quotient by its annihilator. The central lower bound in A4 applies to this proper ideal too. Thus $H_R(m)$, the dimension through order $m$, grows at least as a positive constant times $(m+1)^d$ by independent monomials on its PBW variety. The upper bound of [P6](annihilator.md#p6-growth-for-a-module-of-the-pair) is $O((m+1)^{2a})$. Its spanning list here consists of the scalar and square-zero matrices in each factor. Indeed the off-diagonal matrix units and their conjugates by elementary matrices span the traceless part, as the conjugate of $E_{ij}$ by $1+E_{ji}$ gives $E_{jj}-E_{ii}$ modulo off-diagonal terms.

By A2 the symbol is a union of finitely many compact-complex orbits. Each has half the dimension of its ambient orbit, since the two off-diagonal blocks of $\operatorname{ad}x$ for $\mathfrak k\oplus\mathfrak p$ are negative transposes for the two nondegenerate trace forms. This also proves the assertion for $(x,-x)$. Hence $2a\le d$, strictly if the top is absent. Comparison forces a top point for every such subquotient. It has a positive weak coefficient by [B5](cycles.md#b5-length-and-detection), so the sum of ranks bounds the length by [B6](cycles.md#b6-independence-and-exact-sequences-for-pair-modules).

If the pair module is simple, any nonzero two-sided ideal of $R$ has nonzero image on it, and this image is the entire module by pair simplicity. Indeed the ideal is invariant under the compact action by the external matrix invariance in AM1. Products of nonzero ideals therefore remain nonzero. If the map $R\to U/I_\lambda$ had nonzero kernel, [N3](detection.md#n3-a-strict-growth-argument-with-a-finite-group-of-components) for the trivial action on ideals would contradict the growth upper bound for $R$ and the growth lower bound with the **same** exponent $d$ for $U/I_\lambda$. Right Noetherianity follows from the commutative graded quotient. Thus the annihilator is exactly $I_\lambda$, even for the disconnected orthogonal compact group. For a composition series of length $l$, $I_\lambda^l$ kills the whole module. Products of leading symbols then put $(\operatorname{gr}I_\lambda)^l$ inside the graded annihilator. The reverse bound on varieties follows from any simple factor. This gives the asserted annihilator comparison at this character.

The targets for [#586](https://github.com/jiajunma/unipotentrepn/issues/586) are `BMSZ.AC.TypeA.Chain.power_minors` and `local_transpose_ideal`. The detection statement of [#405](https://github.com/jiajunma/unipotentrepn/issues/405) can then use AM4. The tests $c=(3,2,2)$ and $(1,1)$ distinguish the roles of the steps. In the first example the equations have power ranks at most $4,2,0$, and the three bottom ranks are $3,2,2$, giving one chain of length one and two of length three. In the second, over $\mathbf C[\epsilon]/(\epsilon^2)$ the scalar matrix $\epsilon\,1_2$ satisfies the minors and square equation at the origin despite its nonzero trace. The restriction to the open orbit in (AM) is essential to the argument with these equations.
