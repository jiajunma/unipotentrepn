# The two transverse Lagrangian charts

[AC companion](README.md) · [#462](https://github.com/jiajunma/unipotentrepn/issues/462) · [#463](https://github.com/jiajunma/unipotentrepn/issues/463) · [Witt frames](witt-frames.md) · [Filtered charts](differential.md) · [JAMS 5.3](https://doi.org/10.1090/jams/1082)

We continue with any contributing orbit $F$ of an ordinary orthogonal simple. The previous section produced the simple module $R_{\rm rad}$ over $D(S_1,S_2)\otimes B'$ and a nonzero finite family of generators with a differential identity (GW9). We now produce an actual **simple pair module** $T$ for the smaller symplectic algebra, with its required sector. In particular a differential identity at a single point will be promoted to the algebraic action of the full compact group.

## GC1. The two signs of Fourier exchange

Write $V_0=R\oplus R^*$ for the smaller symplectic space called $V$ in GW1. Reserve $U,V$ in this chapter for symmetric graph matrices. In the first block the column entries of a vector are $(q,p')$ in $R,R^*$, and in the second use the primed ordering $(p',-q)$ in $R^*,R$. This is a symplectic basis change. In either ordering the first components are position variables in $X_i$, transposed to give $p_i$ rows. The second are the symbols of **negative** derivatives. Indeed evaluating the Weyl letters by $\omega(u,f)$ as in [O1](oscillator.md#o1-the-algebra-on-which-to-compare-operators) gives the bracket of the second component with the first equal to $-1$ on a paired entry.

Use the following expressions of the same Lie letter $Y$ in the two bases.
$$
 Y_i=\begin{pmatrix}\alpha_i&\beta_i\\ \gamma_i&-\alpha_i^t\end{pmatrix},
 \qquad
 (\alpha_2,\beta_2,\gamma_2)=(-\alpha_1^t,-\gamma_1,-\beta_1).
$$
The two off-diagonal blocks are symmetric. In one block, omitting the subscript and writing $p$ for the number of rows, the Weyl action is
$$
  -\sum_{i,j,a}\alpha_{ij}X_{aj}\partial_{X_{ai}}
     -\tfrac p2\operatorname{tr}\alpha
     +\tfrac12\sum_{i,j,a}\beta_{ij}
                    \partial_{X_{ai}}\partial_{X_{aj}}
     -\tfrac12\operatorname{tr}(\gamma S).
 \tag{GC1}
$$
To verify it, the commutators with the column of positions and negative derivatives are the negative of $Y$ on this column. The scalar is fixed by symmetrizing the mixed products, as in O1.

Use symmetric derivatives defined with off-diagonal factor $1/2$ as in [GH1](gram-heat.md#gh1-what-is-killed-by-the-minors). Perform the following algebra isomorphism on $R_{\rm rad}$, calling the resulting module $\mathcal F$.
$$
         D^{S_i}\mapsto -U_i/2,\qquad
         S_i\mapsto 2D^{U_i},\qquad U_1=U,\quad U_2=-V .
 \tag{GC2}
$$
The brackets are unchanged since $[D_{ij},S_{kl}]=(\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})/2$. The graph of the first block is $(r,Ur)$ and of the second $(V\lambda,\lambda)$. They are complementary precisely when
$$
                    d=\det(1-VU)\ne0 .
$$
Denote this open of pairs by $Y^\circ$ and the origin by $o$. The group action on each symmetric coordinate, where defined, is
$$
       U_i\longmapsto (c_i+d_i U_i)(a_i+b_i U_i)^{-1},
       \qquad g_i=\begin{pmatrix}a_i&b_i\\ c_i&d_i\end{pmatrix}
$$
by applying $g$ to the graph. Put $C_i(g,y)=a_i+b_i U_i$ for $y=(U,V)$. These factors obey $C_i(g_2g_1,y)=C_i(g_2,g_1y)C_i(g_1,y)$ by matrix multiplication, with the group elements in this identity unrelated to the block index. Use the abbreviations
$$
 \begin{aligned}
      \theta_i(Y,y)&=\alpha_i+\beta_i U_i,\qquad
      k_i=m+1-p_i/2,\\
      v_Y U_i&=-\gamma_i+\alpha_i^t U_i+U_i\alpha_i+U_i\beta_i U_i,
                  \qquad
      \lambda_Y=\sum_i k_i\operatorname{tr}\theta_i .
 \end{aligned}
 \tag{GC3}
$$
The field $v_Y$ differentiates functions along inverse motion.

Take a finite-dimensional algebraic $G'$-subspace $L$ in (GW8) with nonzero image. Fix a finite space $W$ of frame functions containing all of its coefficients on the frame side, stable under the column group $\mathrm{GL}_m\times\mathrm{GL}_m$. Let $\rho$ act on those functions by pullback of left changes on the transposed frames $A_i^t$. Thus a letter $\theta$ in one factor acts by $-\sum_{i,j}\theta_{ij}E_{ji}$ in (GW9). Write $\phi(Y)$ for the generator in $B'$. The transformed map $\mathcal L:L\to W\otimes\mathcal F$ satisfies
$$
       \mathcal L(Yl)=
       \big(v_Y+\lambda_Y+\phi(Y)+d\rho(\theta_1,\theta_2)\big)
                        \mathcal L(l).
 \tag{GC4}
$$
Here is a termwise check. The $\gamma$ term gives $-\operatorname{tr}(\gamma D^{U_i})$. In the mixed term (GW9) gives $2\sum_l D^{U_i}_{jl}(U_i)_{li}$ after including the minus sign of (GC1), before the scalar and frame terms. Commuting the derivative to the right gives the scalar $(m+1)\delta_{ij}$ and the field of $\alpha^t U_i+U_i\alpha$. In the quadratic derivative term the first summand of (GW9) gives $\sum_{l,k}D^{U_i}_{lk}(U_i)_{li}(U_i)_{kj}$. Its scalar after commuting is $(m+1)(U_i)_{ij}$ and the derivative part contracts with $\beta$ to the field of $U_i\beta U_i$. The next summand supplies $-p_i(U_i)_{ij}/2$. Finally the cross terms give $-\sum_{i,l}(\beta U_i)_{il}E_{li}$, completing the frame term. This proves (GC4) including both scalar corrections.

## GC2. The complementary chart is reached

Use the localized Bernstein comparison in [DL5](differential.md#dl5-two-changes-of-degrees) at the full frames of $f$ and the fixed minors $g$ of GW1. By (GW3) and (GW8), there the symbol before Fourier exchange is the smooth pullback of the symbol with $S_i$ of degree two, $D^{S_i}$ of degree zero and the coefficient letters of degree two. At $f$ both matrix derivative symbols vanish. Since both frames are injective the symmetric derivative symbols are zero as well, by the transpose Gram differential. Thus after (GC2) the order symbol of $\mathcal F$ contains the point
$$
 \left(U=V=0,\quad
    \xi_U=S_1(f)/2,\quad \xi_V=-S_2(f)/2,\quad
    z=ff^*/2\right).
 \tag{GC5}
$$
In particular $\mathcal F_d\ne0$ by position localization for order. This is an ordinary simple module by [DL1](differential.md#dl1-extension-from-an-open), and it determines $\mathcal F$. A nonzero coefficient of $\mathcal L$ survives the localization, since restriction is injective.

The product order comparison is important here. The chosen point is a symbol point, which need not decide the maximal rank on the original coordinate support. In (GC5) the equation $U=V=0$ concerns **positions of the transformed module**.

## GC3. A finite generating family supplies the stabilizer action

Let $\mathcal O=\mathbf C[U,V,d^{-1}]$ and $P=B'\otimes W^*\otimes L$. Define the $\mathcal O$-linear map
$$
       \mathcal O\otimes P\longrightarrow\mathcal F_d,\qquad
       b\otimes e\otimes l\longmapsto b(e\otimes1)\mathcal L(l).
 \tag{GC6}
$$
The image is stable under $\phi(Y)$ and, by (GC4), under $v_Y$. All derivatives are linear combinations of the $v_Y$ with regular coefficients. Indeed set
$$
  n_+(A)=\begin{pmatrix}1&A\\0&1\end{pmatrix},
  \qquad n_-(B)=\begin{pmatrix}1&0\\B&1\end{pmatrix},
  \qquad J=U(1-VU)^{-1},\qquad
  r(y)=n_+(V)n_-(J) .
 \tag{GC7}
$$
These matrices are symplectic, since $J$ is symmetric. Directly $r(y)o=y$, $C_1(r(y),o)=(1-VU)^{-1}$ and $C_2(r(y),o)=1$. For a derivative $\partial$ put $Y=(\partial r)r^{-1}$, a regular linear combination of constant symplectic letters. Differentiating $r(y)o=y$ gives $v_Y=-\partial$ with coefficients placed on the left. Thus (GC6) is onto by simplicity and its nonzero image.

The kernel $K_0$ of (GC6) is stable under
$$
           v_Y+\operatorname{ad}\phi(Y)
                        +d\rho^*(\theta_1,\theta_2)+d_L(Y).
 \tag{GC8}
$$
Indeed this operator on the source intertwines $v_Y+\lambda_Y+\phi(Y)$ on the target. The contragredient sign appears by passing the frame term of (GC4) to the other side and evaluating by $e$. Write
$$
  H(r,y_0)=\operatorname{Ad}(r)\otimes
           \rho^*(C_1(r,y_0),C_2(r,y_0))\otimes L(r)
$$
on $P$, using $L(r)$ for the given action on $L$. Only $H_y=H(r(y),o)$ and its inverse are needed as regular matrices over the whole chart. On the possibly infinite $B'$ factor they are defined on each finite PBW level. For $Y=(\partial r)r^{-1}$ the cocycle identity above gives
$$
             (\partial H_y)H_y^{-1}=
             \operatorname{ad}\phi(Y)+d\rho^*(\theta_1,\theta_2)+d_L(Y).
$$
This is also immediate by differentiating the graph frames. Therefore $H_y^{-1} K_0$ is stable under **ordinary** partial differentiation. By polynomial coefficient extraction in DL1,
$$
                   H_y^{-1} K_0=\mathcal O\otimes P_0
$$
for a subspace $P_0$ of $P$. It is a $B'$-submodule because $H_y$ changes the left $B'$ action by the invertible conjugation by $r(y)$. In particular
$$
              \mathcal F_d\simeq\mathcal O\otimes T_0,
                          \qquad T_0=P/P_0 .
 \tag{GC9}
$$

At $o$ the stabilizer is the connected group $H=\mathrm{GL}(R)$, embedded by $\operatorname{diag}(a,a^{-t})$. Evaluating (GC8) there for a stabilizer letter gives stability of $P_0$ under the differential of
$$
        \operatorname{Ad}(a)\otimes\rho^*(a,a^{-t})\otimes L(a),
$$
where the first and last factors use this embedding. Indeed $H_o=1$ and $v_Y(o)=0$. Every vector lies in a finite algebraic span, so the differential condition integrates by general linear elimination. Thus $T_0$ has an algebraic action of the full stabilizer. By (GC6)–(GC8) its differential is
$$
             d_{T_0}(\alpha)
                    =\phi(\operatorname{diag}(\alpha,-\alpha^t))
                               +\tfrac{q-p}{2}\operatorname{tr}\alpha .
$$
Here evaluation of $v_Y$ on vector sections at $o$ is zero because (GC9) is a free position module, and derivative operators of sections are regular on the chart. Set
$$
                           T=\det_R^{(p-q)/2}\otimes T_0 .
 \tag{GC10}
$$
This is a pair module for the **given** smaller algebra $B'$. If $p+q$ is even, the exponent is integral. If $p+q$ is odd take the natural half determinant on the compact cover, giving the genuine sector. Our $R$ is the negative space, so its half determinant is the inverse of the positive-space half determinant. This specifies the twist even for $m=0$, when genuineness specifies the action of the kernel.

## GC4. The differential module is recovered from the fibre

In the trivialization (GC9) all actions have particularly simple formulas. For a section $a$ with values in the underlying vector space of $T$, a coefficient $b\in B'$ and a constant partial derivative $\partial$, they are
$$
 \begin{aligned}
      b\, a(y)&=(\operatorname{Ad}(r(y)^{-1})b)\, a(y),\\
      \nabla_\partial a
        &=\partial a+
           \left(\phi(r^{-1}\partial r)
                    +\sum_i k_i\frac{\partial\det C_i(r,o)}
                                          {\det C_i(r,o)}\right)a .
 \end{aligned}
 \tag{GC11}
$$
The first line uses the original coefficient action on the left and the fixed action on $T$ on the right. For the second, apply (GC8) with $Y=(\partial r)r^{-1}$ to $H_y$ times a lift of the section. The matrix terms cancel its derivative, leaving $-\partial$ on the lift in transported coordinates. On the target side there is $-\nabla_\partial+\lambda_Y+\phi(Y)$ in original coordinates. Conjugation gives $r^{-1}Yr=r^{-1}\partial r$, and the traces in $\lambda_Y$ give the displayed logarithmic derivatives by the cocycle formula. This proves (GC11) on all generators and then by the product rule. No fractional powers of a regular function have been adjoined.

A $B'$-submodule of the fibre would now give a differential submodule by tensoring with $\mathcal O$. Hence $T$ is even ordinary simple for $B'$ and is generated by any nonzero vector. Its compact-finite generation and admissibility follow as in [SC2](symplectic-source.md#sc2-the-stabilizer-calculation). Conversely an isomorphism of two such pair modules intertwines the two formulas (GC11). It yields an isomorphism on the transverse open, hence on the entire transformed simple by DL1. Inverting (GC2) recovers $R_{\rm rad}$. Thus **at fixed $F$** the smaller isomorphism class together with the two recorded bits in (GW2) recovers $N$ by GW6 and $M$ by (OQ3). The construction did not require an actual representation of the full symplectic group on a module localized at a noninvariant Gram minor.

## GC5. Equality of the two lengths

Let $T_j$ be a good compact-stable PBW filtration of $T$. Use $\mathcal O\otimes T_j$ on (GC9). It is an order filtration by (GC11). Its symbols are generated over the positions and $B'$ symbols by a finite generating span of $\operatorname{gr}T$, since conjugation by $r$ preserves PBW degrees and is invertible over $\mathcal O$. Thus it is good. The derivative coordinates are the graph of evaluation on $r^{-1}\partial r$ by the transported coefficient symbol. The remaining scalar terms of (GC11) have lower degree. In particular at $o$ the derivative symbols in the two symmetric variables are the upper right and lower left blocks of $z$, by trace duality with the lower and upper letters in (GC7). The compact diagonal blocks of $z$ vanish by the compact filtration of $T$. These values agree with (GC5).

It follows at once that $z=ff^*/2$ belongs to the support of $\operatorname{gr}T$. Let $F'$ be its signed orbit. Its shape is the preceding BV shape by OQ3, and its signs are those of the shortened diagram by T1 with zero excess. By [OF1](half-trace.md#of1-equations-on-the-compact-slice) the symbol of $T$ is a vector bundle on this reduced top. Formula (GC11) on symbols identifies the localized orbit component through (GC5) with the product of the base chart and the corresponding stratum for $T$, followed by conjugation and the derivative graph. Its generic length is therefore $m_{F'}(T)$. Return through (GC2) and the smooth Gram comparison of DL5. The localized Bernstein symbol of $N$ has exactly the same generic length at the joint component through $f$, since frame pullback preserves that rank. All changes between good filtrations preserve lengths by OQ4. On the original joint orbit the symbol is a bundle on its reduced support by OQ3. There is no remaining complement group. We have proved
$$
                          m_F(M)=m_{F'}(T)>0 .
 \tag{GC12}
$$
Thus any uniform rank bound at the preceding symplectic parameter gives the same bound at every orthogonal orbit, with no quasi-distinguished hypothesis. A direct sum over different choices of $F'$ is unnecessary. There is exactly one $F'$ in this comparison.

At $m=0$ both symmetric matrices have size zero, $d=1$, the base is a point and (GC11) has no derivative terms. At $m=1$ the first vector field is $-\gamma+2\alpha U+\beta U^2$ with scalar $(2-p/2)(\alpha+\beta U)$. In particular the coefficient of the constant in the mixed generator includes the $2$ from Fourier exchange. Omitting it would give the wrong individual determinant powers in the rank calculation for [#474](https://github.com/jiajunma/unipotentrepn/issues/474), even though the difference in (GC10) would be unchanged.

For [#462](https://github.com/jiajunma/unipotentrepn/issues/462) use `BMSZ.AC.DualDescent.gram_descent`, `opposite_radial_fourier` and `transverse_pair`. For [#463](https://github.com/jiajunma/unipotentrepn/issues/463) formula (GC12) gives `orthogonal_rank_bound` by induction, and GC4 gives recovery with the two bits of GW3. Their sharp count must still be checked in the absence of a sign at length one.
