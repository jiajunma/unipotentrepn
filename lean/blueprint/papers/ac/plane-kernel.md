# A kernel on two planes sharing a hyperplane

[AC companion](README.md) · [#652](https://github.com/jiajunma/unipotentrepn/issues/652) · [#651](https://github.com/jiajunma/unipotentrepn/issues/651) · [#653](https://github.com/jiajunma/unipotentrepn/issues/653) · [Counting v4 2.20 and §9](https://arxiv.org/abs/2205.05266v4) · [JAMS 2.3](https://doi.org/10.1090/jams/1082)

Keep $k,F,P,h,B'$ as in [FW1](largest-string.md#fw1-the-string-forced-by-the-central-polynomial). Write $X$ for the variety of all isotropic $k$-planes, $E$ for a variable point and $\mathcal A$ for [FL1](flag-lift.md#fl1-the-algebra-and-the-normalization) with residual algebra $B'$ and zero linear differential. By [FR2](flag-refinement.md#fr2-coarse-and-fine-operator-maps) its image algebra $D$ is the ambient greatest quotient. An $\mathcal A$-module will be called **invisible** here if its order symbols miss the inverse image of the mixed top. This is independent of the good filtration. Indeed the bounded shifts of [B6](cycles.md#b6-independence-and-exact-sequences-for-pair-modules) and powers of annihilating symbols give equality of reduced supports on each chart. Submodules and quotients inherit this property by the induced filtrations and Noetherianity.

We construct a coherent invisible module with an explicit nonzero restriction to the open $B(E,F)\ne0$. It will have a right $B'$-action and an algebraic $P$-action differentiating to
$$
 d(Y)=\alpha(Y)-R_{b'(Y_0)}+h\operatorname{tr}_F Y
                       \qquad(Y\in\mathfrak p).
 \tag{FK1}
$$
Here $\alpha$ is the left operator map in (FL1), $R$ is right multiplication, and $Y_0$ acts on $V'=F^\perp/F$. We construct it on the full complex space, before restricting to a component or a genuine sector.

## FK1. The orbit and its two middle quotients

In the specified open take the closed locus
$$
          O_F=\{E:\dim H=k-1,\quad H=E\cap F\}.
$$
Here $\dim H\ge k-1$ is closed and equality follows from the nonzero pairing. The induced pairing of $E/H$ and $F/H$ is perfect. Both residual spaces are canonically identified by the maps
$$
 E^\perp/E\ \longleftarrow\ (E+F)^\perp/H\
                              \longrightarrow\ F^\perp/F .
 \tag{FK2}
$$
The kernels vanish by the line pairing and the dimensions agree. The maps preserve the form, commute with every common transporter and are regular on the orbit by pivots.

There is just one $P$-orbit here. Choose a decomposition $F=H+\mathbf C f$ and a dual isotropic $e$ perpendicular to $H$ with $B(f,e)=1$. The plane is $H+\mathbf C e$ for one such choice. After moving $H$ by the linear block, the other choices of $e$ modulo $H$ have the form $e+z+t f$ in the paired frame with $z\in V'$. In symmetric type $t$ is determined by the norm equation and in alternating type it is free. The radical of $P$ makes exactly these changes. For instance take the skew map sending $e$ to $z$, sending the middle into $\mathbf C f$ by the negative adjoint and zero on the other frame vectors. Its exponential has only the quadratic correction to the $f$-coefficient. In alternating type add the corner $e\mapsto t f$. This gives regular transporters on the pivot charts for $H$.

At a reference $E=H+\mathbf C e$ take the dual $E^\vee$ containing $f$ and perpendicular complement $V'$ of the paired frame. A graph over $E$ has a map $Z:E\to V'$ and a corner $C:E\to E^\vee$. Its symmetric or alternating part prescribed by isotropy is minus half the Gram of $Z$, identifying the corner with the form $B(C-,-)$ on $E$. Write $C_{\rm free}$ for the remaining part of symmetry $-\epsilon$. On the graph chart the equations of $O_F$ are exactly
$$
                       Z|_H=0,\qquad C_{\rm free}|_{H\times H}=0.
$$
Indeed a vector of the graph in $F$ must project to $H$, and the two equations say all of $H$ lifts there, with only an $f$-correction. The graph vector over $e$ still pairs with $f$. This supplies ordinary normal coordinates and includes $k=1$.

## FK2. The module on the open

Give the normal kernel on $O_F$ the following equivariant bundle $J$ with fibre
$$
                     B'\otimes(\det H)^{2h}\otimes\det\mathcal N_E ,
 \tag{FK3}
$$
where $\mathcal N$ is the normal bundle in $X$. The right action is regular and the left coefficient algebra acts by (FK2). The residual action on $B'$ is by conjugation. All three factors are algebraic, since $2h$ is an integer. A letter in the common stabilizer has
$$
 \operatorname{tr}_E Y+\operatorname{tr}_F Y=2\operatorname{tr}_H Y
$$
by the perfect line pairing. Its infinitesimal action on (FK3) is exactly
$$
 L_{b_E(Y_{E,0})}-R_{b'(Y_0)}
       + h(\operatorname{tr}_E Y+\operatorname{tr}_F Y)
       +\operatorname{tr}(Y\mid\mathcal N_E).
$$
This is the condition for (FK1) on the normal kernel by [DL2](differential.md#dl2-normal-derivatives).

We give the construction proving sufficiency of this condition. Work in coordinates $(u,t)$ of FK1 with $O_F$ given by $t=0$, using an operator frame for (FL1). The differential $d(Y)$ of transport on $J$ has field $v_Y$ restricted to the orbit. On $J$ put
$$
 \begin{aligned}
  D_Y &= d(Y)+R_{b'(Y_0)}-h\operatorname{tr}_F Y ,\\
  c_Y &= \sum_i (\partial_{t_i} v_Y^{t_i})|_{t=0},\\
  \nabla_{v_Y|_{O_F}} &= D_Y-L_{\tau(a_Y)|_{t=0}}+c_Y .
 \end{aligned}
 \tag{FK4}
$$
Here $v_Y^{t_i}$ denotes the coefficient of $\partial_{t_i}$, and $\tau$ uses $h$ on the moving plane. The last line is linear over functions in the tangent field after taking linear combinations of the displayed equations. Indeed a combination with zero field has order zero and can be tested at every point, where it vanishes by the common stabilizer calculation and $c_Y=-\operatorname{tr}(Y\mid\mathcal N_E)$ for a point stabilizer. The bundle $J$ is locally free over the functions, allowing an infinite basis for its coefficient space. The fields span by the transporters. Thus (FK4) defines each $\nabla_{\partial_{u_j}}$ using a tangent minor.

These derivatives satisfy the product and bracket rules. The $D_Y$ give a Lie action since $[d(Y),R_Z]=R_{[Y,Z]}$ and $[R_Y,R_Z]=-R_{[Y,Z]}$ for residual right letters, and they commute with constant right coefficients. On the left coefficient algebra their commutator is the restriction of the one with $\alpha(Y)$ by covariance, so subtracting $L_{\tau(a_Y)}$ differentiates the coefficient functions in this frame. The bracket for the subtracted operators follows by the compensator identity of FL1. Finally $c_{[Y,Z]}=v_Y c_Z-v_Z c_Y$ along the orbit. Differentiate the normal part of the bracket, using that each normal component vanishes on the orbit. The extra trace of a commutator of normal matrices is zero. This proves the bracket identity for (FK4), hence for arbitrary combinations by the product rule. In particular the coordinate derivatives commute.

Now adjoin free normal derivatives to $J$ as in [DL2](differential.md#dl2-normal-derivatives), with functions acting by the Taylor rule and tangential derivatives commuting with the normal ones. The left coefficient action is constant in the chosen frame on ambient charts, acting on $J$ through (FK2). Equation (FK4) gives (FK1) on $J$ by (DL2), and covariance gives it on the normal derivatives. To check gluing, transport $J$ by its bundle rule and send every normal word to the transformed differential word on the image of $J$. The defining relations on $J$ are multiplication by functions restricted to $O_F$, the coefficient action and the tangential equations. The last are exactly the equations forced by (FK1), independently of the chosen tangent minor by (FK4). The coordinate or operator frame change preserves them by (FL2) and the normal trace rule (DL2). The normal expansion has no other relations. Hence these maps glue, with inverse the reverse change. The same argument with a constant $P$-translation constructs the algebraic action and verifies its derivative first on $J$, then on all words.

This gives a coherent module $\mathcal C$ on the open supported on $O_F$, zero off that closed locus. Locally one generator of the line in (FK3) suffices since the residual algebra acts on the left by the regular action. It is simple for the combined actions of $\mathcal A,P$ and right $B'$. By [DL3](differential.md#dl3-fibre-over-a-transitive-orbit) a subobject is determined by a stabilizer-stable two-sided ideal of $B'$. The common stabilizer projects onto all of $G'$ by the paired frame, and $B'$ has no proper nonzero stable ideal by [Z1](trace.md#z1-central-projection-and-the-correct-ideal). This remains true when its two ordinary simple factors are exchanged.

## FK3. Coherent extension and the module at the fixed plane

Let $j$ be inclusion of $B(E,F)\ne0$. Take sections of $\mathcal C$ over the intersection with each chart of $X$, making $j_*\mathcal C$. This commutes with restriction on principal opens by the finite kernel diagram of [DL1](differential.md#dl1-extension-from-an-open). There is a $P$-stable coherent $\mathcal A$-submodule $\mathcal E\subset j_*\mathcal C$ restricting to $\mathcal C$.

Here are details because finiteness of the entire direct image would be an extra assertion. On projective charts choose a nonzero local section. Multiply by enough powers of a projective coordinate to obtain a nonzero section of a twist of the direct image. This is the extension argument of [FR4](flag-refinement.md#fr4-a-nonzero-section-on-the-fibre), valid for any module of compatible fractions by clearing finitely many overlap differences. Use the Plücker embedding and its natural $P$-action on line shifts. The section has finite-dimensional algebraic $P$-span by the product and kernel diagram of [FL4](flag-lift.md#fl4-global-sections-see-exactly-the-top). This argument uses the algebraic transport on the open and the line shift, with no finiteness of sections of the twist. Take the $\mathcal A$-submodule generated by the image of this span tensored with the inverse shift. The finite generating module of functions gives a compatible good filtration by order. The submodule is automatically stable under right $B'$. For each residual letter lift it to $Y\in\mathfrak p$ and solve for its right action by (FK1). Infinitesimal transport preserves the submodule by equivariance. Thus the restriction is all of $\mathcal C$ by simplicity. Also **every nonzero submodule of $\mathcal E$ restricts nontrivially to this open**, by the definition of $j_*$.

By FL4 the space $Z=\Gamma(X,\mathcal E)$ is a finite left $D$-module with the extra actions (FW4). If $Z=0$, [FL4](flag-lift.md#fl4-global-sections-see-exactly-the-top) already proves that $\mathcal E$ is invisible. Indeed the graded sections vanish over the top, and there the projection of the incidence is an isomorphism. On a principal open of the symbol base meeting the image only in the top, localizing the finite chart kernel gives all sections on this affine inverse image, so the local module there vanishes. If nonzero, choose $T_0$ and $M\subset Z$ by [FW3](largest-string.md#fw3-a-coefficient-module-on-both-sides). We compare with a module $\Delta_F(T_0)$ supported at the point $F$.

At $F$ give the normal kernel the left and right $B'$-actions of $T_0$ and the given action of $G'$ inflated to $P$. The trace on the tangent space of $X$ at $F$ is $-2h\operatorname{tr}_F Y$ by duality with $\mathfrak n$. Thus
$$
       \alpha(Y)|_{T_0}=L_{b'(Y_0)}-h\operatorname{tr}_F Y
                                  \qquad(Y\in\mathfrak p).
$$
The moving-plane shift $+h$ and normal trace $-2h$ give the required $-h$. This checks (FK1) for the stated action. Take all normal derivatives freely as in FK2, with no tangential variables. These sections over a chart through $F$ extend uniquely by zero elsewhere since every vector is killed by a power of the point ideal. The resulting equivariant identification is
$$
                 M\ \xrightarrow{\ \sim\ }\ \Gamma(X,\Delta_F(T_0)).
 \tag{FK5}
$$
Indeed the map from (FW3) is defined by the parabolic calculation. In an ordered product of opposite letters the term with that many normal derivatives uses the corresponding monomial in their tangent vectors at $F$. The latter are a basis since opposite maps are all graph tangents there. Other terms have fewer normal derivatives, with arbitrary coefficient letters allowed. Induction on the number of normal derivatives gives a bijection. The map is equivariant for $P$ and the right action by its definition on $T_0$ and covariance.

## FK4. Comparing the two evaluations

For nonzero $Z$ use (FK5) and the given inclusion $M\subset Z$ to form two evaluation maps
$$
           \Delta_F(T_0)\ \xleftarrow{\ e\ }\quad
           \mathcal L(M)=\mathcal A\otimes_D M
                      \ \xrightarrow{\ f\ }\ \mathcal E .
 \tag{FK6}
$$
On the tensor the right $B'$-action is that of $M$. The diagonal $P$-action differentiates as in (FK1) by cancellation in the balanced tensor. Thus both maps preserve the required actions. The first map is onto. The second has image restricting to all of $\mathcal C$ because it contains the nonzero sections from $M$, no nonzero submodule of $\mathcal E$ dies on restriction, and FK2 gives simplicity there.

The kernel of $e$ is invisible. To verify this put any good left word filtration on $M$, the sum filtration on $\mathcal L(M)$ and the image filtration on the point module. In a chart through $F$ the latter levels are exactly the levels of $M$ under (FK5) if the generating filtration is chosen as follows. Take a finite left $U'$-generating span in $T_0$ and apply ambient words of order at most $j$ to obtain $M_j$. Chart functions preserve $M_j$. Indeed on that span they act by evaluation at $F$, and commuting through a global letter produces just a function. By [FL1](flag-lift.md#fl1-the-algebra-and-the-normalization) this proves the assertion about the image filtration. It is zero on charts missing $F$. Consequently the graded point module pushed to the symbol base is precisely $\operatorname{gr} M$. One can see this directly on each level since its sections are supported set-theoretically at one point, with restriction to every neighbourhood of $F$ an isomorphism. In particular the assertion keeps nilpotents in the graded modules.

Over the top the source symbols of $e$ are $\operatorname{gr} M$ transported to the unique flag by [FL3](flag-lift.md#fl3-a-filtered-tensor-at-a-top-point) and [FR2](flag-refinement.md#fr2-coarse-and-fine-operator-maps). The target symbols there identify with the same module by the preceding calculation and the same flag isomorphism. The induced map is the identity on its generators $1\otimes m$ by (FK5). Taking the subspace filtration on the kernel proves the claim. This argument uses neither exactness of global sections nor an assumption that the global generators of $\mathcal E$ generate it as a sheaf.

Now take
$$
               \mathcal H_F=f(\ker e)\ \subseteq\ \mathcal E .
$$
Since $F$ is outside the open of FK1, the kernel there is the whole tensor and $\mathcal H_F$ restricts to $\mathcal C$. The module is coherent, equivariant, stable on the right, and invisible as an image of an invisible module. In the zero-section case take $\mathcal H_F=\mathcal E$ instead. Both constructions supply the same required restriction and absence of top symbols. One may always use on $\mathcal H_F$ the filtration induced from $\mathcal E$, with finite levels over chart functions and stable under $P$. It is good by Noetherianity and has the same reduced support.

For [#652](https://github.com/jiajunma/unipotentrepn/issues/652) use `BMSZ.AC.FlagLift.adjacent_planes`, `delta_comparison` and `invisible_extension`. The choice of a coherent extension is auxiliary. The next argument transports a single choice together with its full $P$-action. No family of choices for different planes is necessary.
