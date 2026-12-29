# Every top fibre satisfies the admissibility equation

[AC companion](README.md) · [#445](https://github.com/jiajunma/unipotentrepn/issues/445) · [#444](https://github.com/jiajunma/unipotentrepn/issues/444) · [JAMS (4.8), (4.9) and 5.3](https://doi.org/10.1090/jams/1082) · [The admissible characters](marks.md)

Let $M$ be any finitely generated pair module killed by $I_\lambda$ at a good parameter of one of the six types. Keep the full compact group and impose genuineness in type $M$. Use any good compact-stable filtration and write $P=\operatorname{gr}M$. On each top signed orbit $F$ of the BV shape we prove that $P$ has only its reduced layer. At $e\in F$ the entire fibre $P(e)$ satisfies
$$
       d_{P(e)}(Y)=
          \tfrac12\operatorname{tr}(\operatorname{ad}Y\mid\mathfrak k_e)
                         \operatorname{id}_{P(e)}
           \qquad(Y\in\mathfrak k_e).
 \tag{OF}
$$
This implies that the coefficient is a sum of admissible lines with nonnegative integral multiplicities. No assumption is made that $M$ comes from a painting. For a nonzero $M$ at least one such line occurs by [HC4](identification.md#hc4-unconditional-tests-for-arbitrary-members). The question of multiplicities will be treated separately.

## OF1. Equations on the compact slice

Let $\theta$ be the complex linear Cartan involution. On the skew Lie algebra take $a=-\theta$, so its fixed space is $\mathfrak p$ and it negates $\mathfrak k$. View a letter $Y$ also as the linear function $x\mapsto\operatorname{tr}(xY)$. The trace form is $\theta$-invariant and nondegenerate on both eigenspaces. The equations for this fixed space are therefore precisely the letters of $\mathfrak k$. The group $G$ is the full complex isometry group. The signed orbits use $K$ from [B1](cycles.md#b1-three-actions-and-two-supports), including the covering kernel.

Work in the local ring of the reduced orbit $\mathcal O$ at $e$. This is a smooth point, with tangent space $[\mathfrak g,e]$. For an elementary chart choose a vector space complement to the infinitesimal centralizer, conjugate $e$ by its Cayley matrices, and project onto tangent coordinates in the ambient skew algebra. The derivative on these coordinates is invertible. Conversely every deformation over a finite local algebra reducing to $e$ and satisfying the orbit equations has split power ranks by the invertible minors and vanishing higher minors. The chain construction of [Y2](minors.md#y2-why-exact-ranks-over-the-ring-suffice), omitting the grading, gives a conjugating isometry equal to one modulo the maximal ideal. Factor it uniquely as the chosen complementary Cayley matrix times the Cayley matrix of a centralizing direction. In Cayley coordinates the product has derivative the sum of the two directions. Inversion by successive homogeneous terms gives the factorization. Thus the chart gives a power series ring on completion by passage through the finite maximal-ideal quotients.

The involution $a$ preserves $\mathcal O$ since the powers have the same ranks. The $\pm1$ tangent spaces of $a$ at $e$ are $[\mathfrak k,e]$ and $[\mathfrak p,e]$ respectively. Their dimensions agree, by transposition of the two bracket maps using trace. Denote this common dimension by $m$. Choose letters $Y_1,\ldots,Y_m$ of $\mathfrak k$ whose images form a basis of $\mathfrak k/\mathfrak k_e$. The differentials of their functions form a basis dual to the negative tangent space, in the sense of a perfect pairing. Indeed a compact letter $Y$ pairs with $[X,e]$ by $\operatorname{tr}(X[e,Y])$, and the trace pairing on $\mathfrak p$ is nondegenerate. Complete them by $m$ letters from $\mathfrak p$ dual to the positive tangent space. After subtracting their values at $e$, these functions are formal parameters by the invertible derivative. The involution negates the first $m$ parameters and fixes the others.

Every other compact letter is odd under $a$ and thus belongs to the ideal of the first $m$ parameters in the power series ring. The quotient by this ideal is itself a power series ring. Passing back to the local ring by [G5](eigenflags.md#g5-elementary-local-algebra-for-the-projection) proves both generation by $Y_1,\ldots,Y_m$ and reducedness of the quotient by the compact letters. This quotient is locally the orbit $F$, because its point set on the prescribed graded rank open is $F$ by [B3](cycles.md#b3-orbits-and-their-equivariant-bundles).

Now [OC4](isometry-chain.md#oc4-smoothness-just-above-the-top) identifies the PBW ring with the reduced orbit ring here. The compact letters kill $P$ in degree one by stability of the filtration. Consequently the reduced slice ideal kills $P$ locally at $e$. This holds at every top point. Equivariance on the orbit makes the restriction locally free, as in [B4](cycles.md#b4-the-associated-cycle-and-its-additivity). In particular no higher nilpotent layer at this orbit is being discarded in (OF).

## OF2. A relation of one lower PBW degree

The linear map $a$ induces an algebra anti-involution $\iota$ of $U(\mathfrak g)$ by reversing products and applying $a$ to the letters. Indeed it takes a bracket to minus the bracket of the images. It descends to $B=U(\mathfrak g)/I_\lambda$. On the full invariant center it acts trivially by [O3](oscillator.md#o3-the-intersection-in-the-weyl-algebra), since the antipode fixes the even trace generators and $\theta$ is induced by an isometry. Also it permutes the proper stable ideals over that central kernel. Hence it fixes the greatest one. On PBW symbols it acts by $a$, so the symbol at $e$ of any $\iota$-odd element is zero, in every degree in which the symbol is defined.

Fix $Y\in\mathfrak k_e$. There are homogeneous polynomials $h,a_i$ of the same degree $b$, all invariant under $a$, such that
$$
     h(e)\ne0,\qquad hY-\sum_{i=1}^m a_iY_i\in\operatorname{gr} I_\lambda .
 \tag{OF2}
$$
Indeed the generation just proved and the local PBW equality give the relation after clearing a denominator nonzero at $e$. The ideal is homogeneous and $\iota$ preserves it on symbols. Extract a degree with nonzero denominator value and replace each coefficient by its even part under $a$, since all the letters in the relation are odd. Differentiating (OF2) on $\mathcal O$ gives $a_i(e)=0$ for every $i$. Here all compact letters vanish at $e$, $dY$ is zero on the tangent space since $Y$ centralizes $e$, and $dY_i$ are independent.

For a polynomial $p$ write $\widehat p$ for its PBW symmetrization in $B$. The following element belongs to filtration degree **at most** $b$ by (OF2).
$$
           W=\tfrac12(\widehat hY+Y\widehat h)
                 -\tfrac12\sum_i(\widehat a_iY_i+Y_i\widehat a_i).
$$
Symmetrization commutes with the involution on symbols. Thus $\iota(W)=-W$ and its degree-$b$ symbol vanishes at $e$. Apply $W$ to a filtered vector representing a homogeneous symbol $v$. On $P$ the action of order $b$ is multiplication by that symbol. On the other hand commute each compact letter to the right. This costs only its derivative on the coefficient, since commutator by $Y$ is the differential $D_Y$ of the action on polynomials, including after symmetrization. The compact letter on the far right acts on $P$ in degree zero by the infinitesimal compact action. Therefore evaluation of the order-$b$ equality at $e$ gives
$$
    0=h(e)d_{P(e)}(Y)v(e)
                 -\tfrac12\sum_i(D_{Y_i}a_i)(e)v(e).
 \tag{OF3}
$$
We used $D_Y h(e)=0$, $a_i(e)=0$ and the fact that only the stabilizer letter $Y$ itself needs to act on the fibre. The values $v(e)$ span that fibre.

## OF3. Computing the sign

On functions of the orbit the vector field $D_Y$ at $x$ differentiates along $-[Y,x]$, since group elements act by pullback through the inverse. On $F$ the following equality of vector fields holds near $e$.
$$
               hD_Y=\sum_i a_i D_{Y_i}.
$$
At $x$ it follows by differentiating (OF2) in all directions $[X,x]$ of $\mathcal O$. The compact letters vanish at $x$, and the trace identity in OF1 then gives the asserted equality of tangent vectors. The left field vanishes at $e$ and its linearization on $T_eF$ is $-h(e)\operatorname{ad}Y$. The right field has linearization the sum of maps $u\mapsto da_i(u)D_{Y_i}(e)$, with trace $\sum_i(D_{Y_i}a_i)(e)$. By the stabilizer-equivariant identification $T_eF\simeq\mathfrak k/\mathfrak k_e$ and the vanishing adjoint trace on $\mathfrak k$ we obtain
$$
       \sum_i(D_{Y_i}a_i)(e)
           =-h(e)\operatorname{tr}(\operatorname{ad}Y\mid\mathfrak k/\mathfrak k_e)
           = h(e)\operatorname{tr}(\operatorname{ad}Y\mid\mathfrak k_e).
$$
The adjoint trace on $\mathfrak k$ is zero because its operators are skew for the nondegenerate trace pairing. Substituting into (OF3) proves (OF), including when $m=0$.

## OF4. Splitting with the grading retained

The proof of [M1](marks.md#m1-why-the-marks-classify-the-lines) applies to the entire fibre in (OF). Its argument only assumes a scalar differential until the last assertion of dimension one. After dividing by the possible genuine correction, the unipotent kernel acts trivially. Every general linear primitive factor acts by a fixed determinant power, every symplectic factor trivially, and the remaining actions factor through commuting involutions. Thus the fibre is a direct sum of admissible lines. In particular all subrepresentations split. This uses the full stabilizer and gives actual representations even when the orbit is disconnected.

We need the same splitting for homogeneous subbundles. Let $s\in\mathbf C^\times$ act on degree $j$ of the symbol by $s^j$, so that on points it acts by $e\mapsto s^{-1}e$. In the chain basis of G1 let $b(t)$ have weight $2i-d+1$ on $e^i M_d$. This is a graded isometry because the nonzero form pairs have indices summing to $d-1$. It conjugates $e$ to $t^2e$. Replacing $t$ by $t^2$ gives a lift $\tilde b(t)$ into $K$, also on the double cover by taking the appropriate monomial square root of the determinant. The extended stabilizer
$$
   H_e^+=\{(k,s)\in K\times\mathbf C^\times:
                                    kek^{-1}=se\}
$$
is generated by $K_e$ and $(\tilde b(t),t^4)$, since fourth powers are surjective. The latter torus commutes with the section on primitive factors of M1. Its conjugation preserves the kernel that acts trivially, and the covering sign is central. Thus each $K_e$ character space is preserved. Split it into integer weights for the added torus by Laurent coefficients. This gives a direct sum of lines for the extended stabilizer. In particular a homogeneous quotient onto such a line on $F$ admits a homogeneous equivariant section by B3. The transporter formula in B3 works for the additional torus as well, because an intertwiner at the point respects the full extended stabilizer.

Two extended lines agreeing on $K_e$ differ by an integral grading shift. Their ratio is trivial on $K_e$, so its restriction $t^a$ to the displayed torus is trivial for $t^4=1$. Hence $4\mid a$ and the ratio is the character $s^{a/4}$ of the second factor. At the zero orbit the same argument uses $b=1$. The division by four occurs only for a **ratio**. A genuine line itself need not have this divisibility.

For [#445](https://github.com/jiajunma/unipotentrepn/issues/445) use `BMSZ.AC.OpenFibre.reduced_layer`, `half_trace`, `admissible_expansion` and `graded_splitting`. The splitting applies to every new compact-stable good filtration on the same module. This last quantifier will allow successive changes of filtration in [#446](https://github.com/jiajunma/unipotentrepn/issues/446).
