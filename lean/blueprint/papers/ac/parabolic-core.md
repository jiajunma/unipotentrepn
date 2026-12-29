# The full stable ideal of normalized parabolic induction

[AC companion](README.md) · [#538](https://github.com/jiajunma/unipotentrepn/issues/538) · [#545](https://github.com/jiajunma/unipotentrepn/issues/545) · [#284](https://github.com/jiajunma/unipotentrepn/issues/284) · [JAMS §9.6](https://doi.org/10.1090/jams/1082) · [Compatible fractions](projective-sections.md) · [Weak and strong signed coefficients](minors.md)

The **annihilator bound** in Proposition 9.5 can be proved before studying any individual signed multiplicity. In particular it needs no converse from graded support to annihilator variety. We prove a more precise statement. For the ordinary PBW filtration, the full-group saturation of the induced annihilator variety is the parabolic incidence image of the full-group saturation of the inducing annihilator variety. We first do the algebra, then evaluate the actual smooth sections. For just the upper bound use [HF1–HF4](frame-filtration.md) in place of the projective calculation of PJ1–PJ2 and omit PJ3 and PJ5.

## PJ1. A left ideal at each flag

Let $G$ be a complex general linear group or a full complex orthogonal or symplectic group. Use a flag of subspaces in the first case, of totally isotropic subspaces in the other two cases. Include all translates under the **full** group. Write $P$ for its stabilizer, $L$ for a fixed block diagonal Levi and $N$ for its radical of strictly upper triangular blocks with identity on the diagonal. Use the corresponding lower-case fraktur letters for Lie algebras and $\mathfrak n^-$ for the opposite radical Lie algebra. Allow direct products with the product flag. Put $U=U(\mathfrak g)$, $R=\operatorname{Sym}(\mathfrak g)$. For a proper $L$-stable two-sided ideal $J\subset U(\mathfrak l)$ form
$$
 \mathfrak a=\{v\in U(\mathfrak p):\bar v\in J\},\quad
 L_0=U\mathfrak a,\quad T=U/L_0,\quad
 K(J)=\bigcap_{g\in G}\operatorname{Ad}(g)L_0,\quad
 D=U/K(J),
 \tag{PJ1}
$$
where the bar kills the radical. The letter $K(J)$ denotes an ideal throughout this chapter. The compact group will have a subscript or its full name.

Order words in the opposite radical first, then the Levi and then the radical. By [PBW](cycles.md#b2-good-filtrations-and-the-symbol-module), $T$ is the vector space tensor product of $U(\mathfrak n^-)$ with $U(\mathfrak l)/J$, with the sum filtration. Indeed $U$ is a free right $U(\mathfrak p)$-module on the ordered opposite monomials, and a class is in level $i$ exactly when its coefficient at a monomial of length $d$ is in level $i-d$. This proves $[1]\ne0$. The left ideal $L_0$ is $P$-stable, since projection to $\mathfrak l$ intertwines the parabolic conjugation with its Levi projection. The intersection $K(J)$ is a proper $G$-stable left ideal. In each finite filtered step differentiate stability to get $[\mathfrak g,K(J)]\subset K(J)$. Subtract commutators from left multiples to see it is **two-sided**.

Let $Y=\operatorname{Spec}(\operatorname{gr}(U(\mathfrak l)/J))$ with its actual equations. Consider the incidence $\mathcal Z_J$ of $(x,gP)$ for $x\in\mathfrak g^*$ satisfying
$$
    (\operatorname{Ad}^*(g^{-1})x)|_{\mathfrak n}=0,\qquad
    (\operatorname{Ad}^*(g^{-1})x)|_{\mathfrak l}\in Y.
 \tag{PJ2}
$$
The coadjoint action uses $(\operatorname{Ad}^*(g)x)(Z)=x(\operatorname{Ad}(g^{-1})Z)$. At the original flag these are precisely the equations of $\operatorname{gr}T$ as a cyclic $R$-module, by the ordered basis above. The quotient is a polynomial algebra over $\mathbf C[Y]$ in the free opposite-monomial symbols. The equations are $P$-stable. Under ordinary matrix trace, the free coordinates are the entries of the strictly upper block. In the skew case a Levi variable $Z$ using ordinary trace on a linear block gives diagonal entries $Z/2,-Z^t/2$ on the paired blocks. Indeed their traces against $A,-A^t$ add to $\operatorname{tr}(ZA)$. The middle matrix is unchanged.

Use the regular frames in [G2](eigenflags.md#g2-the-family-before-any-rank-cutoff) for an isotropic plane. For a flag use the same chart for its largest plane and ordinary flag charts inside it. These latter charts are obtained by inverting the successive leading minors of a frame, clearing blocks above the diagonal by triangular column operations and normalizing diagonal blocks to the identity. The lower entries are free. A frame change on the large plane extends by the inverse transpose on its dual. Translates cover all flags and a finite subcover suffices by the finite homogeneous-coordinate presentation of [PS1](projective-sections.md#ps1-local-equations-and-sections). Over each such chart (PJ2) gives a product of the chart, $Y$ and an affine space. The transition on the fixed model is the indicated $P$-action. To check a polynomial identity in this action it suffices to check all complex group elements, by reducedness of the group in its matrix charts. This remains valid for coefficients in an arbitrary vector space by taking a basis of the finite coefficient span. Thus the ideals glue even for a nonreduced $Y$. In particular [PS1–PS3](projective-sections.md) apply over the affine base $\operatorname{Spec}R$.

## PJ2. The filtration given by all flags

Give $D$ the following auxiliary filtration $F$. For $u\in U$ form the family
$$
        \sigma_u(g)=[\operatorname{Ad}(g^{-1})u]\in T.
$$
It is regular on frames, satisfies $\sigma_u(gp)=p^{-1}\sigma_u(g)$ for the conjugation action on $T$, and has kernel $K(J)$ as a family. Say $[u]\in F_i$ if all values belong to $T_{\le i}$. This is well defined, exhaustive and zero below zero. The ordinary quotient PBW level $i$ is contained in $F_i$. The inequality is deliberately one-sided. Left multiplication by a letter takes $F_i$ into $F_{i+1}$, since on the chart it multiplies by that letter transported into the frame.

Taking the degree-$i$ part in $T$ gives a graded injection of $R$-modules
$$
                 \operatorname{gr}_F D
                \hookrightarrow
                 \Gamma(\mathcal Z_J,\mathcal O)
 \tag{PJ3}
$$
where the right side means exactly the compatible functions of PS1. For a word of degree $d$, the original section uses coordinates of $T_{\le d}$. The components above $i$ vanish as functions on every flag chart if they vanish at all its points, since the flag chart itself is reduced. Its class modulo $T_{\le i-1}$ is therefore a regular family of homogeneous degree-$i$ functions in the indicated coordinate ring, even with nilpotents in the coefficients. Conversely a zero family of these symbols puts all values in $T_{\le i-1}$. This proves injectivity, and evaluation of a letter at the transported matrix proves $R$-linearity. The class of $1$ goes to $1$.

By (PS3) the right side is finite over $R$. The polynomial ring is Noetherian, so the same holds on the left. This proves that $F$ is good. For completeness, finite homogeneous generators of the symbol lift to generators of all levels by induction on $i$. This gives finite-dimensional levels, even though $F$ was defined by an intersection over all flags. Also $F$ is preserved by conjugation. For the support we have
$$
 \operatorname{Ann}_R(\operatorname{gr}_F D)
     = \ker\big(R\longrightarrow\Gamma(\mathcal Z_J,\mathcal O)\big).
 \tag{PJ4}
$$
One inclusion follows from (PJ3), the other by applying the annihilator to the unit. This argument only uses a filtered **module** on the left. Multiplicativity of $F$ on $D$ is unnecessary.

In particular **any** closed bound on the incidence image bounds the ordinary PBW support. Each polynomial vanishing on the image is nilpotent on every chart by the Nullstellensatz. A single exponent suffices for that polynomial since the cover is finite. Apply (PJ4) and the common pieces of [B6](cycles.md#b6-independence-and-exact-sequences-for-pair-modules) to compare $F$ with the ordinary quotient filtration. This part needs no closed-image theorem.

Conversely the kernel in (PJ4) vanishes at every image point by evaluation. The image is closed by the homogeneous empty-fibre calculation in [G2](eigenflags.md#g2-the-family-before-any-rank-cutoff), which works for the equations of PS1. The comparison uses just two good filtrations of a left module, with compact equivariance optional. Their supports and lengths at every minimal prime of this support agree. In particular
$$
       V(\operatorname{gr}K(J))
          =\operatorname{image}(\mathcal Z_J\to\mathfrak g^*).
 \tag{PJ5}
$$
The right side is the saturation of the actual Levi support with a free radical block. The calculation includes flags from both components at a maximal isotropic dimension in even orthogonal type.

## PJ3. A local length bound for the ideal

Here is a useful strengthening. Suppose an open $G$-orbit $\mathcal O$ in the image has the following properties.

* The Levi equations are reduced near the Levi points of every flag over $\mathcal O$.
* There are $a$ flags over any $e\in\mathcal O$, with zero vertical tangent at each for (PJ2).

Then the length of $\operatorname{gr}_{\rm PBW}D$ at the generic point of each component of $\mathcal O$ lies between $1$ and $a$. To justify this, use [G5](eigenflags.md#g5-elementary-local-algebra-for-the-projection) at $e$. The proof of its first assertion by cutting the projective cone with a hyperplane applies also with nilpotents. On a base open, one affine chart contains the entire incidence and its algebra is a finite $R$-module there. It equals the localized compatible functions by PS1. Over $e$ its quotient is a finite-dimensional algebra with $a$ local factors. In each, zero vertical tangent says that the maximal ideal is its own square, hence zero by Nakayama. Thus the fibre dimension is $a$.

The incidence is reduced near each point of this fibre by the chart product in PJ1. For the product, localize a polynomial algebra over the reduced Levi ring. A reduced ring injects into the product of its prime quotients, so the polynomial extension is reduced. Shrink the base around $e$ to remove the remaining support of the nilradical. Indeed it is a finite module there and is zero after localization at the base point, as one sees by testing all maximal ideals above it in the finite algebra. Equivalently the support is a closed projective incidence with empty fibre there. The radical ideal of the image now kills the section module. Also $a$ generators of its fibre lift to generators on an open by Nakayama and finiteness. At a generic point of an image component meeting this open, the section module is thus a vector space of dimension at most $a$ over that component's function field. Use (PJ3) and [the filtration comparison](cycles.md#b6-independence-and-exact-sequences-for-pair-modules) to obtain the bound. The lower bound follows from (PJ5).

In particular let $B$ be a $G$-stable quotient of $D$ with the same support in the ordinary quotient PBW filtration. If $a=1$, both $\operatorname{gr}_{\rm PBW} D$ and $\operatorname{gr}_{\rm PBW} B$ equal the reduced orbit ring **locally in the ambient space** at every top point. In fact the map of ordinary quotient filtrations is strict. At each minimal prime in question the two cyclic quotient rings have length one, and are the residue field there. The quotient of the radical ideal by the defining ideal is finite and vanishes at each such generic point. Its support is closed and $G$-stable. If it met $\mathcal O$ it would contain the entire orbit and hence those generic points. This proves the assertion. The extra hypothesis on reducedness at the Levi point matters. Over a nonreduced base even an identity map can have zero vertical tangent and length greater than one in the ambient ring.

## PJ4. Evaluation for the normalized real action

Take a real group and a parabolic of [C1](compact.md#c1-the-actual-groups), including the actual covers. The argument also works for flags whose complexifications are the flags of PJ1. Use the model [C3](compact.md#c3-compact-finite-normalized-sections) of all smooth sections with
$$
 F(gp)=\tau(p)^{-1}F(g),\quad
 \tau(p)=|\det_{\mathbf R}(\operatorname{Ad}(p)|_{\mathfrak n_{\mathbf R}})|^{1/2}
                   \sigma(p),\qquad
 (\Pi(h)F)(g)=F(h^{-1}g).
$$
Here $\sigma$ is the nonzero given smooth Levi action inflated through the parabolic. Its infinitesimal normalization is
$$
           d\tau(Y)=d\sigma(Y)+\rho_{\mathfrak n}(Y),\qquad
    \rho_{\mathfrak n}(Y)=\tfrac12\operatorname{tr}_{\mathfrak n}
                                                (\operatorname{ad}Y).
 \tag{PJ6}
$$
The trace is the complexification of the real trace. Write $S$ for the antipode, negating letters and reversing words. Let $J$ be **any** proper $L$-stable ideal contained in $S(\operatorname{Ann}_{U(\mathfrak l)}\tau)$. For $Y\in\mathfrak p$ differentiation gives
$$
 \operatorname{ev}_1\Pi(Y)=d\tau(Y)\operatorname{ev}_1 .
$$
Indeed for a real letter use $F(\exp(-tY))=\tau(\exp tY)F(1)$ and then complexify. Iterate for parabolic words. Therefore the **right** ideal $S(L_0)=S(\mathfrak a)U$ is killed by all evaluations at the identity. Translating the section to evaluate at $g$ replaces the word by $\operatorname{Ad}(g^{-1})u$. Full stability of $K(J)$ and commutation with $S$ yield
$$
                  S(K(J))\ \subseteq\ \operatorname{Ann}_U\Pi .
 \tag{PJ7}
$$
The matrix action of every real element is in $G$, and all lifts of one matrix act by the same adjoint transformation. This argument uses no integration of the Levi representation to the whole complex group.

Thus (PJ5) bounds the induced annihilator variety by the incidence. On symbols $S$ acts by $(-1)^j$ in degree $j$, which fixes a homogeneous ideal. Replacing the inducing action by its normalization is also harmless for symbols. Translation of each letter by $\rho_{\mathfrak n}(Y)$ defines a filtered automorphism since the character kills brackets, and its associated graded is the identity. The translation commutes with Levi conjugations by invariance of trace. Both statements apply to an entire joint action with a common covering kernel.

## PJ5. The converse by prescribing a finite jet

Write $I_\tau=\operatorname{Ann}_{U(\mathfrak l)}\tau$. First use $I_\tau$ itself, with no stability assumed. Let $\mathfrak b$ be its preimage in $U(\mathfrak p)$. We claim
$$
       \{u:\operatorname{ev}_1\Pi(u)F=0\text{ for every }F\}
                              =\mathfrak b U .
 \tag{PJ8}
$$
Expand uniquely $u=\sum_\alpha b_\alpha X^\alpha$ with parabolic coefficients on the left, and ordered monomials in a real basis of $\mathfrak n^-_{\mathbf R}$ on the right. The right side consists exactly of expansions with $b_\alpha\in\mathfrak b$. Given an order $h$, the vectors
$$
           \operatorname{ev}_1\Pi(X^\alpha)F,\qquad |\alpha|\le h
$$
can be specified independently in the inducing space. For a proof, use the opposite exponential chart $v\mapsto\exp(v)P_{\mathbf R}$ at the original flag and its frame lift. Multiplication by the parabolic is a local coordinate map by the direct-sum derivative. In the lifted chart $\Pi(X_i)$ is a first-order operator with vector-field part the derivative of the chart coordinate of $\exp(-tX_i)\exp v$ and order-zero part given by the parabolic action. At $v=0$ its vector-field part is $-\partial_i$. Composing $|\alpha|$ operators has highest term $(-1)^{|\alpha|}\partial^\alpha$ at $0$, with all other terms using fewer derivatives of the section. Thus one prescribes ordinary derivatives successively by order. Take the resulting finite Taylor polynomial with vector coefficients, multiply by a smooth bump equal to one near zero with support compactly inside the chart, and extend by parabolic covariance and zero. Such a bump is obtained from $\exp(-1/t)$ for positive $t$, zero otherwise, using two concentric balls. This also works on a local lift to a covering group. If the opposite space is zero, evaluation alone suffices. Applying these tests one at a time proves (PJ8).

For a two-sided ideal $I$ acted on by a full matrix group $H$ write $I^{[H]}=\bigcap_{h\in H}\operatorname{Ad}(h)I$. Now take $J=S(I_\tau^{[L]})$. For any $u\in(\operatorname{Ann}\Pi)^{[G]}$ every complex conjugate belongs to the left side of (PJ8), since every such conjugate annihilates the representation. Intersect first over all further Levi conjugations. The PBW expansion over the parabolic on the left shows that extension to a right ideal commutes with these intersections, even for an infinite family. Each coefficient must lie in every translated $\mathfrak b$. The intersection is exactly the preimage of $I_\tau^{[L]}$. Hence every complex conjugate of $u$ belongs to $S(L_0)$. Combining with (PJ7) gives
$$
                (\operatorname{Ann}\Pi)^{[G]}
                        = S\big(K(S(I_\tau^{[L]}))\big).
 \tag{PJ9}
$$
No density of real components in the disconnected complex group is needed. The full cores on the two sides account for possible missing components.

The support of either core is the union of the full translates of the original annihilator variety. By [P2](annihilator.md#p2-the-actual-special-fibre) each ideal has only finitely many translates, since the connected part fixes every two-sided ideal, and the initial-product proof in [P7](annihilator.md#p7-passage-to-a-full-pair-and-to-extensions) works for this finite intersection. Equations (PJ5)–(PJ9) give the stated **equality** of saturated annihilator varieties. For the interpretation on compact-finite vectors use [V1–V2](passage.md). A differentiated word is continuous on these smooth representations and thus vanishes if it vanishes on the dense compact-finite part. In the other direction compact-finite vectors are preserved by Lie words by covariance and finite adjoint spans. This proves equality of the two annihilators being used. One can apply this comparison just to the differentiated compact-finite action on sections since the smooth section derivatives are continuous in the chart topology of C3.

## PJ6. The entire extension in Proposition 9.5

Let $X$ be the compact-finite module of the smaller group with complex Lie algebra $\mathfrak g'$. In JAMS 9.5 the given representation extends to the Levi and the nilradical acts trivially. Keep $\kappa$ equal to the **complex** dimension of the isotropic subspace. The differentiated commuting factor $\mathfrak{gl}_\kappa$ acts through a finite-dimensional algebra. Indeed the finite sum of smaller compact isotypes generating $X$ in [C2](compact.md#c2-compact-coefficients-multiplicities-and-the-levi) is finite dimensional and preserved by the linear factor. Restriction to it is injective on the algebra of commuting operators by generation and, on the smooth space, by density and continuity [C8](compact.md#c8-analytic-and-covering-details). This proof allows nonscalar actions and a shared central sheet.

Write $X_{\rm ann}$ for the ordinary annihilator variety of the smaller action. Then the annihilator variety of the **joint** Levi action is
$$
                         \{0\}\times X_{\rm ann}.
 \tag{PJ10}
$$
The inclusion in this set follows by using both separate annihilators. For the linear one the quotient is finite dimensional and its positive-degree symbols are nilpotent. For the converse let $D_L$ be the joint image algebra, with its ordinary joint quotient filtration. Its symbol is a finite module over $\operatorname{Sym}(\mathfrak g')$ alone, by the separate linear relations just used. Thus it has a good filtration as a left $U(\mathfrak g')$-module. The smaller image algebra is a submodule, so the intersection filtration is good by Noetherianity, with symbol included in that of $D_L$. Its support over the smaller ring is $X_{\rm ann}$ by [B6](cycles.md#b6-independence-and-exact-sequences-for-pair-modules). To compare points, over a smaller maximal ideal a nonzero fibre of the finite symbol algebra has a maximal ideal, and the linear variables must all evaluate to zero. This proves the reverse inclusion. The same formula holds after the normalization in (PJ6) and with both varieties fully saturated.

Here are three applications with different inputs.

1. **Annihilator bound.** If $X_{\rm ann}\subset\overline{\mathcal O'}$ as assumed in 9.5, the upper inclusion of (PJ10), (PJ7) and [the matrix calculation (HF4a)](frame-filtration.md#hf4-the-filtration-on-the-common-quotient) place the induced annihilator variety in the closure of the saturation of $\{0\}\times\overline{\mathcal O'}$ with arbitrary radical block. The fixed-flag inequalities of [I2](insertion.md#i2-complex-bounds-and-attainment) put it in $\overline{\mathcal O_2}$ for (I), for every $\kappa>0$ of the allowed parity. The statement also holds for zero input. For $\kappa\ge c'_2$ these are the columns of 9.5. This argument uses only the forward implication from the bound to a bound on any good symbol [P1](annihilator.md#p1-the-precise-statement), when the latter is wanted.
2. **The inclusion before a cutoff.** To replace the source annihilator by the original support on the compact slice, use [P7](annihilator.md#p7-passage-to-a-full-pair-and-to-extensions) on the **source**. It suffices to identify the closures of the full saturations of the two supports. Adjoining a free radical block and saturating under the full target group gives the same closure if one first saturates the source by its full isometry group, which occurs in the fixed Levi. Indeed each translate on the middle extends by the identity on the end blocks. Taking a product with an affine space and applying fixed conjugations send the closure into the closure of the resulting union by polynomial continuity. Now apply P1 on the target. This proves [SupportInclusion](../../../CombUnipotent/LeviExtension/InducedBound.lean) since [the joint symbol comparison](../../../CombUnipotent/LeviExtension/Saturation.lean) sets precisely the linear coordinate equal to zero. It includes [the scalar case](../../../CombUnipotent/Analysis/IntegralCycleFamilyParabolicVariety.lean). The original support may contain several incomparable shapes. Alternatively [Y7](minors.md#y7-comparing-the-actual-representations) proves this inclusion by specializing symbols without P7 on either side.
3. **Equality after saturation.** With (PJ8)–(PJ10) and P7 on both sides, the closure of the full complex saturation of the induced compact symbol is exactly the closure of the incidence image with the **actual** source compact symbol and arbitrary upper block. At no point did we choose an irreducible constituent or discard a component of a full group.

The alternative via (PJ4) proves the same upper bound by projective sections.

For the actual signed AC, use [C7](compact.md#c7-identifying-both-axes), [Y1–Y7](minors.md) and [I5](insertion.md#i5-lengths-and-checks) for the weak coefficients and retain [R2](stabilizer.md#r2-why-the-diagonal-subgroup-suffices) for the strong class. A length at a complex prime of the ideal in PJ3 is a different quantity. For example, if we replace the inducing representation by two copies of itself, the annihilator stays the same while the weak and strong induced cycles double. When the whole Levi is allowed to be infinite dimensional with no smaller finite-length restriction, (PJ2) still uses both of its matrix blocks. In general use [LA5–LA7](levi.md) for the AC in this setting.

For a port use `BMSZ.AC.ParabolicCore.stable_core`, `symbol_sections` and `incidence_bound` for PJ1–PJ3, then `kills_normalized_induction` at (PJ7). The extra targets of [#545](https://github.com/jiajunma/unipotentrepn/issues/545) are `identity_jets`, `induced_core_eq` and `saturated_induced_variety`. The word side and the filtration comparison should be proved before using any orbit inequalities.
