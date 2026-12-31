# The algebraic unitary step and its actual orbit line

[AC companion](README.md) · [#407](https://github.com/jiajunma/unipotentrepn/issues/407) · [#405](https://github.com/jiajunma/unipotentrepn/issues/405) · [#363](https://github.com/jiajunma/unipotentrepn/issues/363) · [JAMS pp. 90–92](https://doi.org/10.1090/jams/1082) · [A08](../../../../papers/BMSZ_correction.tex#L83) · [The two tensor conventions](../../src/chapters/fock_covariance.tex)

We first determine the algebraic quotient without assuming any analytic nonvanishing or classification theorem. At a maximal-rank product the smaller moment coordinates are a subset of explicit polynomial coordinates after one minor is inverted. This gives equality on arbitrary ideal layers. The result will also give an upper bound for each smooth quotient.

## AH1. The convention, including both compact groups

Let $V$ and $W$ be complex Hermitian spaces of signatures $(p,q)$ and $(r,t)$, dimensions $N$ and $n$ with $N\ge n$ and $k=N-n$. Use Hermitian forms linear in the first argument. Put $S_V=1\oplus(-1)$ and likewise for $W$. The whole real symplectic space is
$$
      E=\operatorname{Hom}_{\mathbf C}(W,V)
         \simeq V\otimes\overline W,\qquad (g,h)Z=g Z h^{-1},
$$
with the tensor form and the imaginary-part law of p. 91. In signature bases the identification uses $\bar w\mapsto (u\mapsto (u,w)_W)$, including its sign. We tensor the oscillator with the given representation of the smaller group. Use the determinant cover at $V$ if $n$ is odd, at $W$ if $N$ is odd. Require the genuine character on a covered input. Write $K_V,K_W$ for the actual compact complexifications and $K_V^m,K_W^m$ for the matrix quotients.

Here are the polynomial realization and normalizations. Use Weyl letters $z_{ia}$ for the basis of $E$ and $d_{ia}$ for the dual basis with
$$
 [d_{ia},z_{jb}]=\delta_{ij}\delta_{ab}.
$$
The two sets separately commute. On a pair of equal signs use $z$ as creation and $d$ as differentiation. On unequal signs use $d$ as creation and $-z$ as differentiation. These are coordinates on the underlying mixed polynomial space. To check the sign, on a positive complex line the two real directions $1,i$ have commutator $-2i$ at the given central character. They can be written $\sqrt2\,\partial_u,-\sqrt2\,i u$ on the real Schwartz line. The $+i$ direction for multiplication by $i$ is the combination of the first minus $i$ times the second, a multiple of $\partial_u-u$. It is creation on the Gaussian. Reversing the Hermitian sign interchanges the roles. Normalizing dual pairs to commutator one gives the displayed Weyl conventions. More intrinsically, in the complexification the holomorphic half is $E$ and the opposite half identifies with its dual by the form, with sign at each site. The sign in this dual identification is necessary for the uniform bracket.

On matrix units the two Lie actions are
$$
 \begin{aligned}
 L_{ij}&=\sum_a z_{ia}d_{ja}+\tfrac n2\delta_{ij},\\
 R_{ab}&=-\sum_i z_{ib}d_{ia}-\tfrac N2\delta_{ab}.
 \end{aligned}
 \tag{14}
$$
Indeed symmetrize the indicated products. Their brackets on the letters are exactly the left and the negative right actions. Bracketing the products gives the two matrix Lie laws and mutual commutation. The [matrix-unit proof](../../../CombUnipotent/AC/HomUnits.lean) sums the two normal contractions. The row and column contractions in the mixed bracket both equal $z_{ib}d_{ja}$. This proves commutation in the [same Weyl algebra](../../../CombUnipotent/AC/HomOperators.lean). These are the actual oscillator differentials. To check the scalar, use [V3–V4](passage.md#v3-the-polynomial-image-in-the-actual-oscillator) for the whole real symplectic space. The symmetrized quadratics have the required commutators and Lie law. Any difference on the Gaussian polynomials commutes with Heisenberg directions, hence sends the joint annihilator vacuum to a multiple of itself and is the same multiple on all words applied to the vacuum. This argument holds for images in Schwartz space as well, since the equations $(\partial_u+u)f=0$ in every coordinate leave just that line. The resulting scalar vanishes on brackets. The symplectic algebra is spanned by brackets, since the root directions are brackets with diagonal elements and the diagonal units come from opposite one-coordinate directions. This also proves the assertion for central directions in the two general linear subalgebras. The empty symplectic space has zero differential.

Let $X$ be the dual of the creation space. Its points are
$$
     (A:W\to V,\ B:V\to W),\qquad
     S_V A=-A S_W,\qquad S_W B=B S_V .
$$
The entries of $A$ pair with the unequal-sign $d$'s and those of $B$ with the equal-sign $z$'s. Thus the polynomial representation, including its compact law, is $\mathbf C[X]\otimes\chi$. The character $\chi=\chi_V\chi_W$ is
$$
 \chi_V=(\det g_+/\det g_-)^{(r-t)/2},\qquad
 \chi_W=(\det h_-/\det h_+)^{(p-q)/2}.
 \tag{15}
$$
The $1/2$ powers mean $z_V/\det g_-$ and $z_W/\det h_+$ on the respective determinant covers of [A1](linear.md#a1-the-four-matrix-pairs). The exponents use these roots only where needed. To see this, act on the vacuum by (14), using $zd=-d\partial_d-1$ at an unequal site. The character is the square root of the determinant on the creation space, with differential $-\tfrac12\operatorname{tr}_X$. The compact action on polynomial generators follows from covariance. The ambient compact cover is the determinant square root on the creation space by the one-coordinate rotation of the Gaussian, or by the polar lifting argument in C8. The product of the two expressions (15) gives its compact lift. Positive polar contraction extends the lift of the homomorphism to the real groups. Explicitly retract each factor to the compact part and lift its image path from the specified compact lift. The homomorphism defect lies in the two-point kernel, is continuous and equals one on the compact product meeting each component. Use the two-point cover of the zero space with its sign and the same formula for the pullback. In particular when $n=0$ and $N$ is odd the seed on the small side must cancel the genuine character. This fixes the sheet even at a zero-dimensional group.

The [two substitution actions](../../../CombUnipotent/AC/HomOperatorsCompact.lean) use columns of the matrix on polynomial generators. Acting on $z$ uses the original matrix and acting on $d$ uses its dual, even where $z$ is negative differentiation. Contracting the paired indices proves [commutation with the opposite enveloping algebra](../../../CombUnipotent/AC/HomCommutation.lean). The compact projection respects the two signs by comparing the ordinary and signed adjoint equations. Thus [both joint quotients for a painting](../../../CombUnipotent/AC/HomCompactPainting.lean) have the required central character given the input character, for **any** scalar twist on the smaller compact group. This argument applies to zero quotients. [The cover bits](../../../CombUnipotent/AC/HomParity.lean), [block determinants and phase](../../../CombUnipotent/AC/HomBlockCover.lean), and [integral exponents](../../../CombUnipotent/AC/HomRatio.lean) are verified separately. The identification with the vacuum character in (15) is tracked in [#677](https://github.com/jiajunma/unipotentrepn/issues/677).

For noncompact directions the terms of degree increase two in (14) are multiplication by the linear tests for
$$
       x=AB,\qquad -y=-BA.
 \tag{16}
$$
For instance $L_{ij}$ contributes $\sum_a B_{ai}A_{ja}$, the trace pairing with $E_{ij}$. The mixed entries in the other order differentiate twice. The smaller **input** has symbol $+BA$ after imposing its diagonal Lie relation. The action on points is $(A,B)\mapsto(gAh^{-1},hBg^{-1})$.

The [trace pairing](../../../CombUnipotent/AC/HomTraceUnit.lean) selects $E_{ij}$ by testing the $ji$ entry. On a homogeneous polynomial of degree $d$ the [target remainder](../../../CombUnipotent/AC/HomTargetTop.lean) and [source remainder](../../../CombUnipotent/AC/HomSourceTop.lean) after subtracting the signed multiplication operators have degree at most $d$. These estimates are verified for every linear functional, with both half traces retained in the operators. They give the two leading terms needed for [#687](https://github.com/jiajunma/unipotentrepn/issues/687).

## AH2. Polynomial invariants and the filtered upper bound

We give the invariant calculation explicitly, as it is useful again for the packet upper bound. If $D$ is a complex space, the invariants of a tensor product of copies of $D,D^*$ vanish unless the two numbers agree, by scalar matrices. In the balanced case they are spanned by the contractions for permutations. Indeed they identify with the commutant of $\mathrm{GL}(D)$ on $D^{\otimes j}$. The commutant of permutations on that tensor power is the symmetric subspace in $\operatorname{End}(D)^{\otimes j}$, spanned by $a^{\otimes j}$ by taking mixed coefficients of tensor powers of sums. These coefficients lie in the span by polynomial interpolation. One can use only invertible $a$ by interpolating $a+s1$. Taking the commutant once more gives the span of permutations. For this last assertion split the finite-group action by a unitary form as $\bigoplus_i T_i\otimes M_i$ with inequivalent simple $T_i$. Its commutant is $\bigoplus_i 1\otimes\operatorname{End}(M_i)$ by the eigenvalue argument and its double commutant is $\bigoplus_i\operatorname{End}(T_i)\otimes1$. The latter is spanned by group matrices by coefficient orthogonality, using the individual matrix entries as averaging weights. This proof includes $j=0$, and zero tensor spaces are immediate.

Apply this to polynomial powers by taking tensor lifts and averaging, separately for each of the two small graded spaces. The invariants of $\mathbf C[X]$ under $K_W^m$ are generated by the entries of $AB$. Indeed the only indices contracted are at $W_\pm$. For any finite auxiliary rational representation $D_0$, the invariants of $\mathbf C[X]\otimes D_0$ are finite over that ring. One proof works for the cover too. Generate the $\mathbf C[X]$-submodule spanned by all invariant vectors by finitely many of those vectors, by Noetherianity. Average the scalar coefficients in any expression of an invariant vector. The chosen invariants then generate over the invariant ring.

For the finite generation in (17) one can also use the compact null-fibre argument in [the existing filtration proof](../../../CombUnipotent/Analysis/IntegralFockGeneration.lean). Suppose $AB=0$. Let $P$ be the [orthogonal projection](../../../CombUnipotent/AC/HomNullRotation.lean) onto the image of $B$. It respects the signs since $B$ does. Then $PB=B$ and $AP=0$. For $|c|=1$ set $M=\bar cP+c(1-P)$. Substitution on polynomial generators evaluates at $(AM,M^{-1}B)=(cA,cB)$. This uses the inverse of the point action above. The [compact lift](../../../CombUnipotent/AC/HomCompactRotation.lean) works for either cover bit. For any $d>0$ take $c^d\ne1$. The [untwisted substitution formula](../../../CombUnipotent/AC/HomPolynomialRotation.lean) forces every positive-degree homogeneous invariant to vanish there. Applying the finite generation theorem to the twisted compact action is tracked in [#688](https://github.com/jiajunma/unipotentrepn/issues/688).

Let $M$ be a finite-length pair module at $W$. Use a good filtration and put $P=\operatorname{gr}M$. Write $\mathcal A(M)$ for the polynomial tensor with $M$ modulo diagonal $K_W$ differences and diagonal Lie images. The filtration gives a surjection
$$
 \mathcal C(P)=
 \left(\chi\otimes\mathbf C[X]\otimes_{\mathbf C[\mathfrak p_W]}P\right)^{K_W}
                 \longrightarrow \operatorname{gr}\mathcal A(M).
 \tag{17}
$$
Here the two base maps are $y$ and $x$ in (16). To see this use polynomial level $\lfloor l/2\rfloor$ for degree $l$ plus the input filtration index. The two homogeneous parities are separate. Compact quotient equals averaging by (C2), also on graded pieces. Compact Lie images already vanish. The leading smaller relations are $1\otimes Y_{\rm sym}-\operatorname{tr}(YBA)\otimes1$ by AH1. They generate the balancing relations and the target acts through $x$. This proves (17), including its compact covariance. The module on the left is finite over the large symmetric algebra by taking a finite compact generating span of $P$, then using the preceding invariant calculation and exactness of averaging. Consequently the quotient has a good filtration, by lifting finitely many homogeneous generators and using induction on level.

Suppose the small bound has columns $c'=(c'_1,\ldots)$, and $k\ge c'_1$, where empty columns have height zero. Take the large bound $c=(k,c')$, omitting trailing zeros. The identity
$$
          (AB)^{j+1}=A(BA)^jB
 \tag{18}
$$
gives the upper power bounds of $c$ by those of $c'$. Indeed the desired ranks are $n$ for the first power and $r'_j$ for the $(j+1)$st. The corresponding polynomial minors vanish on the support before taking invariants, so some powers kill the finite pullback by the ideal radical test. These same powers kill the invariant subspace. Hence the supports in (17) have the claimed bound by A2 and the quotient has finite length by A3. This proves the symbol bound used in AH3. For an arbitrary input the corresponding annihilator bound follows by A4. In AH6 it also follows directly from the scalar calculation and [AM4](type-a-minors.md#am4-detection-with-only-a-symbol-bound).

## AH3. The two local computations on symbols

Work near a point $x$ of the large top. At any point above it (18) forces $A$ injective and $B$ surjective since $\operatorname{rank}x=n$. Then $B$ identifies the graded quotient $V/\ker x$ with $W$, and $A$ is determined by $AB=x$. Conversely any graded isomorphism from that quotient gives such a pair. The smaller $y$ is the induced endomorphism of the quotient. Its ranks are the required ones by (18). On generator labels its signed diagram is exactly **the tail** $F.tail$ of the diagram $F$ of $x$. Indeed remove the kernel end of every row, keeping the generator of each surviving row. Equivalently restrict (18) to each domain sign as in [the graded rank calculation](../../../CombUnipotent/Unitary/GradedEdge.lean). The fibre is empty if the quotient has the wrong signature. Otherwise all frames form one free transitive $K_W^m$-space. We now check that this point calculation gives the actual class.

**Smaller coordinates.** Invert an $n$-minor of $x=AB$ nonzero at the point, using all nonzero signs of the required ranks. On $X$ this minor is the product of corresponding maximal minors of $A$ and $B$. In particular choose coordinate vectors spanning a graded $W_0\subset V$ on which $B$ is an isomorphism, and take a graded complement $V_1$. Write $B=(B_0,B_1)$ and $A=(A_0,A_1)^t$ in these two blocks, where the superscript indicates a column of blocks. On the $B_0$ chart replace $A_0$ by $y=BA$. The inverse is
$$
         A_0=B_0^{-1}(y-B_1 A_1).
$$
This respects the grading and is a polynomial after the determinant is inverted. Thus the pullback in (17) before averaging is scalar extension by freely adjoining the remaining coordinates and inverting polynomials. It preserves injections, first coefficientwise and then by clearing denominators. This includes further localization by all desired target minors.

On the graph before balancing, keep the independent small variables $u$ acting on $P$. The entries of $u-y$ can replace $y$, after which the module is a polynomial extension of $P$ in these differences and the remaining coordinates, followed by localization. The first Koszul homology of the differences vanishes. Indeed in any polynomial module each successive variable acts injectively after setting the preceding ones to zero. In a relation reduce modulo all but the last variable, subtract pair relations to remove its coefficient, and induct on the number of variables. Localization preserves this argument by clearing denominators. This also works on the zero module and for an empty variable list.

**Lifting the relations for this Hom space.** Here is the application of [the compact quotient calculation K4p](strictness.md#k4-three-terms-suffice-for-the-full-algebraic-lift). Put $T=(\chi\otimes\mathbf C[X])\otimes M$ with the filtration of AH2, and write $D_Y$ for the diagonal small Lie action. In exterior degree $j=0,1,2$ use
$$
 C_j=(\textstyle\bigwedge^j\mathfrak p_W\otimes T)_{K_W},
 \qquad
 F_i C_j=\operatorname{im}(\textstyle\bigwedge^j\mathfrak p_W\otimes F_{i-j}T).
$$
The subscript takes diagonal coinvariants, with the adjoint action on the exterior power. Before passing to coinvariants the two arrows are
$$
 (Y\wedge Z)\otimes v\longmapsto
     Y\otimes D_Zv-Z\otimes D_Yv,\qquad
 Y\otimes w\longmapsto D_Yw .
$$
They preserve the indicated levels since $D$ raises the tensor level by at most one. They commute with the large Lie action by (14) and are compact equivariant by covariance. Their composite $D_{[Y,Z]}$ dies in $C_0$ since $[\mathfrak p_W,\mathfrak p_W]\subseteq\mathfrak k_W$. Indeed a vector lies in a finite compact span, where differentiation of the differences stays in their linear span. The cokernel kills precisely the remaining Lie images, with the quotient filtration of (17).

Average on each finite compact span. The average fixes invariants and its kernel is the span of compact differences, by integrating $v-kv$ in this span. Hence the operation is exact and commutes with passage from one level to the next quotient. On the cover the deck character of $\chi_W$ cancels that on $M$ and the exterior powers factor through the matrix group. A mismatched character would give zero already here. By (14)–(16) the two graded arrows are the Koszul arrows for the entries of $u-y$, using the trace dual bases on $\mathfrak p_W$, followed by this exact operation. Inverting the target minor commutes with the average because its denominator is small-invariant. In particular the homology of the localized coinvariants is the coinvariant space of the localized homology. Thus the graded first homology vanishes on the large top. By [the filtered cokernel lemma K3](strictness.md#k3-a-filtered-cokernel-lemma), (17) is an isomorphism there. This is the step which prevents additional leading relations in the filtered quotient. It only uses division by minors in the commutative symbol modules.

**Large coordinates.** Filter $P$ by the ideal of the reduced small bound. The preceding exact pullback and averaging allow us to add the classes for the reduced layers at the top. For one such layer the upper power minors of $y$ vanish as equations. By (18) the required upper power minors of $x$ vanish too, by expansion of minors of a product. In the open under consideration the lower ranks are fixed by nonzero minors. Localize further to test all target ranks. By [Y2](minors.md#y2-why-exact-ranks-over-the-ring-suffice) the matrix $x$ belongs to its reduced graded orbit locally on these equations. On that orbit choose graded bases of the quotient by the split kernel using a unit minor. This identifies the joint locus with the product of the orbit chart and $K_W^m$ when the signature matches. The inverse sends a frame $B$ to the unique $A$ with $AB=x$. These are inverse regular formulas over the chart rings because all the images and kernels are split. In particular they do not just biject closed points. To check the smaller equations in the inverse direction, $y$ has the required ranks and signs at every closed point, and the product chart is reduced. This proves both directions.

The small layer restricted to its top is a vector bundle by translation. Pull it back by $y$, tensor with $\chi$ and take compact invariants along the frame factor. Evaluation at one frame now gives the whole twisted layer fibre. Indeed any value determines the function of the frame by equivariance. Its regularity follows from the group action and the inverse chart formulas. On the sheet cover the product of the small vacuum sign and the input sign is one, so this transport descends to the matrix frame. Equivalently take the invariant part under the deck kernel first, which kills any mismatched summand. No cardinality of a cover multiplies the rank.

## AH4. The stabilizer and admissibility

Let $\alpha$ denote the top input class at the induced $y$. Choose a frame as above and set
$$
 \mathcal H=\{(g,h)\in K_V\times K_W:gA=Ah,\ hB=Bg\}.
$$
Here and below the equations use the matrix images. The projection $\mathcal H\to (K_V)_x$ is onto, since $g$ induces the required graded automorphism on $V/\ker x$, with any lift on $W$. The kernel is the small deck kernel. The other projection has image in $(K_W)_y$. Evaluation in AH3 therefore gives the formula
$$
 C^{{K_V}}_x(\mathcal A(M))
    = \operatorname{desc}_{\mathcal H\to(K_V)_x}
          \left((\chi_V\chi_W)|_{\mathcal H}
                       \otimes \operatorname{pr}_W^*\alpha\right).
 \tag{19}
$$
Take zero if the frame is impossible. Descent removes the kernel on which the tensor product is already trivial. The compact equivariance in this formula follows by taking the pair $(g,h)$ fixing the frame. Its small action alone on an invariant section is trivial. Thus (19) computes the **full** class. In particular the rank is exactly the input rank at $F.tail$.

Suppose $\alpha$ is an admissible line in the prescribed sector, with differential (M1). Let $\mathfrak h_x,\mathfrak h_y,\mathfrak h$ denote the Lie stabilizers at $x,y,(A,B)$. There are identifications and an exact sequence
$$
 \mathfrak h\simeq\mathfrak h_x,\qquad
 0\to\mathfrak h\to \mathfrak k_V\oplus\mathfrak h_y
   \longrightarrow X \xrightarrow{dy}\mathfrak p_W\to0 .
 \tag{20}
$$
The middle map is the derivative of the action on the pair. We justify exactness. Surjectivity of $dy$ follows from AH3. If an infinitesimal pair variation has $\delta y=0$, work over the dual numbers. Its $x$ satisfies all upper equations by (18) and has split power images by the lower minors. The graded chain lifts in Y2, with the given basis modulo the infinitesimal, give a conjugation to the original $x$ reducing to the identity. The remaining variation of the frame with $x$ fixed comes from a unique small matrix reducing to the identity. Since $y$ stayed fixed this matrix centralizes $y$. This proves the missing inclusion. The kernel assertion follows from the frame action itself.

Take traces of the action of $\mathfrak h$ in (20). The adjoint trace on $\mathfrak k_V$ is zero by the trace pairing, and the trace on $\mathfrak p_W$ is zero since its two off-diagonal blocks are dual. Thus
$$
       \operatorname{tr}_{\mathfrak h_x}
          =\operatorname{tr}_{\mathfrak h_y}
                  -\operatorname{tr}_{X}
 \quad\text{on }\mathfrak h .
$$
The differential of (15) is $-\operatorname{tr}_X/2$. This proves (M1) for (19). Its target deck action is the one specified in AH1.

There is at most one irreducible admissible fibre in this sector. The matrix stabilizer is the group of invertible elements of the vector space of grade-preserving endomorphisms commuting with $x$. It is a principal open in an affine space. On a cover first divide by the ambient determinant root to descend to this group. Any matrix of the resulting representation has scalar logarithmic derivative along the line from $1$ to a given group element outside finitely many singular parameters, by the differential condition. On the open where a fixed diagonal entry is nonzero, all ratios to that entry are constant by differentiation, since rational functions of zero derivative are constant. At parameter zero the matrix is the identity. Hence it is scalar everywhere on the line where defined. This forces a line by irreducibility. The ratio of any two such lines has zero derivative and is trivial by the same argument. Existence for every good diagram follows by iterating (19), starting with the seed. In particular this argument handles a disconnected **preimage** of a stabilizer in the cover.

## AH5. The exact central parameter

Take a central word $c_f$ with shifted evaluation polynomial $f$. The argument also works directly with the character values of any central word, with no choice of polynomial. For the converse construction from a prescribed symmetric polynomial see [Z4](trace.md#z4-singular-rows-and-an-optional-center-check). With $\rho_k=((k-1)/2,\ldots,(1-k)/2)$ put
$$
              f^\downarrow(u)=f(-u,\rho_k).
$$
In the same Weyl algebra as (14) we have
$$
              L(c_f)= R(c_{f^\downarrow}).
 \tag{21}
$$
We prove it on the auxiliary polynomial module in which **all** $z$'s are creation. The action is faithful. Write an operator in the order multiplications followed by derivatives. Iterated commutators with the $z$'s pick out the coefficients of largest derivative degree times nonzero factorials. Applying the resulting multiplications to one proves faithfulness by descent. The relations span this word order by interchange.

In Lean the [existing comparison](../../../CombUnipotent/Howe/WeylComparison.lean) performs this faithfulness step for any two nontrivial realizations. At each unequal site [replace the Darboux pair](../../../CombUnipotent/AC/HomSigns.lean) by $(f,-e)$. The letter comparison preserves the two sums in (14) and both scalar corrections, hence the two maps on arbitrary words. Thus [polynomial_transfer](../../../CombUnipotent/AC/HomModel.lean) reduces (21) to its value on the all-creation polynomials. The zero target module is immediate.

For a given $x\in Z_N$, [restrict its shifted evaluation](../../../CombUnipotent/AC/HomRestriction.lean) to $(s,\rho_k)$ by dropping the last coordinate repeatedly. The half trace in the upper left embedding corrects the change of $\rho$. An invariant representative modulo the discarded terms gives $y\in Z_n$ with this evaluation. Then $Sy$ has the evaluation at $(-s,\rho_k)$, where $S$ is the antipode. This determines $Sy$ uniquely, including for $n=0$.

On the all-creation space it suffices to kill the joint highest vectors for the row and column directions. Indeed a nonzero difference $L(x)-R(Sy)$ has a [Fischer adjoint test](../../../CombUnipotent/AC/HomDetection.lean) at a monomial of least height in its image. This test is itself joint highest. A term of maximal diagonal degree in a nonzero joint highest vector can only be diagonal. Otherwise one raising operator replaces an off-diagonal variable by a diagonal one and produces a coefficient that cannot cancel. Hence the row counts are $(v,0)$ and the column counts are $v$. The shifted weights for the two coefficient evaluations are
$$
        (v,0)+\tfrac n2\mathbf1+\rho_N
        = (v+\tfrac N2\mathbf1+\rho_n,\rho_k).
$$
The small evaluation reads $y$ after moving the antipode and taking Fischer adjoints. The scalar difference is zero by restriction. This proves (21). See the [complete coefficient argument](../../src/chapters/unitary_construction.tex) and its Lean statements for [all central words](../../../CombUnipotent/AC/HomIdentity.lean) and for [polynomial substitution](../../../CombUnipotent/AC/HomPolynomial.lean).

In the quotient move the word in the smaller Lie action to the input one letter at a time. Each move changes sign and reverses the final word order, giving the antipode. By A5 this negates the parameter up to permutation. Consequently the input character $\mu$ gives exactly
$$
                 \lambda=(\mu,\rho_k)
 \tag{22}
$$
on the large quotient. All subquotients inherit this action. Two negations have been used, one in (21) and one in moving the word. In particular no choice of sign on odd or even chain lengths is hidden in the central transfer.

The Lean [central kernel containment](../../../CombUnipotent/AC/HomTransfer.lean) only needs inclusion of the small central kernel in the incoming ideal. On the [joint quotient for a painting](../../../CombUnipotent/AC/HomPainting.lean), (22) needs the input character and commutation of the compact oscillator operators with the large matrix units. The character calculation alone allows the quotient to vanish.

## AH6. The paintings and the algebraic histories

Let the positive columns $c_1,\ldots,c_l$ be decreasing in the weak sense and have the same parity, equal to $N$ for $\mathrm U(p,q)$ and opposite to $N$ for its genuine cover. Here $N=\sum c_j=p+q$. These are the rows of the dual orbit. At the first step $k=c_1$, $n=N-k$ and the new columns are $c'=(c_2,\ldots,c_l)$. Thus the large cover bit is $n\bmod 2$. The small bit must be $N\bmod 2$ since $n+N$ has the parity of $k$, as required in AH1. This agrees with Lemma 12.3 even if the tail is empty. Indeed $N$ odd is impossible for a nonempty good covered shape, since all its columns would be even.

For clarity, the [finite painting bijection](../../../CombUnipotent/CountingProof/ASigned.lean) has the following row description with generator signs. A row of odd length $j$ has $j-1$ dots then $r$ for plus or $s$ for minus. A row of even length has $j-2$ dots then $s r$ for plus or all dots for minus. This exhausts the possibilities by the even dot condition, the order of letters and the repetition restrictions. For rows of equal length put the minus rows first. For different lengths column order is automatic. In the only possible overlap of two terminal nondot strings the longer row ends in $s r$ and its $s$ is above $s$ or $r$. Thus keeping the earlier letters always gives a Young diagram. Conversely the order forces this arrangement. Formula (12.3) gives the sum of the signed alternating row contributions. Removing the first column and repainting each shortened nonempty row by the same generator sign keeps exactly the terminal $r$'s and changes only dots or $s$ among themselves, as in Lemma 12.3. Uniqueness follows by the row rules. This proves the tail convention also used by [the tower](../../../CombUnipotent/CountingProof/ATower.lean).

Start at the empty diagram with the trivial or the genuine one-dimensional representation according to its label. Its top point is zero with the unique admissible line. At a nonempty step apply $\mathcal A$ with the signature of that painting. If the smaller cycle is one line at $E$, then (19) permits only $F.tail=E$. The counts of length-one rows in $F$ are forced by the prescribed signature, since the longer rows and their signs are already known. The painting gives such a diagram and therefore the output is one line there. It is admissible by AH4, and (22) gives the half-neutral character for the whole shape. By A6 the output is nonzero, simple, and killed by exactly $I_\lambda$. This proves by induction

1. existence and uniqueness of the admissible datum at **each** graded orbit for a good parameter,
2. the single-line AC and simplicity of each algebraic history,
3. separation of the histories by their cycles, including the zero-dimensional seeds.

There is no step at which existence of a smooth lift or a packet count was needed. The same reasoning with a simple one-line input of arbitrary admissible signature shows that a prescribed larger signature gives a zero or simple algebraic output at the stated character. If there is no permissible new length-one count, the bound and (22) still hold, so zero top implies zero module by A6.

## AH7. The second tensor factor

Write $\sigma(h,z)=(\bar h,\bar z)$ in unitary signature bases, omitting $z$ on the ordinary group. The ordinary tensor action evaluated at $(g,\sigma h)$ is precisely the Hom action of AH1 under the signature identification. The lift agrees on both sheets by (15) and on the real groups by polar contraction. Reindexing the diagonal differences therefore identifies the ordinary tensor quotient on input $M$ with the Hom quotient on $M^\sigma$. The same equality holds on the closed spans of smooth differences.

The [complexified derivative](../../../CombUnipotent/AC/HomSignedSource.lean) of $\sigma$ is $Y\mapsto -S_W Y^t S_W$. On the center this agrees with the antipode. Reindexing the Lie relation by this involution therefore [negates the input coordinates](../../../CombUnipotent/AC/HomOrdinary.lean) for the ordinary tensor action. For the union of neutral strings in a painting this preserves the multiset. It is an involution preserving the trace pairing, inducing transpose on the odd matrices. Thus the symbol of $M^\sigma$ has the transposed orbit label. Reversal of a graded chain exchanges its generator and kernel end, which interchanges the two counts for each even length. Write $\operatorname{opp}$ for this operation. Therefore the ordinary tensor rank at $F$ tests the original small rank at $\operatorname{opp}(F.tail)$. This is exactly [the transpose calculation](../../../CombUnipotent/Unitary/GradedDescent.lean) and supplies the algebraic version of [the matrix upper bound](../../../CombUnipotent/Unitary/OrbitBound.lean) by the singleton consisting of the transposed small orbit if it exists. In the Hom convention the test is simply at $F.tail$. A smooth quotient can only decrease these ranks by [V6–V7](passage.md#v6-the-analytic-projections), whose hypotheses here are the polynomial density of AH1, the compact approximation of A1 and the finite length just proved.

For example the ordinary unmodified recursion for $\bullet\bullet r$ starts, in increasing size, with $r$, then $s r$ on the covered $(1,1)$, then the given painting on $(2,1)$. The first two outputs have generator signs plus in lengths one and two. The second step sees no transpose change on the preceding length one. At length three the only target row has generator plus by signature. The required input under the ordinary convention has generator **minus** in length two. Thus the algebraic quotient has zero top, and it is zero by A6 and (22), since negating the half-neutral strings preserves them. This proves vanishing also for the smooth quotient, including if an earlier quotient already vanished. The corrected Hom calculation instead gives a line at each step.

For the alternative formulation of A08 with the smooth contragredient, one can avoid any general contragredient theorem for unitary groups. Complex conjugation of the real tensor coordinates is anti-symplectic and intertwines the action with $(g,h)\mapsto(\bar g,\bar h)$. In the real coordinates used in AH1 it fixes the position directions and reverses the momentum directions. Complex conjugation of Schwartz functions implements this transformation, also conjugating the central character. It intertwines the oscillator with its simultaneous $\sigma$ twist. Indeed it intertwines all Heisenberg translations and multipliers, and the symmetrized quadratics by conjugating their commutators and scalar terms, or directly by (14) in the real Gaussian basis. This proves the group statement by differentiation on one-parameter subgroups and the real deck signs. Products of small exponentials cover the identity component and the remaining components meet the compact group where (15) gives the claim.

The seeds have the same conjugate-linear symmetry. Tensor the two conjugate-linear maps and pass to the closed differences to obtain a conjugate-linear bijection $J$ of each smooth history with $J\pi(h)=\pi(\sigma h)J$. For a unitarizable simple history the invariant inner product, linear in its first variable, gives the bilinear pairing
$$
               (v,w)\longmapsto (v,Jw)
$$
of the history with its $\sigma$ twist. It is separating and invariant by the stated identity, with the second action $\pi(\sigma h)$. On compact-finite parts this identifies the twist with the restricted dual by finite multiplicities and compact orthogonality. The smooth identification follows from [AS6–AS7](smooth.md#as6-from-a-polynomial-estimate-to-closed-image) of [#411](https://github.com/jiajunma/unipotentrepn/issues/411) using [AP5](unitary-integral.md#ap5-the-split-for-the-unitary-groups) and [AD8](unitary-double.md#ad8-detecting-a-prescribed-first-step) for unitarity in [#409](https://github.com/jiajunma/unipotentrepn/issues/409) and [#410](https://github.com/jiajunma/unipotentrepn/issues/410). Equivalently one can use this twist with its displayed duality as the smooth contragredient realization. Thus the corrected ordinary tensor with the dual and the Hom convention have the same smooth recursion. This last comparison is downstream of the analytic argument. The algebraic computation and the obstruction above are independent of it.

For [#407](https://github.com/jiajunma/unipotentrepn/issues/407) [the central step](https://github.com/jiajunma/unipotentrepn/issues/664) gives `BMSZ.AC.TypeA.hom_central_parameter`. The targets `hom_step` and `algebraic_history_single` still require the cycle calculation. AH2–AH3 separate a finite tensor invariant calculation, a polynomial substitution, first Koszul exactness and the previously checked filtered comparison. AH4 only uses a graded quotient, its moving frame and an exact sequence on dual numbers.
