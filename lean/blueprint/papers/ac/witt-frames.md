# Orthogonal positions, Witt frames and a simple module on Gram matrices

[AC companion](README.md) · [#472](https://github.com/jiajunma/unipotentrepn/issues/472) · [#462](https://github.com/jiajunma/unipotentrepn/issues/462) · [#463](https://github.com/jiajunma/unipotentrepn/issues/463) · [The coupled module](coupled.md) · [Local differential modules](differential.md)

The issue here is how to keep the algebraic action of the smaller **symplectic** group after passing to functions of two symmetric matrices. Orthogonal invariants of a global simple can vanish even when its symbol has the required full frames. We will take invariants under a subgroup fixing isotropic vectors, allow the matrix of their projections as additional variables, and then read its coefficients. The proof includes the extension step for the differential module in the two symmetric variables.

## GW1. The chart for a given signed orbit

Assume the target is $B$ or $D$ of signature $(p,q)$ with a nonempty good parameter, and use $N$ from [OQ2](coupled.md#oq2-simple-equivariant-recovery) for an arbitrary simple $M$. The smaller space $V$ is symplectic of dimension $2m$ and $G'=\mathrm{Sp}(V)$ acts algebraically, with differential $j$. At a contributing orbit $F$ choose a joint point $f$ of OQ3. Here $d=0$ by H2. Thus $f$ is surjective. Both $f(W_+)$ and $f(W_-)$ are isotropic by vanishing of the compact moment. They must be complementary Lagrangians. In particular $p,q\ge m$. Choose their ordered bases so that
$$
  V=R\oplus R^*,\quad
  B_V((r,\lambda),(r',\lambda'))=\lambda'(r)-\lambda(r'),
  \quad f(W_+)=R,\quad f(W_-)=R^* .
$$
Give $R$ sign $-$ and $R^*$ sign $+$ as in [T1](doubling.md#t1-a-point-of-the-joint-space). We use opposite Weyl positions on the two blocks. They are the transposes $X_1,X_2$ of the projections of the first block into $R$ and of the second into $R^*$ respectively, with orthogonal forms used on the row spaces. The complementary components are the derivative positions up to sign. Both derivative components vanish at the chosen $f$. The full compact complexification $K=\mathrm O_p\times\mathrm O_q$ acts by left multiplication on the two positions. Its normalized moments are the pullback vector fields, since their traces are zero. In particular these are strongly equivariant actions with no coefficient term.

Write $p_1=p,p_2=q$ and $S_i=X_i^tX_i$, using the row form in the transpose. Fix the following data from $f$.
$$
  s_i=\operatorname{rank}S_i(f),\qquad
  h_i=m-s_i,\qquad
  w_i=p_i-2m+s_i .
 \tag{GW1}
$$
At this point $X_i$ is an isometric frame for a possibly degenerate Gram form, meaning an injection giving that pullback form. Its radical has dimension $h_i$. Splitting off the nondegenerate part, then completing the radical to a hyperbolic space, shows that $w_i\ge0$. It also identifies $w_i$ with the dimension of the nondegenerate quotient of $\ker f|_{W_{\pm}}$. Indeed this kernel is the perpendicular of the column space in the corresponding block. Since $\ker f=\ker x$ and the radical of the form on $\ker x$ is $\ker x\cap\operatorname{im}x$, the numbers $w_1,w_2$ count the length-one chains with signs $+,-$ respectively. In particular $s_i$ is determined by $F$. The off-diagonal blocks of $y=ff^*$ are, in the indicated bases, $S_1$ and $-S_2$ by the adjoint formula.

Fix column complements $E_i$ to the radicals at $f$, of dimensions $s_i$, and let $g$ be the product of the two determinants of the Gram forms on $E_i$. Let $\Omega$ be the open in position space with both frames injective and $g\ne0$. Its coordinate module is nonzero. Indeed a product of homogeneous witnessing minors is nonzero at the Bernstein symbol point by OQ3. If the corresponding position localization were zero, powers of that polynomial would kill each of a finite generating span, so its symbol would vanish on the support. This argument does not assume that the diagonal symplectic group preserves the polarization.

The module $N$ is simple for the algebra $D(X_1,X_2)\otimes B'$ with the action of $K$ alone imposed on submodules. Every such submodule is stable under $j$ and hence under the connected $G'$ by the argument of OQ2. Also every isomorphism for the algebra and $K$ automatically respects $G'$. In particular $N|_\Omega$ is equivariantly simple by DL1.

## GW2. The smooth frame quotient and its characters

Here are explicit descent details for the map $\pi:(X_i)\mapsto (S_i)$ on $\Omega$, first for one block with the subscript omitted. Work over the base where $S$ is nondegenerate on $E$. Write the columns in sizes $h,s$ and the rows in Witt order $h,p-2h,h$. The Gram form pairs the outer summands by the identity and is the identity on the middle. There is a local section after square roots of units. In [the coordinates (DL7)](differential.md#dl5-two-changes-of-degrees) set $A=(1_h,0)$, $Z_1=0$, $D_1=S_{11}/2$, $D_2=S_{12}$ and take $Z_2$ in a fixed $s$-plane with $Z_2^t Z_2=S_{22}$. This includes every $S$ in the base. Any two frames with the same Gram matrix are related by $\mathrm O_p$. Split off the nondegenerate part, choose duals to the radical basis and subtract half of their matrix of pairings along the radical to make those duals mutually isotropic. Match the hyperbolic pairs, then the remaining nondegenerate complements. The derivative onto each fibre tangent space was verified in DL5.

Local transporters from a given section work also **across** changes in Gram rank. For two frames $X_0,X$ with equal Gram, first apply a constant isometry to $X_0$ making them equal at the chosen point. Set $U=(X+X_0)/2$, $D=(X-X_0)/2$. Then $U^t D+D^t U=0$. Extend $U\mapsto D$ to a skew operator $L$ by the column completion in DL5, choosing the remaining skew block zero. This uses a unit minor of $U$ and gives $L=0$ at the point. The Cayley operator $(1-L)^{-1}(1+L)$ sends $X_0$ to $X$. These charts are regular after inverting a determinant. The frame projection is flat by the charts of DL5 and their orthogonal translates. For each frame in $\Omega$ such a chart can be centered at it by first matching the section just constructed. The section after faithful base change also detects nonzero base modules.

We will use two consequences for modules.

* On a **constant Gram rank** stratum a strongly equivariant module on the frames descends after a choice of determinant character on the row group, provided the stabilizer has a single character on it. To see the stabilizer, split the nondegenerate Gram part and take the radical as the first isotropic summand of its perpendicular. The stabilizer fixes this summand pointwise. On the remaining nondegenerate quotient it induces $\mathrm O_{p-2m+\operatorname{rank}S}$. The kernel is unipotent. In a basis adapted to the isotropic summand and its dual it is triangular with identity diagonal. Its binomial powers and the proof of [M1](marks.md#m1-why-the-marks-classify-the-lines) give trivial action when the differential is zero. The determinant of the row group restricts to the determinant of the quotient. Normal coordinates for the rank stratum are pulled back from the Gram space, so the normal trace is zero for the row group. The stabilizer differential is zero by DL2 and strong equivariance. On constant rank charts both eigenspaces of the determinant component are well defined over the base. Complete the frames and the radical by elimination as above to make the stabilizer constant, using square roots of units. The two projectors are those of any one reflection. The elementary curves in M1 show that their values are independent of that reflection and of all completions. With zero remaining dimension there is only the trivial piece. After removing its chosen character, each piece is the pullback of a base module by the relative argument of DL3.
* On the **whole** frame open every equivariant differential submodule of a pullback, with ordinary action on the frame factor, is a pullback of a differential submodule. To see the underlying submodule assertion restrict along the section, taking the image in the restriction of the ambient pullback. Over a chart with transporter, that image extended by the frame variables equals the given submodule. Indeed one can apply the identity of equivariant submodules under the group action on the group times the frame space, and then take images after substituting the section and transporter. Pullback preserves this equality of images, since tensor product is right exact. The two sides now give exactly the claimed extended image and the given submodule. The argument avoids a flatness assumption on restriction to the section. Changing section gives the same base submodule by the same transporter calculation, so it descends by the free square-root argument of DL3. For differential stability, lift any base derivative locally by solving $X^t\dot X+\dot X^t X=\dot S$ with a row minor. On a pulled-back base section the lift acts by the base derivative. Vertical differences have zero action there. Restriction shows closure of the base submodule under all derivatives, also with the commuting $B'$ present.

For clarity, the differential structure in the first assertion can be constructed with the same lifts. On a rank chart the Gram coordinates are the pivot and the free block entries, with the lower Schur complement as normal variables. Around a rank-$b$ point split off the nondegenerate $b$ columns in place of $E$ in (DL7) and take $h=m-b$. Thus the ambient Schur variables are literal free coordinates in the matrix $D_1+D_1^t$ after subtracting the other terms. The normal kernel is as in DL2. A tangent derivative on the rank base can be lifted on the full frame space keeping the Schur variables fixed. On the normal kernel different lifts differ by vertical fields, which kill transported constant sections, since their coefficients are combinations of compact fields with the coefficients on the left. Conjugating a lift by a row isometry gives another lift, so its action on invariant sections is invariant. Commutators of lifts of commuting base derivatives are vertical. These observations give a differential module on the base. Restore the normal derivatives by (DL1), using lifts that differentiate the Schur variables. In local frames the resulting pullback has the usual chain rule on both the normal kernel and its derivative basis. This proves the first assertion for modules supported on a rank stratum even with normal derivatives of arbitrarily large order. Both arguments apply to the product of the two blocks.

## GW3. Descending the whole simple on the open

Let $s_i^*$ be the largest ranks on the **coordinate support** of $N|_\Omega$. These can a priori exceed $s_i$. There is a simultaneous dense rank chart. Indeed $K$ permutes transitively the ordinary isotypic summands by OQ2 and connectedness of $G'$. Their supports in positions are irreducible by DL1. The opens and rank functions are invariant under $K$, so each support meets $\Omega$ and has the same individual maxima there. Nonempty invariant maximal rank tests meet on each such support. Choose a product $b$ of corresponding Gram minors simultaneously nonzero at some point, using symmetric restrictions to fixed subspaces of dimensions $s_i^*$. The open $b\ne0$ is invariant under all of $K$, so again meets each ordinary component. The larger ranks vanish on the supports, and the support on this open lies in the fixed ranks $s_i^*$.

The two determinant splittings of GW2 are splittings by differential submodules. In frame coordinates the corresponding constant reflection projectors commute with base derivatives by the lift calculation, and DL2 restores the normal derivatives. Equivariant simplicity thus selects **one** character
$$
                   \chi=\det_p^{e_1}\det_q^{e_2}.
 \tag{GW2}
$$
Set $e_i=0$ if $p_i-2m+s_i^*=0$ and use the selected bit otherwise. Replace the action of $K$ by its twist by $\chi^{-1}$ and call the result $N^\circ$. Nothing changes in the Weyl, $B'$ or $G'$ actions. On $\Omega_b$ we have proved
$$
                    N^\circ|_{\Omega_b}=\pi^* R_{gb}
$$
for a simple module $R_{gb}$ over $D(S_1,S_2)_{gb}\otimes B'$. A nonzero proper differential submodule below would pull back to one above, by flatness and the local sections.

Regard $R_{gb}$ as a module on $g\ne0$ by allowing the denominator $b$ in the module. The pullback on $\Omega$ then has just the localizations of the preceding pullback in $b$. Restricting $N^\circ|_\Omega$ into this module is injective. The kernel is an equivariant submodule vanishing on the nonempty invariant open. Now use the **second** assertion of GW2, on submodules of a pullback. It gives
$$
                N^\circ|_\Omega=\pi^* R_g
 \tag{GW3}
$$
with $R_g\subset R_{gb}$ a simple module for $D(S_1,S_2)_g\otimes B'$. As before, simplicity follows since pullback is faithful and exact. This proves the statement across any drop from $s_i^*$ to $s_i$. A choice based on the stabilizers of the single symbol point would need a separate argument when $w_i=0$.

## GW4. Invariants with the frame retained

Continue to write one block at a time, using $h=m-s$ from (GW1), irrespective of the dense rank. Fix the Witt coordinates of GW2 and write $A,Z,D$ for the three row blocks of $X$. Take for $P$ the subgroup of row isometries preserving the projection onto $A$ pointwise. In particular it contains the residual $\mathrm O_{p-2h}$ on $Z$ and the substitutions
$$
   A\mapsto A,\qquad Z\mapsto Z+LA,\qquad
   D\mapsto D-L^t Z+(C-\tfrac12L^t L)A,
                           \qquad C^t=-C .
 \tag{GW4}
$$
These generate the subgroup. Indeed the first and last rows of the block pairing and preservation of the projection force the matrix to be lower triangular with outer diagonal identities and orthogonal middle diagonal. Removing that diagonal leaves precisely (GW4) by the off-diagonal equations. Write $P_1,P_2$ for the two groups and put
$$
                        L_0=(N^\circ)^{P_1\times P_2}.
$$
The diagonal symplectic group preserves $L_0$ and acts locally algebraically on it, since it commutes with both row groups before and after the twist.

To use (GW4) fix in each block an invertible $h$-minor of $A$ and write $a$ for their product. Change columns by the corresponding matrix so that $A=(1_h,0)$ as in (DL7). Impose
$$
      c\ne0,\qquad
      c=\prod_i\det(S_i|_{\ker A_i})
$$
using the kernel bases from these pivots, so $c$ has only powers of $a$ as denominators. The determinant is taken on the $s_i$-dimensional kernel. On this open (DL7) proves injectivity of the columns. For fixed $A_i,S_i$ the groups $P_i$ are transitive. Use (GW4) to set $Z_1=0$ and the skew part of $D_1$ to zero in the block notation of (DL7). Then only the orthonormal frame choice of $Z_2$ for the nonsingular $S_{22}$ remains, with transitive residual group. In particular, by (GW3) the invariant sections on the chart $agc\ne0$ are just
$$
            \big(\mathbf C[A_1,A_2]_{a}\otimes R_g\big)_c .
 \tag{GW5}
$$
This is an assertion about position modules. Invariance gives constant sections in the frame variables by the displayed normalizations and the square-root frame descent. No derivative in $S$ has yet been used to extend them through $c=0$.

The localization from the module before subscript $c$ in (GW5) is injective, including for a nonreduced $R_g$. To check it, use the numerator of $c$ written with the alternating list of maximal minors of each $A_i$ as the coordinates of the exterior product of a kernel basis. Explicitly, in an ordered basis for $m$ columns take
$$
   u(A)=\sum_{|I|=h}\operatorname{sgn}(I,I^c)
                         \det(A_I)e_{I^c}.
$$
It is killed by contraction with each row of $A$ by expansion with a repeated row. In the pivot chart it is the exterior product of the kernel basis times the signed pivot. Pairing it with itself by the determinant form of $S$ gives the numerator with denominator the pivot squared. At a constant frame $A^0$ with kernel $E$ this polynomial is a nonzero constant times the corresponding factor of $g$. The product is thus a unit at $A^0$ over the base ring with $g$ inverted. Multiplication by it on polynomials with coefficients in $R_g$ is injective by expanding at $A^0$ and comparing lowest degrees. The same holds after any localization in the $A$ variables.

Moreover $L_0$ has a nonzero image in (GW5). The section given by any $0\ne r\in R_g$ pulls back to a nonzero invariant section on this chart by the preceding injection. It is a principal open in all positions after denominators are cleared. Multiplication by a sufficiently large power of the invariant product of the pivots, $g$ and the two numerators just described lifts this section to a global vector in $N^\circ$. To make the lift **invariant**, use the ordinary semisimplicity in OQ2. The kernel of restriction to this principal open is the sum of precisely the isotypic parts on which the localization vanishes, by DL1. The other isotypic parts form a canonical complement preserved by $P_1\times P_2$, since the open is invariant under this group. Take the lift in that complement. Its translates agree after restriction and hence already agree there. This proves nonvanishing without exactness of taking unipotent invariants.

## GW5. The simple extension is forced by the global vectors

Let $R'$ be **any** nonzero $D(S_1,S_2)\otimes B'$-submodule of $R_g$ without imposing stability under $g^{-1}$. Then its localization is all of $R_g$ by simplicity. Inside the sections of (GW3) on $\Omega$, take the image $J'$ of
$$
                \mathbf C[X_1,X_2]\otimes_{\mathbf C[S_1,S_2]}R'
                  \longrightarrow \Gamma(\Omega,\pi^* R_g).
$$
This is a differential submodule for the global algebra by the chain rule, stable under $K$ with the twisted action on the right. There is no need for the map to be injective along the singular frame locus. Both $J'$ and the image of $N^\circ$ localize to all of (GW3) on any principal open given by $g$ and a full minor of each frame. For sections on $\Omega$ this follows by clearing denominators on its finite principal cover as in DL1. The intersection is nonzero on choosing such a principal open meeting the support. Indeed after clearing the denominators on a nonzero localized vector in both modules, multiply again by a power of the same polynomial to make its two representatives equal as sections. Since $N^\circ$ injects into the sections by invariant simplicity, the intersection, stable under the global algebra and $K$, gives
$$
                              N^\circ\subset J' .
 \tag{GW6}
$$

Take $v\in L_0$. Its image in (GW5) belongs already to
$$
                         \mathbf C[A_1,A_2]_{a}\otimes R' .
 \tag{GW7}
$$
Indeed express it by (GW6) as a sum of polynomial coefficients in the $X_i$ times elements of $R'$. Use the slice in GW4 with $Z_1=0$, $D_1=S_{11}/2$, $D_2=S_{12}$. The resulting coefficients are polynomial in $A_i$, the inverse pivots, $S_i$ and the remaining frame entries $Z_2$. The slice value is invariant under the residual orthogonal groups. Average **the polynomial expression** over their compact forms. This can be done in its finite polynomial span, and equality in the module is preserved by averaging since $v$ is invariant. By the orthogonal pairing calculation [OC2](isometry-chain.md#oc2-central-action-and-invariant-generation) the averaged coefficients use those frames only through $Z_2^t Z_2=S_{22}$. All entries of the changed $S$ are polynomial in $A$, the inverse pivot and the original $S$. Polynomial multiplication preserves $R'$. This proves (GW7), using the injection of GW4 to regard its values as actual elements before localization in $c$.

The expressions agree on changing the pivots. They agree after inverting $c$ on the overlap by their common restriction and transitivity, and the injection removes $c$ again. Consequently, with
$$
  \mathcal P_i=
  \begin{cases}
    \mathbf C[A_i] & h_i<m,\\
    \mathbf C[A_i,\det(A_i)^{-1}] & h_i=m ,
  \end{cases}
  \qquad \mathcal P=\mathcal P_1\otimes\mathcal P_2,
$$
we have a nonzero linear map $L_0\to\mathcal P\otimes R_g$ whose coefficients all belong to $R'$. For the intersection of pivot charts, take a vector-space basis of the coefficients and check scalar functions. A nonconstant denominator in lowest terms would divide a power of **every** maximal pivot of a rectangular $A_i$. When $h_i<m$, each column is omitted by some pivot, so such a factor is independent of every column, a contradiction. The same reasoning leaves just the determinants in the square cases. Empty pivots have value one.

Choose a nonzero coefficient $r$ of any such vector. The submodule generated by $r$ without $g^{-1}$ is contained in every nonzero $R'$ just considered. It is therefore simple, unique and independent of the coefficient chosen. Denote it by $R_{\rm rad}$. In particular
$$
 \begin{gathered}
       (R_{\rm rad})_g=R_g,\qquad
       0\ne \mathcal L:L_0\longrightarrow
                      \mathcal P\otimes R_{\rm rad}.
 \end{gathered}
 \tag{GW8}
$$
The two frame spaces of functions in $\mathcal P$ are locally finite under right general linear changes of columns by bounding numerator degree and determinant denominators. Thus for a finite-dimensional $G'$-subspace of $L_0$ with nonzero image one can use a **finite** coefficient space of frame functions stable under both general linear groups.

## GW6. Differential identities for those generators

We record the operator calculation which makes (GW8) useful. On one block use orthonormal rows for the calculation. Then $A=CX$ for a fixed projection with $CC^t=0$, since it selects the isotropic frame. Put
$$
   D_{ij}^S=\frac{1+\delta_{ij}}2
                  \frac{\partial}{\partial S_{ij}}\quad(i\le j),
   \qquad D_{ji}^S=D_{ij}^S,\qquad
   E_{ji}=\sum_b A_{bj}\partial_{A_{bi}}.
$$
On the expressions (GW8), multiplication by $X^tX$ is multiplication by $S$. Writing $D=D^S$ just in the following formulas gives
$$
 \begin{aligned}
   \sum_a X_{aj}\partial_{X_{ai}}
      &\longmapsto 2\sum_l S_{jl}D_{li}+E_{ji},\\
   \sum_a\partial_{X_{ai}}\partial_{X_{aj}}
      &\longmapsto 4\sum_{l,k}S_{lk}D_{li}D_{kj}
              +2pD_{ij}+2\sum_l(E_{li}D_{lj}+E_{lj}D_{li}).
 \end{aligned}
 \tag{GW9}
$$
Indeed a first derivative on a radial section is $2\sum_l X_{al}D_{li}$. A derivative on the frame factor uses $C_{ba}\partial_{A_{bi}}$. The second derivative of a frame function contracted on the row indices vanishes by $CC^t=0$. Differentiating the first linear coefficient gives $2pD_{ij}$, and the two cross terms give the displayed general linear fields. The same identities hold for matrix entries of the module, by the pullback differential in (GW3). They can first be computed after all the localizations in GW4. Their right sides are defined without $g^{-1}$ or $c^{-1}$ on (GW8), and the injections of GW4–GW5 prove equality there. The coefficient algebra acts on $R_{\rm rad}$ itself.

In particular for the diagonal symplectic differential $j$, applying (GW9) in both blocks to $\mathcal L(v)$ gives exactly $\mathcal L(jv)$. Only the sums defining $j$ need preserve the chosen finite span of global vectors. Individual quadratic operators need not preserve it. The use of $P_i$ rather than the full row groups is important. For example in two hyperbolic rows and one column the delta module along one isotropic coordinate line has connected row weights all strictly of one sign. In coordinates $a,b$ of opposite weights $-1,1$, its vectors $a^j\partial_b^k\delta$ with $b\delta=\partial_a\delta=0$ have weights $-1-j-k$ since $b\partial_b\delta=-\delta$. Even after adjoining the reflected module to carry the full row group, neither determinant sector contains an invariant under the connected group. The subgroup fixing the selected isotropic projection can see a nonzero section.

For [#472](https://github.com/jiajunma/unipotentrepn/issues/472) use `BMSZ.AC.DualDescent.witt_frame_radial`, `radial_simple_extension` and `finite_symplectic_generators`. Given the ordered chart data at $F$, the two bits (GW2) and $R_{\rm rad}$ recover $N$ by (GW3) and invariant extension in DL1. The full symplectic equivariance of this recovery follows from GW1. The next step will recover $R_{\rm rad}$ itself from a smaller simple using (GW9).
