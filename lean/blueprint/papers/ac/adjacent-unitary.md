# Deleting a good height and comparing the next two signs

[AC companion](README.md) · [#565](https://github.com/jiajunma/unipotentrepn/issues/565) · [#459](https://github.com/jiajunma/unipotentrepn/issues/459) · [#458](https://github.com/jiajunma/unipotentrepn/issues/458) · [Two open tests](ordered-chain.md) · [Counting v4 (7.15)–(7.16)](https://arxiv.org/pdf/2205.05266v4#page=52)

Use the chain and **strong** actions of [UR2](ordered-chain.md#ur2-deck-signs-and-a-stabilizer-obstruction). In this chapter start with any ordinary simple Weyl module $W$ carrying these actions and satisfying both open tests. We will not require a realization of any smaller module by internal invariants. Denote the outside spaces by $P_\epsilon$ with dimensions $p_\epsilon$ for $\epsilon=+,-$, and the next space by $V=V_1$. Thus $p_++p_-=n_0$. Assume the two outside bits $b_0$ are zero. The bit at $V$ can be one.

## UD1. Keeping position tests under transport

We use the following rule for [DL3](differential.md#dl3-fibre-over-a-transitive-orbit). A group acts on position variables $u$ and by linear changes on further position variables $C$. Treat the Weyl algebra in $C$ and any additional factors as coefficient algebra. Suppose the support in $u$ has a dense orbit to which DL3 applies, and use the normal kernel and its fibre $T$ there. Take a finite list of polynomials in commuting $C$ variables which spans a group-stable space. Whether **all** of them act locally nilpotently can be tested on $T$. The same holds for a finite list in the dual variables, separately.

Indeed any principal chart meeting the dense orbit receives an injection from the ordinary simple module. The polynomials commute with localization in $u$ and the ordered normal derivatives in the $u$ chart. Hence their joint test on the localization is equivalent to the test on its normal kernel by DL2. In a frame the action on the kernel is a change of basis in the tested list with regular coefficients by (DL5). A finite commuting list of locally nilpotent operators is jointly nilpotent on each vector above some total degree, by the pigeonhole principle. Thus taking regular linear combinations preserves the test. The inverse frame gives the converse, by faithful extension to the chart. Localization also preserves joint local nilpotence in the forward direction, since the operators commute with the denominators. For the rank of a matrix take the span of minors of each specified size. For ranks of several matrices take their tests separately and use irreducible support to attain all the maxima together, as in [MR2](mixed-rank.md#mr2-commuting-tests).

A second rule concerns position conditions involving both $u$ and $C$. In the full position support over this orbit put $u$ into its fixed frame, transforming $C$ accordingly. The resulting conditions on $C$ are tested on the position support of $T$. In fact in the adapted $u$ chart the ideal $(t)$ of the orbit is locally nilpotent and the normal kernel is exactly the module in (DL5). At any point localization of the module in **all** the positions is nonzero exactly when the localization of the kernel is nonzero. A surviving vector of smallest normal order belongs to that kernel, and localization commutes with its defining finite kernel. The transported kernel is an ordinary product in the position variables after the change of frame, so its support is the product with the support of $T$. This last assertion follows directly from the cyclic-annihilator test of DL1 by extending the coefficient functions. One can equally apply the rule to invariant lists of minors with coefficients depending on $u$, since powers of the ideal of the orbit lower normal order.

## UD2. One split arrow

Let $A_\epsilon:V\to P_\epsilon$ be the two components of $X_1$ and $B_\epsilon:P_\epsilon\to V$ the restrictions of $Y_1$. Let $a_\epsilon,l_\epsilon$ denote their largest ranks on the respective position and exchanged supports. These are ordinary coordinate tests even if only one matrix is treated as positions. A polynomial acts locally nilpotently independently of the other chosen positions. Apply [MR1–MR4](mixed-rank.md) to $A_\epsilon^t$ with the change of basis on $P_\epsilon^*$ and all other Weyl factors as coefficients. The outside action is strong on an ordinary general linear group by the zero bit. It is trivial on the coefficient algebra. Hence
$$
      a_\epsilon+l_\epsilon\le n_1 .
$$
Injectivity and surjectivity in the two tests give $\sum a_\epsilon\ge n_1$ and $\sum l_\epsilon\ge n_1$. Thus
$$
   a_++a_-=n_1,\qquad l_\epsilon=a_{-\epsilon}.
 \tag{UD1}
$$
In particular the image of a maximal $X_1$ is a direct sum $U_+\oplus U_-$ with $U_\epsilon\subset P_\epsilon$ of dimension $a_\epsilon$. Under the outside blocks and $\mathrm{GL}(V)$ these injections form one orbit. It is closed in the open of injections with the two indicated minor lower bounds after imposing the two upper bounds. Use the rank charts of [X2](weyl-orbits.md#x2-orbit-charts-inside-ambient-affine-charts), or ordinary frames on the two images. When $n_1=0$ this says simply that the first arrow is zero.

Identify $V$ with $U_+\oplus U_-$ by a fixed representative. With complements $P_\epsilon=U_\epsilon\oplus C_\epsilon$, the stabilizer has matrices
$$
      \begin{pmatrix} h_\epsilon& *\\0&k_\epsilon\end{pmatrix}
                \text{ on }P_\epsilon,\qquad
                      h_+\oplus h_-\text{ on }V.
$$
For a covered vertex take its prescribed preimage. The normal space is $\bigoplus_\epsilon\operatorname{Hom}(U_{-\epsilon},C_\epsilon)$, by differentiating the individual rank equations, with the full-injection condition open. Apply DL3 with the remaining Weyl algebra as coefficients. Divide the normal-kernel fibre by the determinant character of this normal space, so its stabilizer differential is exactly the strong action on the remaining arrows. The off-diagonal blocks and $k_\epsilon$ then have zero differential and act trivially by the elementary matrices and tori. Only the displayed $h_\epsilon$, their prescribed roots and the unchanged deeper vertices remain. Pull back along the two determinant roots at $U_\epsilon$, multiplying them to give the root at $V$. A bit $b_1$ at $V$ thus becomes the same bit at **both** new outside blocks. Conversely the kernel of this root multiplication acts trivially by these bits. If a block is empty the single nonempty root suffices, and a missing scalar value is fixed separately.

This gives a simple module $W'$ on the tail $X_2,\ldots$ with outside dimensions $(a_+,a_-)$. It is ordinary simple. Indeed DL3 gives equivariant simplicity, and every Weyl submodule is stable by the differential and the generation argument of UR1. These observations apply also to the stabilizers below. Their block triangular parts are additive matrices, their diagonal blocks are general linear groups with possible determinant roots, and any remaining deck elements act by fixed scalars. In particular even when a root preimage is disconnected, the action of those components is determined. To see the last point directly, each diagonal matrix can be built from elementary matrices and diagonal tori. Lift the elementary curves and lift the tori after squaring their parameter. Every element differs from such a product of lifts by a deck element.

The two tail rank tests survive by UD1. The matrix of the first arrow up to orbit and the equivariant class of $W'$ determine $W$, by restoring the normal determinant and applying DL3 and [DL1](differential.md#dl1-extension-from-an-open). The tail action has now been described without referring to its invariant vectors. In particular this operation can be repeated whenever the new outside bit is zero.

## UD3. Freezing the second injection

Assume there are at least two heights and $b_1=0$ as well. Put $a'_\epsilon$ equal to the two outside dimensions after the second step, taking them zero if $n_2=0$. We prove
$$
 \begin{aligned}
         g_1^\epsilon&=p_\epsilon-a_\epsilon,\qquad
         g_2^\epsilon=a_\epsilon-a'_\epsilon,\\
                    &\hspace{3mm}0\le g_2^\epsilon\le g_1^{-\epsilon}.
 \end{aligned}
 \tag{UD2}
$$
On a dense open of the full position support, $X_1$ has the split image of UD2 and $X_1X_2$ has split image of dimensions $a'_\epsilon$. Indeed apply the second rule of UD1 first at $X_1$, where $V$ is identified with the split image, and then use (UD1) on $W'$. This also proves $a'_\epsilon\le a_\epsilon$.

We will now take the two arrows in the other order. Put $D=\operatorname{im}X_2$ and fix a frame for $X_2:V_2\to V$ on the injection open. It is one orbit under $\mathrm{GL}(V)$, with coordinates obtained by completing the columns with coordinate vectors. Pass to the fibre $T_2$ by DL3, keeping $X_1$ and all arrows after $X_2$ as coefficients. The normal space here is zero. Choose $V=D\oplus R$, so
$$
                  r=\dim R=n_1-n_2=c_2,\qquad
                  X_1=(J,C):D\oplus R\to P_+\oplus P_- .
$$
The stabilizer on $V$ has block shape $\left(\begin{smallmatrix}h&H\\0&k\end{smallmatrix}\right)$, with $h$ also acting on $V_2$, $k\in\mathrm{GL}(R)$, $H:R\to D$. The original action at $V$ has descended to the matrix group in the strong convention since $b_1=0$. The possible determinant bit on $V_2$ is retained. Thus $T_2$ is ordinary simple for its coefficient algebra by the argument in UD2.

In $T_2$ the full first reverse arrow still attains rank $n_1$ by UD1, applied to its minors while keeping $X_2$ as position. Hence its projection to $R$ attains rank $r$. This projection is exactly the matrix of derivatives dual to $C$. Its entries commute with the positions $J$. This is why this particular reverse test can be kept in the next restriction.

Restrict $J$ to the orbit of split injections of ranks $a'_\epsilon$. It is dense in the $J$ support by the position rule and the joint ranks just proved, using $D=V_2$ via the fixed frame. We may use $\mathrm{GL}(P_+)\times\mathrm{GL}(P_-)$ and the $h$ block with its roots to transport $J$, taking $H=0$ in the transporting matrices. Use the same chart as in UD2. Denote the two images by $D_\epsilon\subset P_\epsilon$. Write $P_\epsilon=D_\epsilon\oplus \bar P_\epsilon$. Apply DL3, keeping the $C$ variables and the later arrows in the coefficient algebra. Divide by the normal determinant for the $J$ orbit. Denote the resulting ordinary simple coefficient module by $T_J$. In $T_J$ the $C$-derivatives still attain rank $r$ by the first rule of UD1. In its position support the two projected blocks
$$
       Z_\epsilon:R\longrightarrow\bar P_\epsilon
$$
have ranks $g_2^\epsilon$ generically and the stacked map is injective. This is the second rule, since the original images modulo the two $D_\epsilon$ have exactly those dimensions and $X_1$ was injective. If $V_2=0$, both restrictions so far are the identity and $J$ has no columns.

## UD4. Removing the translations

The block $H:R\to D$ in the preceding stabilizer fixes $J$ and acts on $C$ by translation by $-JH$. Its action on the base $J$ is trivial on the entire chart, so the normal determinant introduces no scalar on this subgroup. In the frame at $J$ the translations fill all variables
$$
       S_\epsilon:R\longrightarrow D_\epsilon
$$
in $C$. Their differentials on $T_J$ are the ordinary $S$-derivatives, up to an invertible linear change and sign. Each is locally nilpotent by the polynomial action of the additive group on every vector. Hence
$$
          T_J=\mathbf C[S]\otimes T_0,\qquad
                     T_0=\bigcap \ker\partial_{S_i}.
 \tag{UD3}
$$
For one coordinate, subtract $S^a\partial_S^a w/a!$ from $w$ if $a$ is its largest surviving derivative order. Iterating expresses $w$ in the displayed form and the highest derivative proves uniqueness. The commuting coordinate pairs give (UD3) by induction. Any proper nonzero submodule in the other variables would extend by polynomials to such a submodule of $T_J$. Thus $T_0$ is ordinary simple for the Weyl algebra of $Z=(Z_+,Z_-)$ and the later arrows.

The subgroup
$$
        H_0=\mathrm{GL}(\bar P_+)\times\mathrm{GL}(\bar P_-)
                                               \times\mathrm{GL}(R)
$$
fixes the later arrows. It has ordinary strong action on $Z$ in $T_0$. In fact it acts by block matrices on $C$, with no translations, and on the polynomial factor its vector field kills constants. The normal determinant was removed and all three bits are zero. The $Z$ position ranks are unchanged by the polynomial factor. Also the dual of $Z$ attains rank $r$. Otherwise every full minor of the combined $C$-derivative matrix acts locally nilpotently in (UD3). A minor using an $S$ column in the dual matrix lowers total $S$-degree, and all the other full minors would be locally nilpotent on $T_0$. This contradicts the surviving rank test of UD3.

## UD5. A single rectangular exchange

Here is the small coefficient version of [X7](weyl-orbits.md#x7-the-orbit-picked-out-by-exchange) needed for $Z$. For a split single arrow let an extra coefficient algebra $B$ act, with the vertex groups acting trivially on it. Assume an ordinary simple module for the Weyl algebra tensored with $B$ has ordinary strong vertex action. Then the two open tests, if true separately on it, hold together on the conormal closure of its dense position orbit.

To prove this, let $O$ be that orbit. Use [X5](weyl-orbits.md#x5-existence-and-uniqueness-for-each-orbit) to take the ordinary strong Weyl simple $L_O$ on the arrow alone with dense orbit $O$. A stabilizer on this arrow is connected by [X1](weyl-orbits.md#x1-the-two-spaces-of-arrows). For the original simple with coefficients, (DL4) after dividing out the normal determinant gives zero stabilizer differential. The stabilizer acts trivially after division, by the line argument of X1 on finite spans. In a principal chart through $O$ the localization is thus $\Delta\otimes T$ with $T$ a nonzero $B$-module and $\Delta$ the normal derivative module in (25). Indeed DL3 identifies the normal kernel with the normal determinant bundle tensored with $T$. Commuting the normal derivatives and solving for the tangent fields as in X5 gives all the equations of (25) on a frame tensored with any constant in $T$. DL2 gives exactly the free normal derivatives. The same localization is obtained from $L_O\otimes T$ using X5.

Both global modules inject into this common localization by DL1, for the second by injection on $L_O$ and tensoring over the field. Their images intersect nontrivially by clearing a denominator. The first module is simple, so it embeds in $L_O\otimes T$. A reverse minor locally nilpotent on $L_O$ would be locally nilpotent there too. Consequently the open reverse test survives on $L_O$, whose position orbit is already $O$. Now X6–X7 apply on the single arrow without coefficients. This argument does not require simplicity of the tensor product.

Apply this fact to $T_0$, using the later arrows as coefficients. There is a point $(Z,Y)$ with $Z$ injective of the two stated ranks and $Y:\bar P_+\oplus\bar P_-\to R$ onto, annihilating the orbit tangents. We can also require $Z\in O$ since this is a dense open of the conormal closure. For changes of basis at $R$ and the two endpoints the conormal equations by trace are
$$
                       YZ=0,\qquad Z_\epsilon Y_\epsilon=0 ,
$$
where $Y_\epsilon$ is the restriction to $\bar P_\epsilon$. Thus $ZY$ is odd, kills $\operatorname{im}Z$, and has image all of $\operatorname{im} Z$, the direct sum of the two images of $Z_\epsilon$ since $g_2^++g_2^-=r$. In particular its restriction from $\bar P_\epsilon$ onto the opposite image kills the image of $Z_\epsilon$. Hence
$$
             g_2^{-\epsilon}
                    \le\dim\bar P_\epsilon-g_2^\epsilon
                    =(p_\epsilon-a'_\epsilon)-(a_\epsilon-a'_\epsilon)
                    =g_1^\epsilon .
$$
This proves (UD2). For instance if $g_1^+=0$, all of the next drop has to be positive. If the two heights are equal, both inequalities must be equalities. A missing endpoint creates no exception, since a zero image and the unique zero-dimensional frame have been allowed throughout.

For [#565](https://github.com/jiajunma/unipotentrepn/issues/565) use `BMSZ.AC.MixedUnitary.split_step`, `tail_open_tests` and `adjacent_inequality`. The only passage from separate tests to a joint conormal point is the final **one-arrow** calculation on $T_0$ with ordinary actions. Requiring such a passage for the entire mixed chain would add a twisted equivariance problem.
