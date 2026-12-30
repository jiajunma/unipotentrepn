# Finite modules of compatible fractions

[AC companion](README.md) · [#537](https://github.com/jiajunma/unipotentrepn/issues/537) · [#538](https://github.com/jiajunma/unipotentrepn/issues/538) · [The flag chart and the closed image](eigenflags.md#g2-the-family-before-any-rank-cutoff) · [Projective charts with finite fibre](eigenflags.md#g5-elementary-local-algebra-for-the-projection)

The parabolic ideal argument needs a finite module on the **entire** base. Finiteness of the projection near the top does not by itself give a good filtration. Here is the required elementary lemma, including the case of nonreduced incidence equations. It uses homogeneous fractions, finite products, kernels and images. Everything works over a Noetherian commutative ring $R$.

## PS1. Local equations and sections

Put $S=R[X_0,\ldots,X_m]$, each variable of degree one. For a homogeneous element $u$ of positive degree use the notation $D_+(u)$ for the chart with coordinate ring $(S[1/u])_0$. For an integer $b$ and a finite graded $S$-module $M$ write
$$
 \Gamma_b(M)=\ker\left(
   \prod_i(M[1/X_i])_b
      \longrightarrow \prod_{i<j}(M[1/(X_i X_j)])_b\right),
 \qquad (a_i)\longmapsto(a_j-a_i)_{i<j}.
 \tag{PS1}
$$
When $m=0$ the second product is zero. In any chart with zero localization all sections are zero. For $M=S/J$ at $b=0$ this is the algebra of compatible functions of the projective equations $J$ over $R$. Localization in $R$ commutes with this construction by exactness, since the products are finite. The same holds for the alternating complex of PS2.

We give details on changing charts. Over an affine ring $A$, if $u_i$ give a finite principal cover, the compatible elements of $L[1/u_i]$ for an $A$-module $L$ are exactly $L$. A section zero on the cover is killed by a common power of each $u_i$ and those powers generate $1$. Conversely choose $h$ large enough that the $u_i^h$ times the sections lift to $a_i\in L$. On the $j$th chart the difference between $a_i$ and $u_i^h$ times the $j$th section vanishes on inverting $u_i$. Increase $h$ uniformly, multiplying each lift by the corresponding extra power, to kill all these differences. Choose $\sum c_i u_i^h=1$ and take $\sum c_i a_i$. This proof applies also inside a degree-zero chart to its module of degree-$b$ fractions. Indeed, on the chart $D_+(v)$ restriction to its intersection with $D_+(u)$ amounts to inverting $u^{\deg v}/v^{\deg u}$, by clearing degree. Thus any finite homogeneous cover gives the same compatible fractions by using common intersections.

Suppose now that a closed projective base has already been given by a homogeneous ideal $J_0$, and on its finite charts $D_+(u_i)$ there are finitely generated local ideals agreeing on the overlaps. These include closed schemes in a flag times an affine space. For each generator write $f/u_i^a$ with $f$ homogeneous in $S/J_0$. Its normalized numerator on chart $j$ belongs to the specified ideal there after inverting $u_i$. More explicitly, choose first a common degree $l$ divisible by every $\deg u_j$, with $l\ge\deg f$. Multiply $f$ by $u_i^{(l-\deg f)/\deg u_i}$ to get $F$ of degree $l$. Then $F/u_j^{l/\deg u_j}$ belongs to the ideal on $j$ after inverting the degree-zero fraction
$$
                 u_i^{l/\deg u_i}/u_j^{l/\deg u_j}.
$$
Multiplying $F$ by an extra sufficiently large power of $u_i^{l/\deg u_i}$ works on all charts at once. Adjoin the resulting homogeneous numerators to $J_0$. Their restrictions generate exactly the given ideals on all charts. This argument keeps the local ideal itself, including its powers and any nilpotents. Choose $l>0$ even for a constant numerator.

One can start with the coordinate charts on all of projective space, adding the unit ideal on charts disjoint from the incidence. For Grassmannians take the exterior coordinates of [G2](eigenflags.md#g2-the-family-before-any-rank-cutoff). Several flags can be embedded in one projective space by tensoring their nonzero exterior vectors. The rank-one equations on the flattenings cut out the product on its standard charts. Indeed normalize a nonzero tensor coordinate to $1$, take the single-slot variations as coordinates, and factor a general entry by changing one slot at a time using a $2$-minor. This gives the inverse on rings. Inside the product, the inclusion of successive planes is the vanishing of the composition of the smaller frame with the quotient by the larger one. Together with isotropy when required these are closed equations.

## PS2. One Laurent monomial at a time

For $0\le p\le m$ let
$$
   C^p(M)_b=
    \bigoplus_{\substack{I\subseteq\{0,\ldots,m\}\\ |I|=p+1}}
                 (M[1/\prod_{i\in I}X_i])_b.
$$
Take zero terms outside this range. The differential sends a family to the alternating sum of its restrictions, deleting each index of the ordered target set with sign $(-1)^{\text{position}}$ counted from zero. Deleting two in opposite orders gives opposite signs, so $d^2=0$. Write $H^p_b(M)$ for kernel modulo image. In particular $H^0_b=\Gamma_b$. The terms are exact functors on degree-preserving short exact sequences by localization and taking graded pieces.

First take $M=S$ or any shift, absorbing the shift into $b$. Split the complex by exponent vectors $\nu\in\mathbf Z^{m+1}$ of sum $b$, including negative entries. Each element has finite support in $\nu$. A monomial occurs in the term for $I$ precisely if $I$ contains
$$
                  T=\{i:\nu_i<0\}.
$$
The restriction maps on its copies of $R$ are identities whenever the source copy occurs. There are just three calculations.

* When $T$ is nonempty and proper, choose $v\notin T$. A contracting map at $I$ reads the value at $I\cup\{v\}$ with sign $(-1)^{\#\{i\in I:i<v\}}$ if $v\notin I$, and gives zero otherwise. Only allowed nonempty $I$ are output. In $dh+hd$ the insertion and deletion of $v$ give the identity. All other pairs cancel, including omitted terms where a required negative index would be absent.
* When $T$ is empty, allow also the empty set at degree $-1$ and use the same contraction with any $v$. Removing that term leaves just the constant family in degree zero.
* When $T$ is the full set, there is only a copy in degree $m$.

There are finitely many exponent vectors of the specified sum with all entries nonnegative or with all negative. These are the only contributions. This proves finite generation of every $H^p_b$ for a finite sum of graded free shifts, even when $m=0$ and both possible contributions are tested in degree zero.

## PS3. A bounded list of presentations

For any finite graded $M$ take a homogeneous finite free presentation step $F\to M$ with kernel $L$. The latter is finite by the polynomial basis theorem, and has homogeneous generators by taking components. At each $p$ we use only the following sequence, exact at its middle term.
$$
              H^p_b(F)\longrightarrow H^p_b(M)
                               \longrightarrow H^{p+1}_b(L).
$$
Lift a cycle to the term of $F$ and take the differential, now in $L$. It is a cycle. Changing the lift adds a boundary in $L$, and a boundary in $M$ lifts to one in $F$. If the resulting class vanishes, subtract a term of $L$ from the lift to get a cycle of $F$. This proves the stated exactness.

Start above $m$ where the next group is zero. Descend on $p$, proving the assertion for **all** finite graded modules at the given index. By PS2 the image from $F$ is finite over $R$, while the remaining quotient embeds in a finite module by induction and is finite since $R$ is Noetherian. Lifting generators proves finiteness in the middle. In particular
$$
               \Gamma_b(M)\ \text{is a finite } R\text{-module}.
 \tag{PS3}
$$
Computing just this conclusion uses at most $m+1$ free covers, ending with a cover for the $m$th successive kernel. There is no requirement that the next kernel be free. A zero incidence has zero fractions on every chart, hence zero sections.

In the application $R$ is a symmetric algebra with its **own** grading by matrix degree. It has degree zero in the projective grading of PS1. The additional grading is compatible on incidence charts because the matrix equations are homogeneous and the frame changes have matrix degree zero. Thus the section module is also a direct sum of matrix degrees. A section has finitely many such components, by the finiteness of the cover and the use of projective denominators only. Any submodule stable by matrix degree is finite over $R$ by (PS3) and can be generated by homogeneous elements.

For [#537](https://github.com/jiajunma/unipotentrepn/issues/537) the intended declarations in `BMSZ.AC.ProjectiveSections` are `realize_closed_charts`, `localization` and `finite_glued`. An implementation may use only the unnormalized polynomial charts and homogeneous localizations. No comparison with derived pushforward is needed.
