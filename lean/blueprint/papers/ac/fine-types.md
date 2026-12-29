# Distinguishing sign blocks on a single exterior type

[AC companion](README.md) · [#610](https://github.com/jiajunma/unipotentrepn/issues/610) · [#9](https://github.com/jiajunma/unipotentrepn/issues/9) · [#15](https://github.com/jiajunma/unipotentrepn/issues/15) · [Counting v4 §§2.4 and 9](https://arxiv.org/abs/2205.05266v4) · [C07](../../../../papers/BMSZ_correction.tex#L112)

A sign allocation can disappear in the top cycle. At two size-one blocks in real GL the allocations with zero or two signs give the same stabilizer character. The exterior degree separates these two. Even the degree can coincide for different allocations, for instance one block of size three and three blocks of size one. We give operators on that one compact type which recover all the signed heights. The proof works also for the **fine constituent** in the corrected Proposition 9.3 before irreducibility is known.

## FT1. The line on which to evaluate

Use the following groups, with their specified compact groups. Write $E=\mathbf C^n$.

| Group | Compact action on $E$ | Test $W_r$ |
|---|---|---|
| $\mathrm{GL}_n(\mathbf R)$ | defining orthogonal | $\bigwedge^r E$ |
| $\mathrm{SO}(n,n+\delta)$, $\delta=0,1$ | first orthogonal factor | $\bigwedge^r E$ |
| $\mathrm{Mp}_{2n}(\mathbf R)$ | defining unitary | $\bigwedge^r E$ times the common sheet character |

The orthogonal groups here retain the full real determinant-one group. For the second row use the chosen maximal real isotropic flag. Choose bases so that its isotropic vectors are sums of corresponding positive and negative basis vectors. Changing the final orientation in the split even case can be done on the negative factor, leaving the positive factor unchanged. In the third row the sheet means the character of the compact determinant cover restricting to the chosen genuine character of (2.15) on the linear subgroup. Use it also in all minimal characters below. It has zero differential on the real linear Levi. In the compact realization this is the square root in [C1](compact.md#c1-the-actual-groups), or its inverse in the reciprocal convention.

Use the upper minimal parabolic $B_0=M_0 A_0 N_0$. All three groups have a real split torus of rank $n$, with coordinates on the ordered lines of the flag. The positive part has entries $a_i>0$ there, and inverse entries on dual lines if present. After taking out the sheet, $M_0$ acts by all independent signs on these coordinates. Indeed the compact stabilizer of the complete real flag in GL preserves the successive orthogonal lines. In the orthogonal pair it acts with matching signs on the two lists, and with determinant one on the remaining space of dimension $\delta$. In the symplectic case the orthogonal changes of a real Lagrangian extend to the dual block and one takes their inverse image in the cover. The Lie algebra splits as a vector space
$$
          \mathfrak g=\mathfrak a\oplus\mathfrak n\oplus\mathfrak k.
$$
Use the compact plus triangular decomposition in [C1](compact.md#c1-the-actual-groups) for successive flag steps, or pair strict root spaces under the Cartan involution. The compact stabilizer is finite, so the sum is direct. The compact groups are transitive on the corresponding real flag spaces, using [F4](blocks.md#f4-the-determinant-one-calculation) for the orientation and ordinary orthonormal frames inside each plane.

Let $P(\varepsilon,\nu)$ denote the compact-finite normalized minimal induction, with sign bits $\varepsilon_i$, complex exponent $\prod a_i^{\nu_i}$ and the fixed sheet when required. The half modulus is extra. Use the left covariance and right translation of [C3](compact.md#c3-compact-finite-normalized-sections). For $I=\{i:\varepsilon_i=1\}$, evaluation at $1$ identifies
$$
 \operatorname{Hom}_{K_0}(W_j,P(\varepsilon,\nu))
 =\begin{cases}
       \mathbf C\,\ell_I & j=|I|,\\
       0                 & j\ne|I|,
   \end{cases}
$$
where $\ell_I$ extracts the ordered basis wedge with indices $I$. To check this, a compact map with evaluation $\ell$ is $w\mapsto(k\mapsto\ell(k w))$, and the exact condition on $\ell$ is equivariance for $M_0$. Independent signs separate all the basis wedges. They also show irreducibility of $W_j$ since permutations act transitively on the wedges and can be lifted to the actual compact group. In the orthogonal pair a change of determinant on the first factor is matched on the second. In the metaplectic case divide out the common character in this calculation.

Now take positive sizes $b_i$ summing to $n$ and sign bits $s_i$ on the real linear blocks. Induce their scalar characters with the same sheet convention. This module embeds in the preceding minimal induction with the list
$$
          (\varepsilon,\nu)=
       \coprod_i \big((s_i,\ldots,s_i),-\rho_{b_i}\big),
    \qquad  \rho_b=((b+1)/2-j)_{1\le j\le b}.
 \tag{FT1}
$$
Indeed a section for the larger parabolic already satisfies its restriction to the minimal flag. The ratio of the two half moduli is the product of the internal linear half moduli by [F2](blocks.md#f2-inducing-in-stages-on-the-actual-sections). Their exponents are $\rho_b$ by multiplying the ratios $a_i/a_j$ for $i<j$. This explains the minus sign. The distinguished wedge functional is equivariant on the entire compact block subgroup since it uses exactly the full sign blocks. Thus the compact multiplicities agree with the minimal calculation for every $W_j$. This includes degree zero and the empty flag. On any finite-length such induction, compact projection therefore puts $W_r$, $r=\sum s_i b_i$, in exactly one simple factor including multiplicity.

## FT2. A polynomial on the multiplicity space

Take $r=|I|$. For an invariant tensor $D=\sum u_\alpha\otimes T_\alpha$ in
$$
       \left(U(\mathfrak g)\otimes\operatorname{End}W_r\right)^{K_0}
$$
let it send a compact map $f$ to the compact map
$$
        w\longmapsto\sum_\alpha \pi(u_\alpha) f(T_\alpha w).
$$
Invariance gives equivariance by conjugating both factors. This operation commutes with pair morphisms, and the scalar on the line in FT1 is the same on every subquotient retaining that line. Indeed compact maps lift through quotients by averaging a lift on a finite span. The two nonzero maps of lines for the inclusion and the projection are isomorphisms.

For a word bound $d$ on the first factor, this scalar $p_D(\varepsilon,\nu)$ is a polynomial in $\nu$ of degree at most $d$. To compute it evaluate on the basis wedge $I$ at $1$. Order the word with the upper triangular letters first and compact letters last, by PBW. At the identity the former act by evaluation of the character differential with its half modulus, with radical letters giving zero. The latter act on the finite-dimensional compact type before evaluation. The part of degree $d$ thus uses only the projection onto $\mathfrak a$ along $\mathfrak n+\mathfrak k$ on every letter of the top symbol. All reordering brackets have lower word order. Equivalently evaluate that symbol at the functional $\lambda_\nu$ restricting to $\nu$ on $\mathfrak a$ and vanishing on $\mathfrak n+\mathfrak k$, then take its $I,I$ entry.

For every integer $m\ge1$ we can choose a tensor $D_m$ of order $2m$ whose scalar has degree-$2m$ term
$$
                       \sum_{i\in I}\nu_i^{2m}.
 \tag{FT2}
$$
For GL identify the dual by trace, project along the compact directions to the symmetric matrix $x$ and use $x^{2m}$ on $E$. For the other two rows use half trace in the defining complex space. The split torus in the isotropic basis has opposite entries on the two blocks, so the element with entries $\nu_i,-\nu_i$ represents $\lambda_\nu$ by triangularity and trace orthogonality to $\mathfrak k$. Its remaining entry in odd dimension is zero.

* In the orthogonal pair, in positive and negative bases the noncompact matrix has off-diagonal blocks $Q,Q^t$. Use $(QQ^t)^m$ on $E$. The torus gives $Q=(\operatorname{diag}\nu,0)$ with the last empty or zero column omitted as appropriate.
* In the symplectic pair use the eigenspaces for the compact complex structure, identified with $E,E^\vee$. The two off-diagonal blocks $Q,R$ are symmetric, and $QR$ acts on $E$ by conjugation. The torus interchanges each such pair of basis lines with product $\nu_i^2$, as the eigenvectors of the complex structure are sums and differences of a real vector and $i$ times its dual partner. Use $(QR)^m$.

In each case send the selected endomorphism to the sum of its actions on the $r$ wedge slots and act trivially on the twisting line. This is an equivariant polynomial in the dual variable, hence an invariant tensor in $\operatorname{Sym}^{2m}\mathfrak g\otimes\operatorname{End}W_r$. Symmetrize the first factor by averaging all word orders. Its symbol has exactly the diagonal just computed. At $r=0$ the zero tensor suffices.

## FT3. Permuting two adjacent lines

For every $D$ of FT2 the polynomial is invariant under **simultaneous** permutation of signs and coordinates. It suffices to prove this for adjacent transpositions at a dense set of parameters. Merge just the two adjacent positions in the ordinary linear flag. This gives a real $\mathrm{GL}_2$ block, acting on the two lines and by the contragredient on the paired ones when present. In the metaplectic case remove the fixed character on this Levi and restore it after the calculation. All other linear factors keep their characters.

Here is the entire rank-two intertwining calculation. For the compact circle use rotations
$$
 k_\theta=\begin{pmatrix}\cos\theta&-\sin\theta\\
                         \sin\theta& \cos\theta\end{pmatrix}.
$$
Restriction to the circle determines a compact-finite function on $\mathrm O(2)$ by the left signs. Its basis consists of $e_j(\theta)=\exp(ij\theta)$ with $j\equiv\varepsilon_1+\varepsilon_2\bmod2$. This follows by diagonalizing rotations on finite spans. Right translation by $\operatorname{diag}(1,-1)$ sends $e_j$ to $(-1)^{\varepsilon_2}e_{-j}$. Write $v=\nu_1-\nu_2$ and $H=\operatorname{diag}(1,-1)$. Then
$$
   d\pi(H)e_j=\tfrac12(v+1+j)e_{j+2}
                    +\tfrac12(v+1-j)e_{j-2}.
$$
Indeed $\operatorname{Ad}(k_\theta)H=\cos(2\theta)H+\sin(2\theta)(2E_{12}+J)$ for $J=E_{21}-E_{12}$ the rotation generator. The character derivative on $H$ is $v+1$. The central identity acts by $\nu_1+\nu_2$.

For $v\notin\mathbf Z$ the map $e_j\mapsto a_j e_j$ from these data to the swapped data is determined up to a common nonzero factor by
$$
                       \frac{a_{j+2}}{a_j}
                         =\frac{1-v+j}{1+v+j}.
$$
Take one nonzero starting value and solve in both directions. The formula intertwines both terms in $d\pi(H)$, by using it also at $j-2$. It gives $a_{-j}=(-1)^{\varepsilon_1+\varepsilon_2}a_j$, starting with $j=0$ in even parity and the ratio at $j=-1$ in odd parity, which is $-1$. This checks the reflection. It intertwines the whole Lie algebra since rotations, $H$, their brackets and the identity span it. All coefficients are nonzero.

This pair isomorphism can be induced on compact-finite vectors directly. Use the formula of F2 and evaluate an outer compact section on its compact argument. A finite span under the outer compact group gives values in a finite span under the compact block subgroup by covariance. Thus the inner intertwiner applies pointwise. Conversely a compact-finite section with this covariance and values in the inner compact-finite module gives the ordinary minimal compact section by evaluation. The two operations are inverse by the covariance, and the differentiated actions agree. In fact the outer infinitesimal action in a compact chart differentiates the compact argument and adds the inner parabolic differential and the scalar modulus. The intertwiner commutes with each term. This also proves the assertion when there are other fixed scalar factors or a common central cover. No continuity of a parameter-dependent intertwiner at a singular parameter is needed.

By naturality the two scalars of FT2 agree for these parameters. For fixed signs the difference is a polynomial which vanishes for all nonintegral $v$ and all remaining coordinates. First regard $v$ as one variable with the sum and the other entries fixed. Infinitely many zeros give the identity, hence all adjacent exchanges are valid at the level of scalars, including repeated and singular entries.

## FT4. Recovering the sign multiplicities

Suppose the full list of block sizes is fixed. Two isomorphic factors retaining the tested type must have the same $r$ by FT1, and the same scalars by FT2. We show they have identical multisets of sizes on their sign blocks.

By FT3, place all marked coordinates first. The polynomial for $D_m$ now has the same expression for both factors and is separately symmetric in the two sets. Subtract the power sum (FT2). The remainder is a polynomial in the two lists of power sums of degrees at most $2m-1$ with coefficients depending only on the group, $r$ and the chosen operator. To check this directly, products of power sums give the sums over distinct indices plus terms with equal indices combined. Induct on the number of indices to subtract the latter. Averaging ordinary monomials over each permutation group yields a spanning family of such distinct-index sums up to scalar, and the operation respects total degree.

By (FT1) odd power sums vanish **in each list**. The total power sums are fixed by the block sizes. Thus, starting at $m=1$, equality of the scalars forces equality of the two marked power sums of degree $2m$ at every step. This inference needs only permutations. All sign reflections of a real Weyl group can be omitted. Degree zero is the known cardinality $r$.

The multiset of the marked squared coordinates is determined by these moments. For each possible value use the polynomial equal to one there and zero on all the others, obtained by the product of the corresponding normalized linear differences. Sum over the marked list. This uses only the moments up to one less than the number of distinct possible values, with the empty list immediate. Now recover the largest size $b$ first. A copy of its string contributes two occurrences of $((b-1)/2)^2$ if $b>1$ and one zero if $b=1$. No smaller size contributes to its largest value. Read the number of marked copies, subtract their entire strings, then descend. In particular at $n=6$, $b=(3,1,1,1)$, marking the first block gives second moment two and marking all three singletons gives zero at the same exterior degree three.

For the real painting, erase the $d$'s. The remaining height is $b$ or $b-1$, its even part filled by dots and the possible last box by $c$. The erased boxes must be a suffix of each equal-height run. Conversely any such collection gives a legal painting, since the two remaining heights and their even parts are weakly decreasing. This is also [the sign test and inverse construction](../../../CombUnipotent/CountingProof/AReal.lean). Thus the recovered numbers determine the painting itself.

In [AI6](type-induction.md#ai6-characters-in-counting-and-examples) the real GL inductions already have rank one and are simple with the prescribed ideal. The preceding proof distinguishes them all. For the entirely bad groups [F6](blocks.md#f6-all-top-terms-for-counting-93) supplies the incidences of the tested type. The calculation proves injectivity on their **fine factors** exactly in the order needed for C07. For $D^*$ the inducing list has no sign choices by [LR2](linear-rigidity.md#lr2-the-actual-normalized-models). In all cases separation is independent of proving the absence of other simple factors. For [#610](https://github.com/jiajunma/unipotentrepn/issues/610) take `BMSZ.AC.Fine.exterior_character`, `recover_signed_rows` and `distinct_fine_factors`. Only the scalar polynomial, its adjacent invariance and its top part are required from minimal series.
