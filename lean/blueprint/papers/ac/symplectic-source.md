# A smaller orthogonal module from a symplectic symbol

[AC companion](README.md) · [#461](https://github.com/jiajunma/unipotentrepn/issues/461) · [JAMS 5.3](https://doi.org/10.1090/jams/1082) · [The coupled simple](coupled.md) · [The simultaneous ranks](mixed-rank.md)

Assume the target has type $C$ or $M$ with a nonempty good parameter. Let $M$ be **any** simple pair module killed by $I_\lambda$, genuine in type $M$. Fix a signed orbit $F$ with nonzero coefficient in its AC. We give a rule producing a smaller simple $T$ and a signed orbit $F'$ with
$$
                  0< m_F(M)\le m_{F'}(T),
 \tag{SC}
$$
where $m$ denotes the dimension of the full stabilizer class. If the first excess $d$ is zero the two numbers are equal, the signed signature for $T$ is determined by $F$, and the assignment is injective on the set of such $M$ at this fixed $F$. This includes parameters with ties further down the list. The proof works entirely for pair modules.

## SC1. Choosing which positions to keep

Use the notation of [OQ1–OQ3](coupled.md), with $W$ symplectic of dimension $2r$ and $V$ orthogonal of dimension $n$. The compact matrix group on $W$ preserves its two dual spaces $W_+,W_-$ for the normalized involution. We have $n$ even for type $C$, odd for type $M$. At a joint point $f$ over $F$ write
$$
                    f=(X_+,X_-),\qquad X_\pm:W_\pm\to V.
$$
The two images are orthogonal by the vanishing of the compact moment, equivalently by oddness of $x=f^* f$. Their sum is nondegenerate of codimension $d$ by OQ3. The intersection and the individual radicals are perpendicular to the whole sum, so both images are nondegenerate and the sum is direct. Put $a_\pm=\operatorname{rank}X_\pm$. Their values are determined by $F$ since $\ker f=\ker x$.

Take $X_+$ for the position on the Weyl factor. Trace and the forms identify the opposite block with the derivative symbols, up to a scalar and transpose preserving its rank. Indeed the symplectic form pairs these blocks perfectly and vanishes within each. Normal ordering gives the Weyl operators of [O1](oscillator.md#o1-the-algebra-on-which-to-compare-operators). The full Fourier exchange uses $X_-$ as position. The two compact factors in OQ2 are the general linear group on $W_+$ with its specified cover, and the full $\mathrm O(V)$. Both actions preserve these polarizations. On positions $X: R\to V$ with $R=W_\epsilon$, the action is $X\mapsto hXg^{-1}$. The compact general linear moment is therefore the pullback field plus $\frac n2\operatorname{tr}$ on the matrix Lie algebra of $R$. When using $R=W_-$, the matrix parameter is the inverse transpose of that for $W_+$, so the trace changes sign in the original parameter.

Let $k_\pm$ be the largest ranks on the two coordinate supports. The dilation by the general linear center acts trivially on $B'$. Hence [DL5](differential.md#dl5-two-changes-of-degrees) identifies the order and Bernstein symbols in each polarization. The projection of order support is precisely coordinate support by the first nonzero localized level argument of [X6](weyl-orbits.md#x6-the-two-filtrations-have-the-same-support). The levels in order are finite modules over the position ring since the coefficient filtration has finite levels. By (OQ5) the joint point is present, so $k_\pm\ge a_\pm$.

On every ordinary simple summand in OQ2 the same maxima $k_\pm$ occur, since all isotypic parts are translates and the actions preserve ranks. The connected general linear group, or its connected determinant cover in positive dimension, preserves each ordinary summand by the Lie condition. Remove the scalar term by the power $\det_R^{-n/2}$, taking the prescribed square root when necessary. The action now factors through the matrix group, since the genuine deck scalar has been canceled. For $R=0$ the rank conclusion is immediate. Apply [MR1–MR4](mixed-rank.md) on one summand. This gives
$$
       a_++a_-=n-d,\qquad k_++k_-\le n .
$$
By [H2](histories.md#h2-checking-the-shapes), $d\in\{0,1\}$. Choose $\epsilon=+$ if $k_+=a_+$, otherwise choose $\epsilon=-$. Thus $k_\epsilon=a_\epsilon$ in either case. When $d=0$ both equalities hold and the choice is always $+$.

## SC2. The stabilizer calculation

Write $R=W_\epsilon$, $a=a_\epsilon$ and $U=\operatorname{im} X_\epsilon$. On the coordinate support of $X=X_\epsilon$ the rank-$a$ matrices with nondegenerate image form one orbit, open by the minors of $X^t X$ and closed within the ambient open where that Gram rank is at least $a$ and the support has rank at most $a$. More precisely the equation $\operatorname{rank}X\le a$ cuts the orbit in that open. Indeed the compact general linear group changes the kernel and basis, and the full orthogonal group carries one orthogonal decomposition to another. In a pivot chart the remaining block minus its prescribed value is the normal coordinate as in MR3. Nondegeneracy is an extra open condition only. Transporters are given by choosing bases on the image and its perpendicular and orthonormalizing both by elimination with square roots of units, then matching the surjection using a kernel basis. They also lift to the determinant cover by a square root. The infinitesimal action spans the tangent space since arbitrary variations into the image are supplied by the general linear factor and arbitrary variations from the image into its complement by the off-diagonal skew block. Thus [DL3](differential.md#dl3-fibre-over-a-transitive-orbit) applies.

Split $R$ into a copy of $U$ and $R_0=\ker X$. The stabilizer in matrix coordinates consists of
$$
       g=\begin{pmatrix}h_1&0\\ c&l\end{pmatrix},
       \qquad h=h_1\oplus h_2\in\mathrm O(U)\times\mathrm O(U^\perp),
       \qquad l\in\mathrm{GL}(R_0)
$$
with arbitrary $c$. In type $M$ take its full preimage. The normal space is $\operatorname{Hom}(R_0,U^\perp)$, as seen by taking the linear part of the remaining block. Its trace on a stabilizer Lie element is $-(n-a)\operatorname{tr}(l_{\rm Lie})$. Both orthogonal blocks have trace zero. If $T_0$ is the normal-kernel fibre in DL3, formula (DL4) gives
$$
         d_{T_0}=d_{B'}(h_{\rm Lie})
                          +(a-n/2)\operatorname{tr}(l_{\rm Lie}) .
$$
Here $d_{B'}$ denotes the original Lie generators acting through $B'$ on this fibre. Define
$$
                   T=\det_R^{\,n/2-a}\otimes T_0 .
 \tag{SC2}
$$
In type $M$ the half determinant for $R=W_-$ is the inverse of the one for $W_+$. The exponent in (SC2) cancels the deck action also for the zero-dimensional space. The matrix kernel of the projection to the two orthogonal groups now has zero differential, so it acts trivially by elementary additive matrices and general linear elimination. It is connected even when $a=0$ or $a=r$. The projection is onto both full orthogonal groups, with no restriction on their determinants. Consequently $T$ is a simple module for $B'$ and this full compact pair, with differential equal to the given compact letters. Its group action is algebraic, and it is finitely generated by DL3.

We spell out admissibility as a pair module, meaning finite multiplicity of compact types here. This argument will also apply in the reverse direction. A finite compact generating span followed by PBW degrees gives a finite symbol module on the smaller compact nilpotent slice by [SR4](single-reduction.md#sr4-central-action-quotient-and-support). There are finitely many signed orbits. In any such equivariant finite module first filter by powers of the radical of its annihilator, stopping by Noetherianity. On a reduced support restrict to the union of open orbits. Its sections have finite multiplicity of each finite-dimensional compact type. Evaluation at one point per orbit embeds the space of equivariant maps from the type into the sum of ordinary maps to the finite fibres, since translates recover every value. The kernel of restriction is a finite submodule supported on the remaining orbits. To see the support assertion take a finite principal cover of the open and clear denominators as in DL1. Induction on the number of orbits, repeating the finite radical filtration, proves the claim. Compact averaging splits each finite filtration step of the original module, so the same bound holds before taking symbols. Thus these are Harish–Chandra modules in the required algebraic sense. A smooth realization of a smaller simple is unnecessary for induction.

## SC3. The sign and the length

Give $U$ sign $-\epsilon$ and $U^\perp$ sign $\epsilon$. Then $f$ reverses signs, including on the unused part of $V$. In the notation of [T1](doubling.md#t1-a-point-of-the-joint-space), $V$ is the target quotient with its signs reversed, plus a space of dimension $d$ in sign $\epsilon$. In particular the smaller signed orbit $F'$ of $z=y/2$ is obtained by shortening the chains as in T1 and adding $d$ length-one chains of this sign. Scaling a nilpotent by a nonzero scalar preserves the signed orbit by the chain dilation in [OF4](half-trace.md#of4-splitting-with-the-grading-retained). By OQ3 the shape of $F'$ is exactly the one for the shorter dual list. The smaller compact pair of SC2 is thereby ordered, with $U$ in the second position when $\epsilon=+$.

Compare the Bernstein symbol of $N$ with the symbol in the chart (SC2) by DL5. Over $X$ the equations (DL6) impose exactly the compact general linear moment and the **sum** of the orthogonal Weyl moment and $z$. Their signs are those of [OQ3](coupled.md#oq3-reading-the-original-cycle), in particular $z=y/2$. The remaining derivative variables are independent normal coordinates by DL4. The symbol of $T$ at $F'$ is a bundle on the reduced orbit by [OF1](half-trace.md#of1-equations-on-the-compact-slice). Character shifts in (SC2) do not affect its rank. Consequently the local symbol computed by DL4 has length $m_{F'}(T)$ at the component through the joint point. Indeed near this point the smaller module is pulled back from that orbit, the normal variables are free, and a rank minor keeps the outside point on the same top. The equality of supports ensures that the smaller orbit occurs. Generic lengths are intrinsic by [OQ4](coupled.md#oq4-what-can-be-changed-in-a-filtration). The original Bernstein symbol is a bundle on the reduced joint top, so its fibre has exactly that dimension. Taking invariants by the complement group of order at most two in (OQ5) proves (SC), with equality for $d=0$.

For a fixed contributing $F$ and the chosen $\epsilon$, the rank $a$, position orbit, ordered signature and determinant in (SC2) are all specified. A smaller isomorphism gives an isomorphism of the stabilizer modules after undoing (SC2), hence an isomorphism of the original $N$ by DL3 and DL1, and of $M$ by (OQ3). In particular in excess zero the assignment to the smaller simple is injective on the indicated set. When $d=1$ we keep the polarization and do not identify the two possible residual signs.

**Checks.** At $a=0$ the normal trace is $-n\operatorname{tr}$, so (SC2) uses $+n/2$ to cancel the total $-n/2$ on the kernel. At $a=r$ there is no kernel trace. At $d=0$ a zero $U^\perp$ gives the trivial second isometry group. For a balanced first pair in $C$ or $M$ the residual orthogonal line has a reflection, and the inequality in (SC) uses its invariant subspace. These cases illustrate why neither the genuine character nor the complement may be removed before evaluation.

For [#461](https://github.com/jiajunma/unipotentrepn/issues/461) use `BMSZ.AC.DualDescent.symplectic_source`, `symplectic_rank_bound` and `symplectic_recovery`. The smaller module is obtained from an orbit of positions determined by a support test. The only induction hypothesis used later will be a statement about all smaller **pair modules** at their own maximal ideal.
