# The modular character in the power chart

[JAMS Proposition 9.5, #689](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[Both translations](product-translations.md) ·
[Power lifts](radical-power.md)

## L11. Measure on the two real skew layers

Let $X,Z$ be the two real subspaces of complex matrices with the
prescribed bracket correction $b:X\times X\to Z$. Use their Borel
structures and additive Haar measures $\nu_X,\nu_Z$. Write $\nu$
for the product. These finite dimensional real subspaces are second
countable, and the matrix norm can be taken entrywise. Both measures
are sigma finite by local compactness and second countability.
The product is additive Haar, also for zero dimensional layers.

Use the actual multiplication
$$
 B((x,z),(y,t))=(x+y,z+b(x,y)+t).
$$
The correction and the whole law are continuous by the two matrix
continuity results, hence measurable for the product structures.
Both translations of addition preserve $\nu_X$. Fixing either input
of $B$, the map on the first coordinate is such a translation.
For each value of the variable first coordinate, the second
coordinate undergoes translation by a measurable shift and hence
preserves $\nu_Z$. The triangular layer lemma gives preservation
of $\nu$ for either choice of fixed input. There is no change of
order of the two arguments of the correction.

## L12. The measure on the actual subgroup

Use a second countable Hausdorff topological group $H$ with its
Borel structure, subgroups $L,P$ as in L10 and $P$ locally compact.
Assume an s-finite left Haar measure $\mu$ on $L$, right invariant
for the modulus computation. The coordinate homeomorphism $q$ of
L10 uses the power lift on $X\times Z$. For $p=q(k,a)$ its left
translation in the chart sends
$$
       (t,x)\longmapsto(kt,B(A_t^{-1}a,x)).
$$
The variable shift is continuous by L9 and therefore measurable.
By L11 and the left chart lemma, $q_*(\mu\times\nu)$ is a left
Haar measure. This part uses only the left Haar property of $\mu$.
For right translation the coordinates are
$$
       (t,x)\longmapsto(tk,B(A_k^{-1}x,a)).
$$
Right invariance of $\mu$ removes the first translation. The final
translation by $a$ preserves $\nu$ by L11. The inverse linear map
in the integral contributes the absolute determinant of the
**forward** real map. The right chart theorem thus identifies the
intrinsic modular character at $p$ with $|\det_{\mathbb R} A_k|$.

## L13. Recovering the normalization

Take $q,A$ simultaneously from L10. The two-sided calculation of
L12 determines the modulus for each $p$. Applying $q^{-1}$ to
$p=q(k,a)$ gives $k=(q^{-1}p)_1$, so the linear action in the
formula is the prescribed diagonal sandwich on both layers.
Taking the nonnegative square root gives the positive half factor.
Its square is the displayed absolute determinant by the half-factor
identity. This computation includes all lifts in $P$. It still
requires the specified chart data, the indicated topology and the
two-sided Haar measure on $L$. Comparing the radical with each
classical frame, evaluating the determinant in that frame and
applying this factor to the actual induced action remain separate.

[The compact normalization](power-normalization.md) uses this determinant in the integral and the translated section.
