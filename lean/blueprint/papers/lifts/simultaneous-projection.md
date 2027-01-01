# Simultaneous approximation for two fixed projections

[JAMS A-2.1 #809](https://github.com/jiajunma/unipotentrepn/issues/809) ·
[The column representation](column-isometry.md) ·
[The projection into the real orbit hull](../../../CombUnipotent/Unitary/UFOrbitProjection.lean)

## The same convex combination on both spaces

Use a group $K$ with linear isometric actions $R$ and $S$ on the real
Hilbert spaces $E$ and $F$. The complex unitary actions of the column
construction give such actions on restriction of scalars. Write $P_R$
and $P_S$ for the orthogonal projections onto their closed fixed spaces.

On the Hilbert direct sum let $D(k)(x,y)=(R(k)x,S(k)y)$. It acts
isometrically because the squared norm is the sum of squared norms.
The identity and multiplication laws hold in each coordinate.
A pair is fixed exactly when its two entries are individually fixed.
The pair $(P_Rx,P_Sy)$ is therefore fixed. For every fixed pair
$(z,w)$ the inner product of the difference with this test vector is
$$
 \langle x-P_Rx,z\rangle+\langle y-P_Sy,w\rangle=0.
$$
Thus the pair is the orthogonal projection for the diagonal action.
In particular the [orbit projection theorem](../../../CombUnipotent/Unitary/UFOrbitProjection.lean)
gives
$$
 (P_Rx,P_Sy)\in
 \overline{\operatorname{conv}_{\mathbf R}
 \{(R(k)x,S(k)y):k\in K\}}.                              \tag{F7}
$$
All closures here are norm closures. Equivalently take the projected
point for $D$, test its orthogonality separately on $(z,0)$ and $(0,w)$,
and apply the uniqueness theorem for the two component projections.

Let $A:E\to E'$ and $B:F\to F'$ be continuous real linear maps to
normed spaces. The canonical coordinate map from the Hilbert sum to
the ordinary product is a continuous linear equivalence. Compose it
with $A\times B$. The image of a point of a closure under a continuous
map is in the closure of the image, and linear maps carry convex
combinations to convex combinations with the same real coefficients.
Consequently
$$
 (A P_Rx,B P_Sy)\in
 \overline{\operatorname{conv}_{\mathbf R}
 \{(A R(k)x,B S(k)y):k\in K\}}.                            \tag{F8}
$$
The left scalar entry for fixed $x$ is independent of $y$.
This is the simultaneous assertion needed for the compact estimates.

## Real form of the column projection

For an action by complex linear isometry equivalences the underlying
real maps satisfy the same group laws by equality on vectors. They
have the same fixed vectors. For any continuous real linear input
$C:Y\to F$ the vector component $y\mapsto BP_SCy$ is continuous
real linear by composition. Its value at every $y$ has a witness
$P_SCy$ fixed by every element of $K$. Taking the scalar and vector
Hilbert column spaces in (F8) now only requires the evaluation maps
and the rank-one inputs. Real-valued scalar tests, positive
normalization, the uniform tail estimate and the hypotheses on the
specified group representation and projection remain separate.

The [rank-one evaluations](projected-evaluation.md) now apply this pair of projections to both Hilbert column spaces.
