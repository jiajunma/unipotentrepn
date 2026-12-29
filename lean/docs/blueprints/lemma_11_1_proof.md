# The First Term and the Bijection in Lemma 11.1

In [OrthogonalBase.lean](../../CombUnipotent/MYD/OrthogonalBase.lean),
`DualPart.lemma_11_1_a` and `DualPart.lemma_11_1_b` prove the full statement on page 75 of JAMS.
The input condition uses the first-row length of the BV dual $\mathcal O$. Write $\lambda=\check{\mathcal O}$.
`bd_zero_columns` and `bd_one_column` give all cases.

| Type | $\lambda$ | $r_1(\mathcal O)$ | $\lvert\mathcal O\rvert$ |
|---|---|---|---|
| D | $\varnothing$ | 0 | 0 |
| B | $\varnothing$ | 1 | 1 |
| B | $(2k),\ k>0$ | 1 | $2k+1$ |
| D | $(2k+1,1),\ k\ge0$ | 1 | $2k+2$ |

When the first-row length is 1, the choice set is empty and the descent diagram has depth zero. `signedFirstBD` reads from the actual cycle
the first label with the determinant twist applied. First remove the determinant bit to recover the original signature and painting bit, then use Proposition 3.15(b)
to recover the painting from the same empty descent diagram. The empty tableau in dimension zero in type D corresponds to the zero row function, and only part (a) applies.

## Recursion Bases and Lifting

The bases for $B^+$ and $B^-$ are $[(1,0)]$ and $[(0,-1)]$, respectively, and the bases for $C,D,M$ are all empty diagrams.

Use the empty diagram of $C$ when lifting to $D$, and the empty diagram of $M$ when lifting to $B^\pm$.
The total signature and first-column signature of the empty diagram are both zero. Given $p,q\ge0$, lifting appends $(p,q)$.
The twist on the orthogonal group side changes the second sign only when $\varepsilon_\tau=1$, so the result is
$[(p,(-1)^{\varepsilon_\tau}q)]$. See
[Recursion Bases and the One-Step Formula](../../blueprint/src/chapters/main_bijection.tex).
The condition on the source cycle is proved by `BDParam.column_base`.

## The Single-Column Family in Type D

Let $k>0$ and let the dual partition be $(2k-1,1)$. The difference for the first candidate pair of rows is $1$, and all subsequent differences are zero,
so the choice set is empty. The left diagram consists of a single column of height $k$, and the right diagram is empty. Descent gives the empty type $C$ painting.

In [AlgorithmTail.lean](../../CombUnipotent/MYD/AlgorithmTail.lean),
`signedColumnD_bijective` proves that the following map is a bijection, where $e\in\mathbb Z/2\mathbb Z$.

$$
(\tau,e)\longmapsto (-1)^e(p_\tau,(-1)^{\varepsilon_\tau}q_\tau),
\qquad |a|+|b|=2k\quad\text{for the image }(a,b).
$$

The two absolute values recover the signature. If both coordinates are nonzero, the two signs determine $e$ and $\varepsilon_\tau$.
If one coordinate is zero, the painting contains no $d$ because $d$ contributes $(1,1)$ to the signature,
so $\varepsilon_\tau=1$, and the nonzero coordinate determines $e$. Now the signature, $\varepsilon_\tau$
and the empty descent diagram together recover the painting, establishing injectivity. The counting recurrence gives $4k$ paintings.
After adjoining $e$, the domain and codomain both have cardinality $8k$, so the map is surjective.

## The Empty Dual Partition in Type B

The two labels contribute $(1,0)$ and $(0,-1)$, respectively, and the additional sign $e$ allows simultaneous negation.
The four images are distinct and exhaust the lattice points satisfying $|a|+|b|=1$. See `signedEmptyB_bijective` and
[The Labeled Blueprint](../../blueprint/src/chapters/algorithm_tail.tex).

## All Single-Column Orbits in Type B

Given $|a|+|b|=2k+1$, if $a=0$, take the tail class $s$. If $ab>0$, take the tail class $d$.
In all other cases, take the tail class $\{r,c\}$. `single_signs` proves that the sign bits can be chosen,
and `bd_one_B` gives a preimage with signature $(|a|,|b|)$. `preimage_one_B` combines the two.
Both B labels belong to the domain. This argument also covers $k=0$.

## Why the All-Ones Partition Cannot Be Used to Prove the Bijection

The old file [Lemma11_1_b.lean](../../CombUnipotent/MYD/Lemma11_1_b.lean)
proves the cardinality equality for $\lambda=(1^{2m+2})$. `bvCols_ones_D` gives the column heights of the BV dual as
$(2,1^{2m})$. If $m>0$, the sum of the absolute values of the first label is $c_1-c_2=1$,
and the required total is $2m+2$. `signed_ones_D_outside` proves that every actual cycle term, for both choices of the sign bit, fails to satisfy
the target condition. This is a scope error in the old formalization. The statement of Lemma 11.1 in the paper holds.
