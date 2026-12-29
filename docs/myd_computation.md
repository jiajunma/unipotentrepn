# Computing Marked Young Diagrams and Combinatorial Cycles from Painted Bipartitions

This document uses the notation of [the published version of Construction](https://doi.org/10.1090/jams/1082) §§3, 9, 11 together with [Counting v4](../papers/BMSZ_counting_reduction_v4.pdf) §10 and the [combinatorial errata](../papers/BMSZ_combinatorial_corrections.md). Write $M=\widetilde C$. Below we distinguish the list returned by the original program, the corrected marked cycle, and the signed cycle obtained by forgetting the markings.

## Input and Descent Chain

Given a dual orbit $\check{\mathcal O}$ of good parity, represent the partition by its positive row lengths $r_i$ in decreasing order, with $r_i=0$ beyond the length of the partition. In the extended parameter $\boldsymbol\tau=(\tau,\wp)$ of Construction, $\tau$ is always painted on the special shape corresponding to the empty selection, and $\wp$ independently ranges over all subsets of the set of primitive pairs. In Counting, the shape varies with the selection. See [DualPart.extended and DualPart.family](../lean/CombUnipotent/MYD/Algorithm.lean#L69-L106).

The program represents $\wp$ by a zero-based index set $w$, with row numbers starting at one. Each step uses the current selection to determine the twist, and the recursive call updates the selection according to (3.15).

| Current type | Rows corresponding to index $j$ | Descent type | New index set |
|---|---|---|---|
| $B^\pm$ | $(2j+2,2j+3)$ | $M$ | $w$ |
| $D$ | $(2j+2,2j+3)$ | $C$ | $w$ |
| $C$ | $(2j+1,2j+2)$ | $D$ | $\{j-1\mid j\in w,\ j>0\}$ |
| $M$ | $(2j+1,2j+2)$ | $B^\pm$ | Same as above |

On the special shape, $M$ descends to $B^-$ if the first column of the left diagram contains $c$, and to $B^+$ otherwise. One condition for the exceptional recoloring in type $D$ is that $P(i,1)\in\{r,d\}$ hold throughout the interval $c_2(\iota)\le i\le c_1(\iota)$. See the [proofs of descent and selection indexing](../lean/CombUnipotent/MYD/LegacyAC.lean#L34-L101).

## Markings, Signature, and First Column

A [marked Young diagram](../lean/CombUnipotent/MYD/MarkedSpan.lean#L13-L23) $E(i)=(p_i,q_i)$ is a finitely supported function on the positive integers taking values in pairs of integers. The corresponding list index in the program is $i-1$. Forgetting the markings gives the signed diagram $S(i)=(u_i,v_i)=(|p_i|,|q_i|)$, with $u_i+v_i$ rows of length $i$. Padding the list with trailing zeros leaves the row function unchanged. Given the shape, one can [normalize the list length](../lean/CombUnipotent/MYD/StarMarkNormalize.lean#L10-L33).

| Type | Odd row length | Even row length |
|---|---|---|
| $B,D$ | Arbitrary pair of integers | $p_i=q_i\in\mathbb N$ |
| $C,M$ | $p_i=q_i\in\mathbb N$ | Arbitrary pair of integers |
| $C^*$ | Both coordinates are nonnegative even integers | $p_i=q_i\in\mathbb N$ |
| $D^*$ | $p_i=q_i\in\mathbb N$ | Both coordinates are nonnegative even integers |

The valid marking is unique in the quaternionic types. See the [forgetful map and its inverse](../lean/CombUnipotent/MYD/StarMarkEquiv.lean). By (9.11), setting $h_i=\lfloor i/2\rfloor$ and $e_i=i\bmod2$ gives

$$
\operatorname{Sign}(E)=
\sum_{i\ge1}\bigl(h_i(u_i+v_i)+e_i u_i,\quad
h_i(u_i+v_i)+e_i v_i\bigr).
$$

For the source diagram $E'$, write $(u_i,v_i)$ for its coordinates after forgetting the markings. The first-column signature used by the program is

$$
(\alpha,\beta)=\sum_{i\text{ odd}}(u_i,v_i)+\sum_{i\text{ even}}(v_i,u_i).
$$

The auxiliary signature $\vphantom{S}^{l}\operatorname{Sign}$ on page 66 of Construction equals $(\beta,\alpha)$. See [ILS.sign and ILS.firstColSign](../lean/CombUnipotent/MYD.lean#L42-L76).

The naive descent of a signed diagram is $N(S)(i)=S(i+1)$. By Lemma 9.2, given a signature $(p',q')$ allowed by the descent type, set $z=(p',q')-\operatorname{Sign}(N(S))$. If both coordinates are nonnegative, the first entry of the descended diagram is $S(2)+z$, and the remaining entries are $S(i+1)$. See [SYD.descend_spec](../lean/CombUnipotent/Orbit/Signed.lean#L281-L304).

## Four Operations

1. **Sign twist (9.17)**. Let $a=(-1)^{\epsilon^+}$ and $b=(-1)^{\epsilon^-}$. In types $B,D$, replace the two coordinates at $i=2k+1$ by $(a^{k+1}b^kp_i,b^{k+1}a^kq_i)$, leaving the entries at even row lengths unchanged.
2. **Involution $T$ (9.18)–(9.19)**. In types $C,M$, simultaneously negate the coordinates at all $i\equiv2\pmod4$, so $T^2=1$.
3. **Augmentation $A_z$ (9.20), (9.25)**. Insert $z$ as the first entry and increase the row length of each original entry by one. The new first entry must be a pair of nonnegative integers satisfying the restrictions of the target type, or the result is the zero cycle.
4. **Truncation $\Lambda_z$ (9.21)–(9.26)**. For an index $z$ allowed by the type, subtract $z$ from $E(1)$, leaving all subsequent entries unchanged. Each coordinate of $z$ must lie between zero and the corresponding marked coordinate, inclusive, or the result is the zero cycle.

Extend all four operations linearly over the integers. The basis vector of the empty diagram is distinct from the zero cycle. In types $B,D$, nonzero truncations generally do not descend through the forgetful map. See the [truncation criterion](../lean/CombUnipotent/MYD/TruncationDescent.lean#L142-L174) and the [determinant-twist pairing identity](../lean/CombUnipotent/Orbit/Truncation.lean#L149).

## Corrected Theta Lift

Write $(p,q)$ for the target signature and $(p',q')$ for the source signature before truncation. Under the orbit and signature conditions of (9.30), let $\mathcal O'$ be the descent orbit of $\mathcal O$, and let $c_i$ denote the column heights. Set

$$
\delta=c_1(\mathcal O')-c_2(\mathcal O),\qquad
n_0=\frac{c_1(\mathcal O)-c_2(\mathcal O)}2.
$$

In the quaternionic types, $\delta$ must be even whenever both the source and the target admit valid diagrams. If a source diagram exists and $\delta$ is odd, the target fiber is empty and the lift is zero. For valid source and target diagrams, the coefficient of the target term is one if its signed diagram descends to the given source diagram, and zero otherwise. See [star_even, star_odd_empty, and starTheta_coeff](../lean/CombUnipotent/MYD/StarMarkAll.lean#L11-L53).

### Target Types $B,D,C^*$, Formula (9.31)

Let $\delta=2k$. The corrected augmentation parameter is

$$
z=(p-p'-\beta+\delta,\ q-q'-\alpha+\delta).
$$

**Add $\delta$ to each coordinate, keeping the truncation index $(k,k)$.** The lift formula is

$$
\widehat\vartheta(E')=A_z\bigl(T^{\gamma_T}\Lambda_{(k,k)}E'\bigr).
$$

For $B$ take $\gamma_T=(p-q+1)/2$, for $D$ take $(p-q)/2$, and for $C^*$ omit $T$. The printed formula adds only $k$, leaving each coordinate of the signature of every surviving term short by $k$, and may also discard the entire fiber. For a good descent to $B,D$ in the ordinary types, $\delta=0$. See the [correction to the augmentation parameter](../lean/CombUnipotent/MYD/TypedThetaCorrection.lean#L99-L117), the [criterion for quaternionic types](../lean/CombUnipotent/MYD/StarMarkErratum.lean#L33-L47), and the [family of counterexamples in which regular descent still has positive defect](../lean/CombUnipotent/MYD/StarMarkRegular.lean#L11-L20).

### Target Types $C,M,D^*$, Formula (9.32)

The formula for the ordinary types is

$$
\widehat\vartheta(E')=
T^{\gamma_T}\sum_{j=0}^{\delta}
A_{(n_0,n_0)}\bigl(\Lambda_{(j,\delta-j)}E'\bigr).
$$

For $C$ take $\gamma_T=(p'-q')/2$. For $B\to M$, the historical program uses $(p'-q'-1)/2$, and the corrected version uses **$(p'-q'+1)/2$**. All summands in the splitting share the source signature before truncation. For $D^*$ omit $T$ and take only even $j$.

For a good descent to $C,M$ in the ordinary types, the only possibilities are $(\delta,n_0)=(0,a)$ with $a\ge0$, or $(1,0)$. In the latter case, try removing $(1,0)$ and $(0,1)$ separately. The corresponding coordinate of the first entry must be strictly positive. See the [branch criterion](../lean/CombUnipotent/MYD/TypedThetaGood.lean#L22-L45). Under the conditions of good descent, a valid partition, and the target signature, the corrected formula and the corresponding program operator agree on the [integer span of the source fibers for all six types](../lean/CombUnipotent/MYD/GoodFibreLift.lean#L126).

## Backward Recursion Along the Descent Chain

The original program stops when both painted diagrams are empty. $B^+$ returns the first entry $(1,0)$, $B^-$ returns $(0,-1)$, and $C,D,M$ return the empty diagram, all with coefficient one. The criterion is [painting depth zero](../lean/CombUnipotent/Orbit/Algorithm.lean#L64), which also covers the type $C$ dual partition $[1]$.

Set $\varepsilon_\tau=0$ if and only if the first column of either diagram contains $d$. At a $C,M$ step, set $\varepsilon_\wp=\mathbf1_{0\in w}$, using the current selection before descent. By (11.2),

$$
L_{\boldsymbol\tau}=
\begin{cases}
\widehat\vartheta(L_{\boldsymbol\tau'})\otimes(0,\varepsilon_\tau),
 & B,D,\\
\widehat\vartheta\bigl(L_{\boldsymbol\tau'}\otimes
(\varepsilon_\wp,\varepsilon_\wp)\bigr),& C,M,\\
\widehat\vartheta(L_{\boldsymbol\tau'}),& C^*,D^*.
\end{cases}
$$

The quaternionic types use the [corresponding descent of paintings](../lean/CombUnipotent/MYD/StarMark.lean#L29), separately from the program for the ordinary types. The exponent in the two-step formula (11.10) is computed separately from the full sequence of trailing columns. After correction, both $B,D$ use $(p_t-q_t)/2$. See the [two-step lift](../lean/CombUnipotent/MYD/TwoStep.lean) and the [splitting into two families](../lean/CombUnipotent/MYD/FirstPair.lean).

## Support, Multiplicity, and Input Recovery

For every valid extended input of good parity in the ordinary types, [cycle_nonzero](../lean/CombUnipotent/MYD/CycleNonzero.lean#L60) proves that the result is nonempty. Each term has the prescribed [BV shape](../lean/CombUnipotent/Orbit/Algorithm.lean#L162) and [signature](../lean/CombUnipotent/MYD/Algorithm.lean#L175), and [all coefficients are one and the terms remain pairwise distinct after forgetting the markings](../lean/CombUnipotent/MYD/Multiplicity.lean#L220-L221).

Let $t$ be the **number of distinct lengths** among pairs of rows of equal positive length at the paired positions in the table. Over all signatures and corresponding labels, the maximum support size is $2^t$, and a single special painting attains the upper bound for every selection. All cycles consist of a single term if and only if the partition is quasi-distinguished. See the [sharp upper bound and converse](../lean/CombUnipotent/MYD/QuasiCriterion.lean).

For a fixed partition of good parity, take the disjoint union of the valid labels over all ordered signatures. In the ordinary types, the label can be recovered from the full marked cycle if and only if $r_i=r_{i+3}>0$ is excluded for every $j\ge0$, where $i=2j+2$ for $B,D$ and $i=2j+3$ for $C,M$. Thus the absence of four consecutive rows of equal positive length is sufficient. The quaternionic types require no restrictions on row lengths. See the [definition of the starting row](../lean/CombUnipotent/MYD/ACInjectionLabels.lean#L13) and the [injectivity criterion for all six types](../lean/CombUnipotent/MYD/ACUniformLabels.lean#L76-L107). Here we use valid labels, counting the empty $D$ only once across the two values of the determinant bit.

## Verification of the Original Program and Its Scope

In a good descent for $C,M$, the two coordinates of $(p-p'-\beta,p-q'-\alpha)$ are equal, so the additional branches $(-2,0),(0,-2)$ listed in the program are unreachable here. By the [criterion for reading the first entry](../lean/CombUnipotent/MYD/LegacyILS.lean#L18-L50), an empty source list can trigger an out-of-bounds access only if $p=-1$, which a valid target signature rules out.

The original [standalone.py](../standalone.py#L1579-L1864) retains the historical exponents. A single sign change applied to the full output gives the corrected version. The row lengths at which signs change are $3,5\bmod8$ for $B$ and $2,4\bmod8$ for $M$, with $C,D$ unchanged. This [involution](../lean/CombUnipotent/MYD/Relabel.lean#L13-L28) preserves the underlying signed diagrams, coefficients, and term order. See the [comparison of the old and new cycles](../lean/CombUnipotent/MYD/StandaloneLift.lean#L61-L89).

`compute_AC` performs descent by shape. When [`descent(..., wp=...)`](../standalone.py#L832-L922) is called separately, the original program incorrectly assigns index 1 to $(2,3)$ in $B^+,D$. The correct value is 0. See the [family of type D counterexamples](../lean/CombUnipotent/MYD/LegacySelection.lean#L179-L217). For valid extended inputs, starting from an empty cache or a cache containing correct entries, [LegacyILS.run_eq and corrected](../lean/CombUnipotent/MYD/LegacyILS.lean#L141-L213) prove that the mathematical recursion returns the same historical list, which equals the corrected cycle after relabeling. The selection parameter `None` is equivalent to the empty set.

These proofs cover the combinatorial formulas and the mathematical branches of the program. The guarantees exclude the Python runtime and caches containing incorrect entries. The [comparison for the entire representation packet](../lean/CombUnipotent/MYD/ACUniform.lean) also requires external inputs such as the Howe correspondence, cycle comparison, and counting. The label criterion for good parity does not extend directly to packets of mixed parity. For the dependencies involved in identifying geometric admissible orbit data, the oscillator representation, and the differential identities for the vacuum character, see the [scope of the formalization](../lean/blueprint/src/chapters/status.tex).
