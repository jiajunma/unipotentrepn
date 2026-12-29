# When the full AC recovers the parameter

Let $s$ be one of $B,C,D,M,C^*,D^*$, with $M=\widetilde C$.
Fix a dual partition $\lambda$ of **good parity**, with row lengths indexed from 1,
$r_1\ge r_2\ge\cdots$, padded with trailing zeros. For an ordered signature $z=(p,q)$,
let $\mathcal L_z$ be the set of all combinatorial labels used in Construction Theorem 3.16.
It includes the admissible choices and determinant twists and retains both terminal labels in type B.
For empty D, only the identity twist is taken.

The value of an ordinary label is a cycle of marked diagrams with integer coefficients

$$
  F_z(t)=\sum_E m_t(E)[E].
$$

Equality means equality of the integer coefficients for each marked diagram. The order of the terms and trailing zero padding do not affect equality.
These cycles are nonzero, and all coefficients on their supports are 1. In the starred types, the signed diagram uniquely determines the marks.
We retain all terms and all marks throughout what follows.

## Necessary and sufficient conditions

The following three statements are equivalent.

1. For every ordered signature $z$, $F_z$ is injective.
2. The map on $\coprod_z\mathcal L_z$ sending each label to its cycle is injective. No additional signature label is needed in the output.
3. Every specified $i$ in the table below satisfies $r_i=0$ or $r_i>r_{i+3}$.

| Type | Starting indices $i$ to check |
|---|---|
| $B,D$ | $2,4,6,\ldots$ |
| $C,M$ | $3,5,7,\ldots$ |
| $C^*,D^*$ | Unconditional |

Thus it suffices that there be no four consecutive rows of equal positive length. Weak decrease ensures that $r_i=r_{i+3}>0$
is equivalent to having four rows of equal positive length starting at $i$. Every specified starting index must be checked, including those inside longer runs of equal rows.
In types $C,M$, row 1 does not independently trigger a check.

The Lean theorem stated directly in terms of rows is
[`ordinaryCycle_injective_iff_rows`](../../CombUnipotent/MYD/ACCollisionIff.lean)。
In the [six-type theorem](../../CombUnipotent/MYD/ACUniformLabels.lean),
`allLabelCycles_injective_iff` handles both ordinary and starred types.
In the [version with uniform marked diagrams](../../CombUnipotent/MYD/StarMarkLabels.lean),
`allMarkedLabelCycles_injective_iff` uses the same space of cycles of marked diagrams for every type,
with no need for output tags to distinguish the two classes of objects. We give below the intermediate results and constructions needed in the proof.

## Sufficiency

The underlying signed diagram of every term gives the same ordered signature, so nonzero cycles of different signatures cannot coincide.
For the starred types, the result follows directly from the bijection between paintings and diagrams at fixed signature. For the ordinary types, we induct on descent.

**Orthogonal step.** First cancel the determinant twist. When the full cycles are equal, the tail bits
$\varepsilon_\tau$ agree. Whenever $r_2=r_3>0$, we have $r_3>r_5$,
so [corrected Lemma 11.10](../../CombUnipotent/MYD/TailRecovery.lean)
recovers the tail signature. The induction must also allow the case where we know only a common nonzero one-box truncation of the two cycles.
It suffices to retain the entire family of terms with a common initial mark. If one term survives truncation, all terms with the same initial mark survive.
Restoring the deleted box recovers this entire family. The absence of repeated terms ensures that this step preserves all coefficients.

- If $r_2>r_3$, there is only one initial mark in (11.11). Undoing the outer twist and the two augmentations
  gives the full inner cycle with the primitive pair twist. Determinant cancellation recovers both the choice bit and the inner cycle.
- If $r_2=r_3>0$, the first pair cannot be chosen. The first coordinates of the initial marks of the two branches are respectively
  $p_t$ and $p_t-1$, so a common initial mark determines the same branch. Undoing the common operations
  gives nonzero truncations of the same sign of the two inner cycles. A nonzero negative truncation forces the inner tail bit to be 0.
  For the positive truncation, $r_3>r_5$ ensures that if the inner tail bit on one side is 0, some term has an initial mark with both
  coordinates positive. Its second coordinate remains positive after positive truncation, so the negative truncation on the other side is also nonzero.
  The inner tail bits on the two sides again agree. The inner partition still satisfies the row-length condition, so Lemma 11.10 remains applicable.

For at most two rows, the single-term case completes the induction. In the upward reconstruction, the tail signature and tail bit determine the multiset of tail columns,
the inverse of double descent recovers the painting, and restoring the initial bit recovers the choice. For details, see
[Common initial mark](../../CombUnipotent/MYD/ACInjectionFocus.lean),
[Matching the two branches](../../CombUnipotent/MYD/ACInjectionMatch.lean), and
[Orthogonal induction](../../CombUnipotent/MYD/ACInjectionBD.lean).

**First step for the symplectic and metaplectic types.** First recover the choice bit for the first pair and the descent signature $(p,q)$.
In the case of strict descent, the entire inner cycle can be recovered. When the first two rows are equal, distinguish the two branches by the signatures after naive descent,
$(p-1,q)$ and $(p,q-1)$. Undoing the common twist and diagonal augmentation gives the two truncations.
Whether the negative truncation is nonzero determines the inner tail bit. The positive truncation is always nonzero and gives the entire family of terms needed for the induction above.
After removing one row, the orthogonal check starts precisely at row 3 of the original diagram. Finally, invert the first descent step.
See [First-step recovery](../../CombUnipotent/MYD/ACInjectionCM.lean).

## Necessity

**First place the offending run in rows 2 through 5.** For the orthogonal types, suppose $r_2=r_3=r_4=r_5>0$,
and write $m=(r_1-r_2)/2$. After deleting the first two rows, at least the first three rows of the remaining partition are equal.
We can construct two paintings simultaneously. The first belongs to class $d$, and its negative truncation is the single term $[E]$.
The second belongs to class $r,c$, its positive truncation is the single term $[CE]$, and its negative truncation is zero.
Here $C$ simultaneously negates both marks at positions where the row length is congruent to 1 modulo 4.

The key point is that this construction allows any admissible suffix below row 5.
Let $A,B$ denote the twists $(1,-1),(-1,1)$ respectively,
let $D$ denote simultaneous negation at row lengths congruent to 3 modulo 4, and let $J$ denote prepending two zero pairs.
Cycling modulo 4 through $f_0=C,f_1=BD,f_2=D,f_3=BC$, we have
$AJf_{i+1}=f_iJ$. Strengthen the assertion about the transformation between the two terms above from $C$ to an arbitrary $f_i$.
If the partition still begins with three equal rows after deleting two rows, induction gives the two terms for $f_{i+1}$,
and it suffices to reattach the single-letter tails $d,c$. Otherwise, use the [construction for short runs of equal rows](../../CombUnipotent/MYD/RepeatedSuffixLift.lean)
to obtain $AE=E$ and two truncations giving $E,DE$ respectively.
Then $f_{i+1}E$ equals either $CE$ or $DE$ and can be realized using the tail letter $r$ or $c$.
See [Pairing for arbitrary suffixes](../../CombUnipotent/MYD/RepeatedSuffixPair.lean).

At the outermost level, reattach $r^{m+1}$ and $r^mc$ to the two paintings respectively.
The exponents of the two intermediate twists differ by 1, exactly canceling $C$.
Only the negative branch survives for the first painting and only the positive branch for the second. Both initial marks are $(2m+1,0)$,
and all subsequent marks agree exactly. The two paintings have different tail signatures and equal full cycles, hence the same total signature.
For this step, see [Exact range of failure of Lemma 11.10](../../CombUnipotent/MYD/RepeatedSuffix.lean).

**Reattach arbitrary rows above.** Each time we reattach $x\ge y$, use the same tail on both sides,
$r^{(x-y)/2}c$. The presence of $c$ in the tail ensures that the image condition for the inverse map holds even when $y$ equals the next row length.
Double descent returns the original two distinct paintings. The new signatures agree, both choices are empty, and the two full lists still agree term by term.
If the original type is $C,M$, one more row must be reattached at the end. Both inner paintings belong to class $r,c$,
so both lift even when the first two rows are equal. This gives two distinct preimages with a common signature.
See [Restoring arbitrary prefixes](../../CombUnipotent/MYD/ACCollision.lean).

## Single-term property, fixed signatures, and representation packets

**Single-term property.** For the four ordinary types, take all specified adjacent pairs satisfying $r_i=r_{i+1}>0$.
Here $B,D$ use even $i$, and $C,M$ use odd $i$, including $i=1$.
Let $t$ be the number of distinct common row lengths among these pairs. Maximizing over all ordered signatures and labels, the support size
is exactly $2^t$, and the maximum is the same after forgetting the marks. All cycles consist of a single term if and only if $t=0$,
that is, the partition is quasi-distinguished. The injectivity criterion allows $t>0$.
See [Support bound and equality](../../CombUnipotent/MYD/QuasiCriterion.lean).

**Fixing just one real form.** When the row-length test passes, the map is injective for every signature. When it fails,
the construction above guarantees a collision for at least one signature, with no guarantee for every signature.
In the [fixed-signature decision procedure](../../CombUnipotent/MYD/FixedACReport.lean),
`BMSZ.Construction.FixedAC.run` has three return branches for the ordinary types.
It reports invalid input when the input lies outside the domain. On admissible inputs, the injective branch is equivalent to injectivity of the label map for that signature.
The collision branch gives two distinct full parameters of the same signature and their common cycle.
This is a proved finite decision procedure that compares all pairs in the worst case. It also covers empty and singleton label sets.

C and M have only one ordered signature compatible with the total dimension. Thus the condition in the table is also necessary for that signature. If the two specified coordinates are unequal or their sum is incorrect, the label set is empty. See [Necessary and sufficient conditions for balanced signatures](../../CombUnipotent/MYD/FixedACBalanced.lean).

## A fixed-signature criterion comparing only special paintings

Consider $B,C,D,M$ and fix an ordered signature. For each special painting $\tau$, compute just once the cycle $L_\tau$ with empty choice and determinant bit zero, still distinguishing the two terminal labels in type B. **The full AC is injective if and only if no two distinct special paintings pass the following comparison.**

1. Take the first term $E$ of the cycle of the second painting and look in the cycle of the first painting for a term $F$ with the same underlying signed diagram. If none exists, exclude this pair. If one exists, multiplicity one and distinctness of the signed diagrams ensure that $F$ is unique.
2. Read off the unique possible relative choice $(w,e)$ from the differences between the marks of $E,F$, using the method below.
3. Apply $(w,e)$ simultaneously to every term of the second cycle, then compare it with the first cycle as lists up to permutation. Equality gives a collision in which the first painting has empty choice set and determinant bit zero. Matching the first term alone does not suffice to establish equality of the cycles.

The [executable entry point](../../CombUnipotent/MYD/ChoiceReport.lean) is `BMSZ.Construction.FixedAC.runReduced`. It takes the same input as `run` and has three output branches for invalid input, injectivity, and collision. The two procedures agree on input validity and injectivity, though the first colliding pair they find may differ. For the proofs, see [Candidate recovery](../../CombUnipotent/MYD/ChoiceCandidate.lean), [Equivalence for each signature](../../CombUnipotent/MYD/ChoiceFixed.lean), and [Finite search](../../CombUnipotent/MYD/ChoiceSearch.lean).

### How to read off the choice from one term

For a primitive pair $(i,i+1)$, adding this pair simultaneously flips both marks precisely at row lengths $i+1,i+3,\ldots$. The outer determinant acts at all odd row lengths. These actions commute, and composition corresponds to symmetric difference of the choice sets and addition modulo two of the determinant bits, so the choices on both sides can be combined on one side. See the [single-pair formula](../../CombUnipotent/MYD/ChoiceAction.lean), [cumulative formula](../../CombUnipotent/MYD/ChoiceMarks.lean), and [group action](../../CombUnipotent/MYD/ChoiceGroup.lean).

In B and nonempty D, first check whether the pair of marks at length 1 changes to obtain $e$. In all other cases, take $e=0$. Using this as the initial value, order all primitive pairs by increasing starting row $i$. Record in succession whether the pair of marks at length $i+1$ changes between $E,F$. Whenever two consecutive records differ, add the current pair to $w$. Here consecutive means consecutive in the list of primitive pairs, with possibly several ineligible positions in between.

This step works because the heights of the corresponding BV columns strictly decrease, so the pair of marks read off cannot be $(0,0)$. Each record gives the cumulative parity up to that point, and taking consecutive differences recovers each individual bit. The [column-height proof](../../CombUnipotent/MYD/ChoicePivot.lean) and [decoding theorem](../../CombUnipotent/MYD/ChoiceDecode.lean) cover primitive pairs involving trailing zero padding and empty D.

### Strong and weak cycles on the same painting

For the same special painting, two distinct admissible combinations of choices and determinant bits give [disjoint marked supports](../../CombUnipotent/MYD/ChoiceSupport.lean). If there were a common term, forgetting the marks would recover the same term in $L_\tau$, and decoding would give the same choice, a contradiction. This result allows cycles with multiple terms and requires no four-row condition.

Let $k=d\,2^{\#\mathrm{PP}}$, where $d=2$ for B and nonempty D and $d=1$ otherwise. Each special painting gives $k$ distinct strong cycles whose integer cycles after forgetting the marks are identical. Fix a weak cycle $u$. If $a$ special paintings map to $u$, then the weak fiber contains $ka$ parameters. Each strong cycle that becomes $u$ after forgetting the marks has at most $a$ preimages. For details, see [Cardinalities of strong and weak fibers](../../CombUnipotent/MYD/ChoiceCounts.lean).

**Actual representations.** The [representation packet theorem](../../CombUnipotent/MYD/ACUniformPacket.lean)
uses the lifting, parameter realization, and cycle identities supplied by `CycleModel`
to transfer the necessary and sufficient conditions to the image of the constructed representations. Sufficiency for the entire representation packet additionally requires finiteness and
the multiplicity and Clifford theory inputs of `UpperInput`. If the row-length condition fails, the constructed image
already contains a collision, so necessity requires no counting upper bound. For mixed parity, one must also account for the action of general linear factors and induction on
marked cycles. Applying this table solely to the remaining good parity partition does not suffice.

## Mixed parity

The [proof and scope for mixed parity](mixed_ac.md) explain the general twist criterion and counterexamples in the four types.
If any two parameters with the same weak AC are related by a twist, injectivity of the strong AC is equivalent to the following condition.
For every parameter $t$, every twist fixing its strong AC also fixes $t$.

Consider the full orthogonal groups of types B and D. Take $n\ge4$, odd for B and even for D,
with good parity rows $(n-1)$ and $(n-1,1)$ respectively. Add a bad parity pair $(k,k)$ of positive integers,
with $k$ of the same parity as $n$, and reorder to form a partition. On $O(n+k,k)$, injectivity holds if and only if $k<n$.
When $k\ge n$, all marks at length one disappear, and one twist bit is lost.
For details, see [Stabilizers and the threshold](../../CombUnipotent/MYD/MixedACTwist.lean).
The statement for actual representation packets uses the listed parametrization, wavefront induction, and compatibility with twists.

For the full blueprint, see [Parameter recovery](../../blueprint/src/chapters/recovery.tex),
[Single-term property](../../blueprint/src/chapters/quasi.tex), and
[Individual signatures, collisions, and exhaustiveness](../../blueprint/src/chapters/exhaustion.tex).
