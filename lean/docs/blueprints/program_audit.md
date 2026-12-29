# What the original programs compute and their scope of applicability

[The blueprint chapter on the original programs](../../blueprint/src/chapters/original_programs.tex) compares the mathematical meaning of the historical Python branches with the two papers item by item. Throughout, the input is assumed to be a partition of good parity of the corresponding type, with positive, weakly decreasing row lengths. The empty partition of that type is allowed. All row numbers start at 1. The program's primitive pair **indices** start at 0.

## First consider 8 and 9

Let the dual orbit be $1^{2n}$ and the target be $\mathrm{SO}(n,n)$, with $n>0$. There are no primitive pairs in this case. Denote the three outputs of [`countD`](../../../combunipotent/recursive.py#L56) by $(A,B,C)$ and set $u=pq$. When two rows of length 1 are added, the original program updates the triple as follows

$$
(A,B,C)\longmapsto (uA,\ (p^2+u)A+uB,\ q^2(A+B)).
$$

Starting from $(1,0,0)$, induction gives

$$
A=u^n,\qquad B=n(p^2+u)u^{n-1},\qquad
C=nq^2u^{n-1}+(n-1)u^n.
$$

Adding the components gives $n(p+q)^2(pq)^{n-1}$. The coefficients of $p^nq^n$ in the three components are $1,n,n-1$, respectively, so the count for the fixed split signature is **$2n$**. In the earlier discrepancy for $n=4$, the program's answer of 8 was correct. Setting both $p,q$ to 1 sums over all signatures and gives $4n$.

[The identity for the original recurrence](../../CombUnipotent/CountingProof/LegacyOrdinary.lean),
[the distribution by signature](../../CombUnipotent/CountingProof/SplitZero.lean), and
[the direct Cartan calculation](../../CombUnipotent/Specht/CartanMultiplicityD.lean) agree.
$2n+1$ comes from the type D induction term in **Proposition 8.2** on page 53 of Counting. The $W'_c$ in the inducing subgroup should be $W_c$, with restriction to $W'_n$ only at the end. See the [combinatorial corrections](../../../papers/BMSZ_combinatorial_corrections.md) for details.

## What each function returns

Let $P$ be the set of all primitive pairs and $e=\mathbf 1_{(1,2)\in P}$. For any fixed valid choice, $a_z$ is the number of paintings of signature $z$. In type B, $a_z$ counts both tags. Proposition 10.2 shows that $a_z$ is independent of this choice. For the four ordinary types, the full value on the combinatorial side of Theorem 2.27 of Counting is $2^{\# P}a_z$.

| Entry point | Original return value | Interpretation or additional factor needed |
|---|---|---|
| [`standalone.countPBP`](../../../standalone.py#L2067) | Sum over all signatures for one choice, with one tag fixed in type B | Type B divides by 2 at line 2094. Equal cardinalities for the two tags do not imply equal cardinalities for each signature |
| [`countD`](../../../combunipotent/recursive.py#L56), [`countB`](../../../combunipotent/recursive.py#L138) | Signature polynomials for the three tail classes. After summation, $[p^i q^j]$ is $a_{(i,j)}$ | Extract the specified coefficient and multiply by $2^{\# P}$. Type B already includes both tags |
| [`countC`](../../../combunipotent/recursive.py#L114), [`countM`](../../../combunipotent/recursive.py#L200) | $2^e a_z$ for the unique balanced signature | An additional factor of $2^{\# P-e}$ is needed. The choice for the first pair is already included |
| [`countCS`](../../../combunipotent/recursive.py#L237) | Signature polynomial for all contributing parameters | Extract the specified coefficient. Distinguish the zero polynomial for a partition that is not quasi-distinguished from an assertion failure |
| [`countDS`](../../../combunipotent/recursive.py#L224) | Total count for the balanced signature of a valid nonempty partition | No additional factor. The correct value for the empty partition is 1. The program fails an assertion at line 243 |

For B and D, [`countunip`](../../../combunipotent/recursive.py#L269) calls [`evalsignature`](../../../combunipotent/recursive.py#L48) to add the three terms, retaining the variables. For C, M, CS, and DS, it dispatches directly to the corresponding function. [`drc.dpart2drc`](../../../combunipotent/drc.py#L1095) prints this result and the length of the enumerated list. Neither print statement asserts that the two are equal. In type B, [`gp_form_B`](../../../combunipotent/drc.py#L907) also selects for each diagram the unique tag for which the first coordinate is even.

Let $P'$ be $P$ for B and D, and $P$ with $(1,2)$ removed for C and M. Using the original return value for an ordinary type directly as the full count (taking the coefficient for B and D) **gives an undercount exactly when the signature contributes and $P'$ is nonempty**. The return value for C and M is always positive, so it equals the total count directly if and only if none of rows 3, 5, 7, … starts a new primitive pair. A separate question is when it equals the count for a single choice. This holds exactly when the first pair cannot be selected.

Both branches for B and D use the shift $(pq)^{r_2-1}$. When D has only two rows, the program uses $r_3=-1$ and thus enters the strict inequality branch. The difference between the last row length and the padding zero is odd, so they do not form a primitive pair. The inner call returns $(1,0,0)$, and the two updates give exactly the same triple. The comment here is inaccurate. The result is correct.

For the proofs, see [the count for a single choice](../../CombUnipotent/CountingProof/Standalone.lean),
[the class-by-class identities for the original polynomials](../../CombUnipotent/CountingProof/LegacySignature.lean),
[the first-pair factor](../../CombUnipotent/CountingProof/LegacyFirstChoice.lean),
[the necessary and sufficient condition for a specified signature](../../CombUnipotent/CountingProof/LegacyOrdinary.lean), and
[the coefficients and the empty-diagram boundary cases for the two quaternionic types](../../CombUnipotent/CountingProof/LegacyStarCounts.lean).

## From column words to signature tables

Both files contain a function named `dpart2drc`. The entry point determines which choices are enumerated. Throughout the following discussion of column words in the package, empty words are first removed using `reg_drc`. The original lists returned by the package may retain empty words.

| Function | Corresponding objects and proofs |
|---|---|
| [`standalone.dpart2drc`](../../../standalone.py#L665) | The special shape for the four ordinary types. Except for empty D, [reading the column heights directly](../../CombUnipotent/CountingProof/LegacySpecial.lean) gives the same result as the empty choice in the dictionary, and the resulting [column words and their order](../../CombUnipotent/CountingProof/LegacySpecialOutput.lean) are identical. The list for each choice has no duplicates and has length `countPBP`, including the dictionary entry for empty D |
| [`compute_all_pbp`](../../../standalone.py#L3545) | Adds tags, signatures, and $\varepsilon_\tau$ to the special shape. [Direct computation from column words](../../CombUnipotent/CountingProof/LegacyAttributes.lean) also applies when either side is empty. The [returned records](../../CombUnipotent/CountingProof/LegacyRecords.lean) have no duplicates. The list length is twice `countPBP` for type parameter B and equal to `countPBP` for C, D, and M. Empty D is affected by the out-of-bounds access at the direct entry point. For B, `report=True` prints only the final B⁻ attributes. The returned list still contains both tags |
| [`build_pbp_bijection`](../../../standalone.py#L1287) | Fixes the tag and iterates over all choices. Establishes a [bijection preserving the choice and the ordered signature](../../CombUnipotent/CountingProof/LegacyDictionary.lean) between diagrams on the selected shape and diagrams on the special shape equipped with a choice set. The keys and values of the [column-word dictionary](../../CombUnipotent/CountingProof/LegacyDictionaryList.lean) are each duplicate-free. Lookup fails exactly when the input column words are absent from the source list |
| [`combunipotent.drc.dpart2drc`](../../../combunipotent/drc.py#L1052) | [The complete signature table](../../CombUnipotent/CountingProof/LegacyReport.lean) for all six types. Summing over all choices in the column corresponding to the specified signature gives the full count for that real form. The column sum for empty $D^*$ is still 1, but `report=True` calls the counting function and triggers an assertion |

In type B, look up $(i,j)$ directly if $i$ is even and $(j,i)$ if $i$ is odd. This follows from the bijection given by [interchanging the two tags](../../CombUnipotent/CountingProof/LegacyTagSwap.lean). The combined coefficients for the two tags are symmetric in $p,q$. No further multiplication by 2 is needed after lookup. For the other five types, use the original ordered signature for lookup.

## The three verification entry points in the original programs

In what follows, $a$ denotes `countPBP` and $m$ denotes the total number of primitive pairs. For every ordinary-type tag, $a>0$.
[The set comparison of the two enumerations](../../CombUnipotent/CountingProof/LegacyComparison.lean) uses the column words after removal of empty words as keys, accounting separately for the outer tag in type B.

| Function | Conclusion for valid ordinary-type inputs |
|---|---|
| One comparison in [`run_tests`](../../../standalone.py#L3699) | The direct entry point enumerates the empty choice, and the package entry point enumerates all choices. The former has zero extra diagrams and lacks exactly $a(2^m-1)$ diagrams, precisely those for all nonempty choices. When the direct entry point succeeds, the two sets are equal if and only if $m=0$ |
| [`verify_pbp_bijection`](../../../standalone.py#L1405) | The lists for the individual choices have equal lengths, their total length is $a2^m$, and the number of dictionary keys equals the total length. Verification passes both without a callback and with the package's full-enumeration callback. Using `standalone.dpart2drc` as the callback gives $a(2^m-1)$ extra diagrams on the dictionary side |
| [`verify_descent`](../../../standalone.py#L3567) | [Strict validity and counting for each entry](../../CombUnipotent/MYD/LegacyDescentCheck.lean) establish that the return value is $(2a,0)$ for B and $(a,0)$ for C, M, and nonempty D. Empty M descends to empty B⁺, and both tags of empty B descend to empty M |

For empty D, calling the function that reads the shape directly fails before the verification loop begins. Using only the dictionary and the package enumeration still gives a unique empty diagram. Failure of the comparison between the two enumerations does not imply an error in the recursive count.

[The original 27 inputs](../../../standalone.py#L3684) have been recorded in their original order in
[LegacyExamples](../../CombUnipotent/CountingProof/LegacyExamples.lean)。
Lean proves that all these inputs are valid. Comparing the two entry points used in the original test gives 11 matches and 16 discrepancies.
These 16 cases are precisely the inputs for which at least one primitive pair can be selected. When the package's full enumeration is checked against the dictionary,
all 27 cases satisfy the verification conditions. This comparison concerns the mathematical results of the branches above. The original script was not run.

## Original and corrected markings

[`compute_AC`](../../../standalone.py#L1785) takes a valid painting on the special shape and a separate choice set as input. It uses shape descent without passing `wp` and simultaneously applies the recurrence to the choice set. [A level-by-level comparison](../../CombUnipotent/MYD/LegacyAC.lean) gives the relation between the old exponent and the original marking formula. Applying the [marking transformation](../../CombUnipotent/MYD/CycleTransport.lean) $R_\gamma$ once to each complete output gives the corrected list, preserving the order, coefficients, and underlying signed diagrams. This transformation is invertible, so it also preserves whether the cycles of two parameters of the same type are equal.

For a fixed valid input, the following conditions are necessary and sufficient for equality of the old and new **complete marked cycles themselves**. Pad the row lengths with trailing zeros. The conditions must hold for all $j\ge 0$.

| Type | Condition for using the original list unchanged |
|---|---|
| $B^+,B^-$ | $r_{8j+2}=r_{8j+7}$ |
| $M$ | $r_{8j+1}=r_{8j+6}$ |
| $C,D$ | No additional condition |

When the condition holds, even the list order is identical. When it fails, the old and new marked supports are disjoint and still coincide after the markings are removed. See the [row-by-row criterion](../../CombUnipotent/MYD/LegacyCycleEquality.lean).

[A single call](../../CombUnipotent/MYD/LegacyILS.lean) allows an empty cache or a correct cache, meaning that each existing entry with a valid key stores the answer with the original markings. [Batch calls](../../CombUnipotent/MYD/LegacyBatch.lean) allow repeated requests and a shared cache across different types and partitions. Repeating the same batch of requests returns the same lists and leaves the final cache unchanged. When calls follow the order of the dictionary output, correcting each list gives the answers for all extended parameters, up to the order of the outer list.

## Conditions for calling descent directly

The following discussion concerns [`descent`](../../../standalone.py#L832) and descent on the selected shape in Counting. Assume a nonempty partition of good parity of an ordinary type, a valid choice $w$, and a valid painting on that shape. Index 0 denotes rows 2 and 3 for B and D and rows 1 and 2 for C and M. Equality in the table requires equality of the column words on both sides and of the output tags.

| Type | Omitting `wp` | Explicitly passing `wp=w` |
|---|---|---|
| B, D | Always correct | The original function reads index 1. Discrepancies occur precisely in the cases listed below. Reading index 0 instead always gives the correct result |
| C, M | Correct exactly when $0\notin w$ | Same as on the left. The function does not read this parameter |

For B⁺, let $a=c_1(P)$. A discrepancy occurs if and only if $0\notin w$, $1\in w$, $a>0$, and $Q(a,1)\in\{r,d\}$. B⁻ is always correct. See the [type B criterion](../../CombUnipotent/MYD/LegacySelectionB.lean) and the [construction of an infinite family](../../CombUnipotent/MYD/LegacySelectionBFamily.lean).

For D, let $m=c_2(P)$ and $b=c_1(Q)$. Discrepancies [fall into exactly two cases](../../CombUnipotent/MYD/LegacySelectionD.lean).

- $0\notin w$, $1\in w$, $m=b+1$, $P(m,2)=c$, and $P(i,1)\in\{r,d\}$ for all $m\le i\le c_1(P)$.
- $0\in w$, $1\notin w$, and $P(m-1,1)\in\{r,c\}$.

The proofs for [column-word modifications](../../CombUnipotent/MYD/LegacyOrthogonalWords.lean) and [the complete return value](../../CombUnipotent/MYD/LegacyOrthogonalOutput.lean) include the final correction and the filtering of empty columns. This indexing issue for B and D arises only when the argument is passed explicitly.

When the first pair is selected in C or M, direct descent gives exactly $(r_1-r_2)/2$ extra cells in the first column on the left for C or the first column on the right for M. `build_pbp_bijection` first applies the inverse shape shift and then calls naive descent, so it is correct for all choices. See [shapes and outputs for C and M](../../CombUnipotent/MYD/LegacySelectionCM.lean).

## Other auxiliary functions

| Location | Finding and impact |
|---|---|
| [`compute_tail_symbol`](../../../standalone.py#L1979) | For a long tail, it reads the bottom cell of the original first column directly, which may give a different result from the ordered tail multiset in the paper. B⁺ can read `c` as `s` or `r`. The former changes the SS/RC classification. D can read `c` as `r`, both of which belong to RC. B⁻ is correct. [`build_pbp_bijection`](../../../standalone.py#L1374) uses only “whether the symbol is `d`”, and this bit is always correct. [Type B proof](../../CombUnipotent/CountingProof/LegacyTail.lean), [type D proof](../../CombUnipotent/CountingProof/LegacyTailD.lean), [general families](../../CombUnipotent/CountingProof/LegacyTailFamilies.lean) |
| [`verify_drc`](../../../standalone.py#L355) | For valid Young shapes, it incorrectly accepts inputs with inversions within a column. Supplementing the original check with the requirement that adjacent letters in each column on both sides satisfy $\bullet\le s\le r\le c\le d$ from top to bottom makes it equivalent to the paper's criterion. This can affect results verified using this function. [Necessary and sufficient condition](../../CombUnipotent/CountingProof/LegacyVerify.lean), [families of incorrectly accepted inputs for the five ordinary tags](../../CombUnipotent/CountingProof/LegacyVerifyFamilies.lean) |
| [`dpart_to_bipartition`](../../../standalone.py#L162) | For empty D, reading `rows[0]` directly goes out of bounds, affecting `dpart2drc`, `compute_all_pbp`, and other functions in this file. For ordinary D, `countPBP` and `compute_AC` have separate correct base cases for the empty diagram |
| [Display options for `drc.dpart2drc`](../../../combunipotent/drc.py#L1107) | When `printdig=True` and there are diagrams, the two integer placeholders for C and M receive only one integer. This option is disabled by default |

The first two items above are outside the call paths of `countPBP` and `compute_AC`. Neither function passes an explicit choice to descent. The original programs remain unchanged. Lean checks the mathematical branches, column words, and cache semantics for sequential calls. Line numbers, calling relationships, the manner of out-of-bounds access, and formatting issues are checked separately against the source code. The proofs do not cover the Python interpreter, the concrete implementations of dictionaries and polynomial libraries, or concurrent reads and writes.
