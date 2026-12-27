# Descent of painted bipartitions

[Construction](https://doi.org/10.1090/jams/1082) §3.3 uses the special shapes and carries the primitive selection as a separate decoration. [Counting](../papers/BMSZ_counting_reduction_v4.pdf) §§10.2–10.5 allows the shapes themselves to depend on the selection. The two descent rules agree at the empty selection after the type D interval correction below.

This guide covers the four ordinary types. Write $M$ for $\widetilde C$. The [quaternionic descent](../lean/CombUnipotent/CountingProof/QuaternionicDescent.lean) has separate painting conditions.

## Input and notation

Write $\tau=(P,Q,\gamma)$ for a legal painted bipartition with label $\gamma\in\{B^+,B^-,C,D,M\}$. Let $L_j,R_j$ be the heights of column $j$ of $P,Q$. Rows and columns start at one. Missing columns have height zero. Python stores each diagram as a tuple of column strings, with `*` for a dot.

The positive rows $r_i$ of the dual partition are weakly decreasing and continued by zeros. See [primitive pairs and ordered shapes](recursive_counting.md#primitive-pairs-and-ordered-shapes) for the parity conditions and formula (8.9).

A legal painting has matching dot positions on both sides, the prescribed alphabets, weakly increasing layers $\bullet<s<r<c<d$ in rows and columns, at most one occurrence of each of $s,r$ in every row, and at most one occurrence of each of $c,d$ in every column. The original `verify_drc` can accept columns with inverted letters. On prescribed Young shapes, adjoining the adjacent comparisons down each column gives an exact test. See [LegacyVerify](../lean/CombUnipotent/CountingProof/LegacyVerify.lean).

## Orbit and selection descent

Delete the first row of the dual partition. The exceptional empty type D input descends to the one-box type C partition. The orbit types change by

$$
 B\longleftrightarrow M,\qquad C\longleftrightarrow D.
$$

A primitive pair $(i,i+1)$ requires a **positive even** difference $r_i-r_{i+1}$. Its first index is even for $B,D$ and odd for $C,M$. A selection $\wp$ is any subset of these pairs.

Under descent each selected pair shifts one row upward, and the original pair $(1,2)$ disappears. In the zero-based pair indices used by `compute_PPidx`, this becomes

$$
 \wp'=
 \begin{cases}
   \wp & B,D,\\
   \{k-1:k\in\wp,\ k\ge1\} & C,M.
 \end{cases}
$$

In particular, $(2,3)$ has index **zero** in $B,D$. The [primitive-pair proof](../lean/CombUnipotent/MYD/Primitive.lean) and [descent shape calculations](../lean/CombUnipotent/CountingProof/DescentShapes.lean) include missing partners and zero-height columns.

## Preparing a selected C or M painting

For Counting, if $(1,2)\in\wp$, first undo the corresponding shape change of Lemma 10.3. Keep every later decision. Write $\wp_\downarrow=\wp\setminus\{(1,2)\}$. If the leading pair is absent, use the original painting. Removing just the leading choice need not produce the special shape.

### Type M

Exchange the first columns of $P,Q$ and translate their letters by

$$
 \bullet\mapsto\bullet,\qquad c\leftrightarrow d,\qquad r\leftrightarrow s.
$$

All subsequent columns remain fixed. This operation is an involution. Omit empty resulting columns.

### Type C

Selecting the leading pair changes unselected first heights $(a,b)$ into $(b+1,a-1)$, where $0<a\le b$. The inverse therefore starts with $L_1\ge R_1+2$.

Let $F,G,H$ denote the selected first left, second left and first right column strings. A missing column is the empty word. Put $h=R_1$ and $\ell=L_1-h-2$. Use Python indexing for these words, so $F[:j]$ denotes the first $j$ letters, $F[0]$ is the first letter and $F[-1]$ is the last.

The inverse in [`twist_nsp2sp`](../standalone.py#L1016) changes the three words as follows.

| Condition, in order | New first left | New second left | New first right |
|---|---|---|---|
| $F[-2]=c$, $h>0$, $F[h-1]=r$ | $F[:h-1]\,cd$ | $G$ | $H\,s^{\ell+1}$ |
| Other cases with $F[-2]=c$ | $F[:h]\,\bullet$ | $G$ | $H\,\bullet s^\ell$ |
| $G$ has length $h+1$, $G[-1]=c$, $F[-1]=d$ | $F[:h]\,\bullet$ | $G[:h]\,r$ | $H\,\bullet s^\ell$ |
| Remaining cases | $F[:h]\,F[-1]$ | $G$ | $H\,s^{\ell+1}$ |

Every other column is unchanged. The cases include $h=0$. The [word-level definitions](../lean/CombUnipotent/CountingProof/LegacyTwist.lean) and [inverse proof](../lean/CombUnipotent/CountingProof/LegacyTwistC.lean) identify these branches with the mathematical shape changes, including regularization of empty columns. The [forward and inverse shape maps](../lean/blueprint/src/chapters/shape_shift.tex) are mutually inverse.

## The descended label

The target label is determined by the argument of **naive descent**, after any required inverse shape change.

| Source | Target |
|---|---|
| $B^+,B^-$ | $M$ |
| $C$ | $D$ |
| $D$ | $C$ |
| $M$ | $B^+$ or $B^-$ |

For $M$, the target is $B^-$ precisely when the first left column of that argument contains $c$. In terms of the original selected painting,

$$
 \gamma'=B^-
 \quad\Longleftrightarrow\quad
 \begin{cases}
 d\text{ occurs in the first column of }Q &(1,2)\in\wp,\\
 c\text{ occurs in the first column of }P &(1,2)\notin\wp.
 \end{cases}
$$

Otherwise $\gamma'=B^+$. The first line follows from the exchange and translation in type $M$.

When the leading pair is selected, reading the original left column instead gives the correct label exactly when the two presence tests agree. On a nonempty good-parity input with this pair selected, that shortcut mislabels exactly half the paintings and destroys injectivity. See [the label criterion](../lean/CombUnipotent/CountingProof/SelectedTag.lean) and [the exact discrepancy](../lean/CombUnipotent/CountingProof/SelectedTagPairs.lean).

## Naive descent

For $B,C$ delete the first column of $Q$. For $M,D$ delete the first column of $P$. Shift the remaining columns on that side one place to the left.

The letters $r,c,d$ in surviving boxes remain fixed. The lower layers are uniquely determined by the painting conditions. For each column index after deletion, let $A,B$ denote the surviving left and right words before redistribution. Write $a,b$ for the lengths of their initial segments consisting of dots and $s$'s. Write $A[a:]$, $B[b:]$ for the remaining suffixes.

| Descent | New left word | New right word |
|---|---|---|
| $B\to M$ | $\bullet^b s^{a-b}A[a:]$ | $\bullet^b B[b:]$ |
| $C\to D$ | $\bullet^b s^{a-b}A[a:]$ | $\bullet^b$ |
| $M\to B$ | $\bullet^a A[a:]$ | $\bullet^a s^{b-a}B[b:]$ |
| $D\to C$ | $\bullet^a A[a:]$ | $\bullet^a s^{b-a}$ |

For $C\to D$ and $D\to C$ the surviving right word consists entirely of lower-layer letters, so $b$ is its full length. The shape and painting conditions give nonnegative repetition counts. Missing columns contribute empty words.

The [descent chapter](../lean/blueprint/src/chapters/descent.tex) proves legality and uniqueness of the redistribution used in [`naive_descent`](../standalone.py#L783). For $C,M$, this completes the descent after the preparation above.

## Orthogonal corrections

In $B,D$ apply the following corrections to the naive painting. Unmentioned cells retain their naive values. All coordinates here are one-based.

### Type B

Only $B^+$ receives a correction.

* If $(2,3)\notin\wp$, $r_2>0$ and $Q(L_1,1)\in\{r,d\}$, replace $P'(L_1,1)$ by $s$.
* If $(2,3)\in\wp$ and $Q(R_2,1)\in\{r,d\}$, replace $Q'(R_2,1)$ by $r$.

The first test reads the right column at the height of the first left column. This can be above the bottom of the original right column. On legal chosen shapes,

$$
 (2,3)\in\wp\quad\Longleftrightarrow\quad L_1<R_2.
$$

The shape-based fallback in `standalone.py` initially tests $R_2\ge L_1+2$. Its additional right-column correction recovers the missing difference-one case. The resulting painting agrees cell by cell with the mathematical rule. See [BRule](../lean/CombUnipotent/CountingProof/BRule.lean) and [BCells](../lean/CombUnipotent/CountingProof/BCells.lean).

### Type D

Put $a=L_1$, $m=L_2$, $b=R_1$.

**Equal-row correction.** Apply this correction precisely when

$$
 m=b+1,\qquad P(m,2)=c,\qquad
 P(i,1)\in\{r,d\}\quad\text{for every }m\le i\le a.
$$

Replace the bottom letter $P'(m,1)$ of the new first left column by $r$. The equality $m=b+1$ is equivalent to $r_2=r_3>0$ on the chosen shapes. Legality forces $P(m,1)=r$ under these hypotheses.

**Selected-pair correction.** The leading pair $(2,3)$ is selected precisely when $m\ge b+2$. In this case let $x=P(m-1,1)$. If $x\in\{r,c\}$, put

$$
 P'(m-1,1)=r,\qquad P'(m,1)=x.
$$

The two corrections are mutually exclusive. See [DCells](../lean/CombUnipotent/CountingProof/DCells.lean) for the shape tests and the cell-by-cell proof.

### Why the whole interval matters

The endpoint condition printed in Construction checks the pair $(r,c)$ at row $m$ and checks $P(a,1)\in\{r,d\}$. It can miss a $c$ strictly between these two rows.

For every exceptional painting, changing the three letters at $(m,1),(m,2),(k,1)$ from $(r,c,c)$ to $(s,r,r)$, where $k$ is the intermediate position of $c$, gives a distinct legal companion. The two paintings have the same shapes, signature and $\varepsilon_\tau=0$. Their endpoint-only descents coincide. The full interval test separates them.

For a good-parity type D partition the endpoint-only rule in Construction has such a collision for some fixed signature and bit exactly when

$$
 r_2=r_3>0\qquad\text{and}\qquad r_1\ge r_2+4.
$$

Each fibre has at most two members. At a specified signature and bit it has a collision precisely when an exceptional painting occurs in that fibre. The same interval correction is needed in the [tail construction](recursive_counting.md#tail-and-tail-symbol).

See [the companion construction](../lean/CombUnipotent/MYD/EndpointFailure.lean), [the fibre and row criteria](../lean/blueprint/src/chapters/recovery.tex) and [the combinatorial errata](../papers/BMSZ_combinatorial_corrections.md).

## Recovery and image conditions

For a fixed admissible input and selection, the corrected descent has the following properties.

* For $C,M$ the descended painting, including its label, determines the source. On nonempty inputs with $r_1>r_2$ every painting of the descended family occurs. When $r_1=r_2>0$ the image consists exactly of paintings whose tail symbol differs from $s$.
* For $B,D$ the tuple $(\nabla\tau,p_\tau,q_\tau,\varepsilon_\tau)$ determines the source. On nonempty inputs $\varepsilon_\tau=0$ exactly when $d$ occurs in the first column of either original diagram. Equivalently, the selected tail has greatest letter $d$.
* For $B,D$ with $r_2>0$, double descent together with the sorted tail determines the source. At $r_2>r_3$ all pairs of inner paintings and legal tails occur. At equality the inner tail symbol must be $d$, or it must belong to $\{r,c\}$ with the outer tail containing $s$ or $c$.

For empty type D, Counting uses the formal tail $d$ to initialize its recurrence. The empty painting has no first-column $d$. Keep the formal counting convention separate from the first-column test in Construction.

The proofs are [CMTargets](../lean/CombUnipotent/CountingProof/CMTargets.lean), [BDInjective](../lean/CombUnipotent/CountingProof/BDInjective.lean) and [BDImage](../lean/CombUnipotent/CountingProof/BDImage.lean).

## How the original programs use descent

### Recursive correspondence between shapes

[`build_pbp_bijection`](../standalone.py#L1287) pairs each painting on its own selected shapes with a painting on the special shapes and retains the selection.

For $C,M$ it first undoes a selected leading pair. If the remaining selection is empty the prepared painting is already the answer. Otherwise it descends the painting, applies the smaller correspondence to the two diagrams and restores the saved label before the inverse lookup.

For $B,D$ the special lookup key consists of the two descended diagrams, the ordered signature and the bit testing whether the tail symbol is $d$. In type B the untagged dictionary uses $B^+$ on both sides. The smaller correspondence preserves the label, signature and tail class needed for recovery. The restored outer label is again $B^+$. Reattaching the original label preserves the corresponding signature.

These keys are unique, and every requested key has a matching entry. The proof handles the equal-row image restrictions and arbitrary enumeration order. See [the C and M lookup](../lean/CombUnipotent/CountingProof/LegacyLookupCMList.lean), [the B and D lookup](../lean/CombUnipotent/CountingProof/LegacyLookupBDList.lean) and [the recursive correspondence](../lean/CombUnipotent/CountingProof/LegacyDictionary.lean).

### Explicit selection argument

The optional `wp` argument of [`descent`](../standalone.py#L832) has a separate indexing defect. The explicit $B^+$ and $D$ branches test `1 in wp` for $(2,3)$, while [`compute_PPidx`](../standalone.py#L1157) assigns this pair index `0`. For a nonempty admissible input with a legal selection, write $w$ for its set of program indices. A changed output requires the decisions at indices 0 and 1 to differ. The following tests describe when that difference survives the cell updates.

* In $B^+$ the output changes exactly when $0\notin w$, $1\in w$ and the left correction applies. The omitted update leaves a $c$ in place of $s$. In the opposite direction the additional right-column correction already supplies the required update. See [the two B branch formulas and criterion](../lean/CombUnipotent/MYD/LegacySelectionB.lean).
* In $D$ with $0\notin w$ and $1\in w$, the output changes exactly when the equal-row correction applies. Indeed $m\le b+1$. For $m\ge2$ the left letter in row $m-1$ matches a right dot, so the incorrectly selected two-position update cannot act.
* In $D$ with $0\in w$ and $1\notin w$, the output changes exactly when $P(m-1,1)\in\{r,c\}$. Here $m\ge b+2$, excluding the equal-row correction. The omitted two-position update would put $r$ in the penultimate slot. With $r$ to its left, the original second-column letter cannot be $r$ by row uniqueness. With $c$ to its left, layer order excludes $r$.

The [type D discrepancy proof](../lean/CombUnipotent/MYD/LegacySelection.lean) gives a family of incorrect explicit-argument descents and identifies the correct column formula when index zero is used.

The dictionary and associated-cycle recursion call the shape-based fallback without that argument. In $C,M$ the inverse shape change belongs to the surrounding selected-family algorithm and must precede naive descent.

### Associated cycles

[`compute_AC`](../standalone.py#L1785) starts from a special-shape painting and a separate decoration. It descends the painting and the decoration independently. The decoration influences the twists in the lift recursion. The [original mathematical branches](../lean/CombUnipotent/MYD/LegacyAC.lean) and [the correction of the marking convention](../lean/CombUnipotent/MYD/CycleTransport.lean) describe the relation to Construction.

The [program audit](../lean/docs/blueprints/program_audit.md) records the scope of these comparisons. The Lean theorems establish the mathematical formulas on their stated domains. They do not verify the Python interpreter or external libraries.
