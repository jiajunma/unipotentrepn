# Algorithm specification for `standalone.py`

This document describes the historical [Python implementation](../standalone.py)
and identifies where its behavior differs from the
[corrected formulas](../papers/BMSZ_combinatorial_corrections.md).
For a guide to the entry points, see the [algorithm summary](algorithm_summary.md).

The two references are **Counting**, Barbasch–Ma–Sun–Zhu,
[arXiv:2205.05266v4](https://arxiv.org/abs/2205.05266v4), and
**Construction**, the [JAMS paper on construction and unitarity](https://doi.org/10.1090/jams/1082).
The [original programs chapter](../lean/blueprint/src/chapters/original_programs.tex)
gives the comparison theorems and their Lean declarations.

## 1. Inputs and data structures

### Dual partitions and types

The input `dpart` is the dual partition. Use positive row lengths
$r_1\ge r_2\ge\cdots$ in weakly decreasing order. Mathematical rows
past the end of the partition have length zero.

`reg_part` sorts the entries and drops all nonpositive values. It does
not check that the original input represents a valid orbit. The algorithms
below assume good parity and the required parity of the total size
$S=\sum_i r_i$.

| Shape type | Dual orbit type | Positive rows | Total size | Effective label | Signature total |
|---|---|---|---|---|---|
| `B` | C | even | even | `B+` or `B-` | $S+1$ |
| `M` ($\widetilde C$) | C | even | even | `M` | $S$ |
| `C` | B | odd | odd | `C` | $S-1$ |
| `D` | D | odd | even | `D` | $S$ |

The package also implements quaternionic types `CS` and `DS` in its
counting and filling routines. The four-type standalone procedures have
no general mixed-parity reduction step.

### Painted bipartitions

A painted bipartition consists of two painted Young diagrams $P,Q$ and
an exterior label $\gamma$. The program stores the diagrams as
`drc = (drcL, drcR)`.

Each side is a tuple of columns in left-to-right order. Each column is a
word read from top to bottom. In the mathematical formulas, $L_j,R_j$
denote the column words and $P(i,j),Q(i,j)$ their letters.
Cell and column indices start at one. Python indices start at zero.
A missing column has the empty word.

`reg_drc` removes every empty word. On Young shapes the empty words form
a suffix of each tuple. `drc_shape` reads the positive column heights.

| Label | Left alphabet | Right alphabet |
|---|---|---|
| B⁺, B⁻ | `*c` | `*srd` |
| C | `*rcd` | `*s` |
| D | `*srcd` | `*` |
| M | `*sc` | `*rd` |

The symbol `*` denotes a dot. Admissibility requires the following conditions.

1. The two diagrams have dots in exactly the same positions.
2. On each side, the cells up to every threshold in
   $\bullet<s<r<c<d$ form a Young diagram.
3. Across the two diagrams together, each row contains at most one $s$
   and at most one $r$.
4. Each column on either side contains at most one $c$ and at most one $d$.

The historical [`verify_drc`](../standalone.py#L355) compares dot counts
in corresponding columns and strips suffixes when checking layer shapes.
It can accept inverted letters even on special shapes. For prescribed
ordinary Young shapes, its checks together with weak top-to-bottom order
in every column are necessary and sufficient for legality.

The finite column tuples recover both painted diagrams. Their lengths
recover the shapes, and reading past the last letter gives the outside
dot convention in Lean. At a fixed label these tuples determine the
entire painted bipartition. Include the label in a key that must distinguish
B⁺ from B⁻.

See [LegacyVerify](../lean/CombUnipotent/CountingProof/LegacyVerify.lean)
and [LegacyPacked](../lean/CombUnipotent/CountingProof/LegacyPacked.lean).

### Selections and extended parameters

A selection `wp` is a `frozenset` of nonnegative primitive slot indices.
The empty selection gives the special shape. Two parameter sets occur.

| Use | Painting | Meaning of `wp` |
|---|---|---|
| Counting (8.9), (8.14) | On the shape determined by `wp` | Records the choices used to build the shape |
| Construction (3.15)–(3.16) | On the special shape | Independent decoration recording twists along descent |

At a fixed dual partition and type, `build_pbp_bijection` converts the
first set to the second. Its Python keys omit the exterior B label.
Preserve that label separately when a labelled parameter is required.

### Marked Young diagrams and cycle lists

A marked Young diagram is a finitely supported sequence of integer pairs
$E(\ell)=(x_\ell,y_\ell)$ for $\ell\ge1$.

The absolute values give the two row multiplicities of length $\ell$.
The signs record the marking. For B and D require
$x_\ell=y_\ell\ge0$ at even lengths. For C and M impose the same
condition at odd lengths. The orbit shape and total signature impose
additional constraints.

The historical code calls the tuple representation an `ILS`.

```python
ils = ((x1, y1), (x2, y2), ..., (xk, yk))
```

A zero pair inside the tuple occupies its row-length position.
`myd_to_ils` fills missing positions with zero pairs. `ils_to_myd`
returns a dictionary containing the nonzero entries. Removing trailing
zero pairs preserves the represented diagram but can change literal
tuple equality.

`compute_AC` returns a list of `(coefficient, ils)` pairs. Its order and
repeated terms are part of the historical list computation. The graph
routines also use `FrozenMultiset` values. Treating either representation
as an ordinary set can discard multiplicities.

## 2. Primitive indices and ordered shapes

### Indexing and padding

For $i\ge0$, the slot numbered $i$ represents the following pair of
one-based row indices.

| Type | Row pair |
|---|---|
| C, M | $(2i+1,2i+2)$ |
| B, D | $(2i+2,2i+3)$ |

`primitive_pairs` returns pairs of row indices. `compute_PPidx` returns
their slot indices. In particular, $(2,3)$ has index zero in B and D,
and $(1,2)$ has index zero in C and M.

A pair is primitive when the difference of its two row lengths is
**positive and even**. Equal positive rows give a balanced pair. A
positive odd difference gives a tailed pair. Two zero rows give a vacant
pair, omitted from `classify_star_pairs`.

Let $n$ be the number of positive rows before padding. The enumeration
loops use the following bounds and sentinels.

| Type | Number of slots | Append when | Sentinel |
|---|---|---|---|
| B | $\lfloor n/2\rfloor$ | $n$ even | $0$ |
| D | $\lfloor n/2\rfloor$ | $n$ even | $-1$ |
| C | $\lceil n/2\rceil$ | $n$ odd | $-1$ |
| M | $\lceil n/2\rceil$ | $n$ odd | $0$ |

For each padded pair of values $(x,y)$, the loop tests $x>y\ge0$.
This agrees with the primitive-pair definition on good-parity inputs.
In B and M a final positive even row starting a slot may pair with zero.
In C and D a final odd row with no partner is never primitive.
The sentinel $-1$ is internal to the loop.

### Column formulas

B contributes the initial right height $r_1/2$. Nonempty D contributes
the initial left height $(r_1+1)/2$. With $i$ zero-based and column
numbers one-based, the paired slots are as follows.

| Type | Left and right column numbers | $i\notin w$ | $i\in w$ |
|---|---|---|---|
| B | $i+1,i+2$ | $(x/2,y/2)$ | $(y/2,x/2)$ |
| M | $i+1,i+1$ | $(x/2,y/2)$ | $(y/2,x/2)$ |
| C | $i+1,i+1$ | $((y+1)/2,(x-1)/2)$ | $((x+1)/2,(y-1)/2)$ |
| D | $i+2,i+1$ | $((y+1)/2,(x-1)/2)$ | $((x+1)/2,(y-1)/2)$ |

A lone odd $x$ has $y=-1$ in the loop. Its left slot is empty and
its right height is $(x-1)/2$, also empty for $x=1$. A selected
genuine pair can leave an empty right slot when $y=1$. Keep the slots
until all heights are calculated, then drop nonpositive entries and sort
each side in weakly decreasing order.

With $m$ primitive indices, `_allsubsets` counts from $0$ to $2^m-1$.
Bit $j$ refers to the $j$th entry of the primitive-index list.
`dpart2Wrepns` returns the resulting ordered pairs of lists.
`dpart2Wrepns_with_wp` stores the two sides as tuples under the corresponding
selection. The left heights alone determine the legal selection, so all
$2^m$ choices have different ordered shapes. The package's
combinations-by-size loop gives the same family up to permutation.

See [LegacyShapes](../lean/CombUnipotent/CountingProof/LegacyShapes.lean)
and [LegacyShapesEnumeration](../lean/CombUnipotent/CountingProof/LegacyShapesEnumeration.lean).

### Direct special-shape entry point

`dpart_to_bipartition` computes the special shape using a separate loop.

- B reads the initial right height with a missing-row default of zero,
  then stops at the first vacant pair.
- M pads an incomplete pair with zero.
- C explicitly handles a lone positive odd row by giving it a zero left
  height and right height $(x-1)/2$.
- Nonempty D puts the initial height on the left and appends only the
  right contribution for a lone odd row.

A direct comparison of these loops with the empty-selection formulas
gives the same positive column heights whenever the helper returns on
a valid input. The following boundary behavior is visible in the source.

| Input | Historical behavior |
|---|---|
| Empty B or M | The special shape is empty. |
| Empty D | The direct helper reads `rows[0]` at [line 162](../standalone.py#L162) and raises `IndexError`. Its callers `dpart2drc` and `compute_all_pbp` inherit the failure. The padded shape dictionary, `build_pbp_bijection`, `countPBP` and `compute_AC` have independent valid empty branches. |
| Empty C | Outside the required odd-total domain. The direct shape helper nevertheless gives two empty sides and `countPBP` returns zero. |
| Single-box C partition | A valid input with two empty diagrams and one painting. |

## 3. Generating the paintings

[`fill_drc`](../standalone.py#L556) runs three strip deletions and a final
interlacing test. Each `SWdgm` exchanges the arguments for the recursive
call and exchanges them back on return. The following table uses the
**original** left and right diagrams throughout.

Write $U,V,W$ for the residual shapes on the side changed by deletions
one, two and three, respectively.

| Type | `fill_c` for $d$ | `fill_c` for $c$ | `fill_r` | `fill_rdot` | Common dots |
|---|---|---|---|---|---|
| B± | $Q\to U$ | $P\to V$ | $r$ on $U\to W$ | $s$ right | $V$ |
| C | $P\to U$ | $U\to V$ | $s$ on $Q\to W$ | $r$ left | $W$ |
| D | $P\to U$ | $U\to V$ | $r$ on $V\to W$ | $s$ left | $Q$ |
| M | $Q\to U$ | $P\to V$ | $r$ on $U\to W$ | $s$ left | $W$ |

### Horizontal strips

Group columns of equal height. For each group $G$, choose a suffix
`G[i:]` with $0\le i\le |G|$. Delete one bottom cell from each chosen
column. The suffix condition retains the Young shape.

`_yield_cindex` starts with all indices selected. Its digits initially
equal zero. It increments the rightmost digit below its bound and resets
all later digits to zero.

### Vertical strip

For active heights $a_j$, with missing entries zero, choose

$$
0\le d_j\le a_j-a_{j+1}.
$$

Remove $d_j$ cells from column $j$. These inequalities give a strip
with at most one cell in any row.

`_yield_r_del` starts at the vector of bounds. It decrements the first
positive digit and restores all earlier digits to their bounds.

For bounds $b_1,\dots,b_t$, both iterators cover every allowed vector
once and terminate after $\prod_j(b_j+1)$ outputs. The empty vector is
the unique output when there are no digits.

### Final letter and reconstruction

Write $a_j$ for the active side's remaining heights and $b_j$ for
the other side. `fill_rdot` requires

$$
a_{j+1}\le b_j\le a_j
$$

at every position. Fill the common $b_j$ cells with dots and append
$a_j-b_j$ copies of the final letter to the active word.

Append the previously deleted letters as the calls return. For cumulative
heights $z,t,u,v,h$ through $\bullet,s,r,c,d$, the resulting word is

$$
\bullet^z s^{t-z}r^{u-t}c^{v-u}d^{h-v}.
$$

These cumulative heights recover each intermediate strip, including
empty strips.

After removing empty words, the resulting list contains every legal
painting exactly once at the chosen shape and label.
`standalone.dpart2drc` calls this procedure on the special shape only.
`compute_all_pbp` adds signatures and bits, duplicating each B diagram
for its two exterior labels.

See [LegacyDigits](../lean/CombUnipotent/CountingProof/LegacyDigits.lean),
[LegacyDigitsColumns](../lean/CombUnipotent/CountingProof/LegacyDigitsColumns.lean),
[LegacyFill](../lean/CombUnipotent/CountingProof/LegacyFill.lean) and
[LegacyEnumeration](../lean/CombUnipotent/CountingProof/LegacyEnumeration.lean).

## 4. Signatures and counting

### Signature of an individual painting

Count every occurrence on both sides, including two occurrences per
common dot. Put $N=n_\bullet+n_s+n_r+n_c+n_d$ and

$$
u=n_\bullet+2n_r+n_c+n_d,\qquad
v=n_\bullet+2n_s+n_c+n_d.
$$

[`signature`](../standalone.py#L687) gives the following ordered pairs.

| Label | Signature |
|---|---|
| B⁺ | $(u+1,v)$ |
| B⁻ | $(u,v+1)$ |
| D | $(u,v)$ |
| C, M | $(N,N)$ |

`epsilon` gives zero when $d$ occurs in either first column, one
otherwise. This bit is read from the painting. The separate decoration
bit used at a C or M step is $\mathbf{1}_{0\in w}$.

### B and D polynomials for a fixed selection

Write $F=(A,H,J)=(\mathrm{DD},\mathrm{RC},\mathrm{SS})$.
Each entry is the generating polynomial in $p,q$ for the ordered
signatures in its tail class. The classes end in $d$, in $r$ or
$c$, and in $s$, respectively. The B triple includes both exterior
labels.

Following [`recursive.py`](../combunipotent/recursive.py#L34), put

$$
r=p^2,\qquad s=q^2,\qquad c=d=pq,\qquad
\nu_j=\sum_{i=0}^{j}r^is^{j-i},
$$

with $\nu_j=0$ for $j<0$.

The empty D base is $(1,0,0)$. For B with at most one row, put
$b=r_1/2$, taking $b=0$ at the empty input. Then

$$
F_B=\bigl(d(p+q)\nu_{b-1},
          p\nu_b+qr\nu_{b-1},
          qs^b\bigr).
$$

For two or more rows set $k=(r_1-r_2)/2+1$. Compute
$(A',H',J')$ on the same type after dropping two rows. Define

$$
\begin{aligned}
T&=(d\nu_{k-1}+cd\nu_{k-2},\ (c+r)\nu_{k-1},\ s^k),\\
U&=((cd+sd)\nu_{k-2},\ c\nu_{k-1}+sr\nu_{k-2},\ s^k).
\end{aligned}
$$

Writing $R_3$ for the third row, use zero when missing in B and
$-1$ when missing in D. The program update is

$$
F=(pq)^{r_2-1}
\begin{cases}
 (A'+H'+J')T & r_2>R_3,\\
 A'T+H'U & r_2=R_3.
\end{cases}
$$

Both branches use the common exponent $r_2-1$.
On a two-row D input the strict test succeeds although the last odd row
has no primitive partner. The inner triple is $(1,0,0)$, so either
update has the same value.

The scalar helpers `_countPBP_B` and `_countPBP_D` use these formulas
at $p=q=1$, where $\nu_j=\max(j+1,0)$.

At the dual zero orbit $(1^{2n})$ of D, $n>0$, the sum is

$$
A+H+J=n(p+q)^2(pq)^{n-1}.
$$

The three coefficients at $p^nq^n$ are $1,n,n-1$. Their sum
$2n$ agrees with the corrected Cartan calculation. The extra unit
in the printed induction formula comes from the subgroup in Counting
Proposition 8.2. See the [discussion of the stabilizer](../papers/BMSZ_combinatorial_corrections.md)
and [LegacyOrdinary](../lean/CombUnipotent/CountingProof/LegacyOrdinary.lean).

### C and M and the selection factor

For C take the D triple on the rows after removing $r_1$. For nonempty
M take the B triple there, including both B labels. Put
$e=\mathbf{1}_{(1,2)\in\mathrm{PP}}$.

A fixed selection gives $(A'+H'+eJ')(1,1)$. The single-row C base
is one, with $e=0$. Its missing second row does not form a primitive
pair. Nonempty one-row M has $e=1$ because the final even row pairs
with zero. Empty M has one painting.

Let $a_z$ be the fixed-selection count at an admissible ordered
signature $z=(a,b)$, using both labels in B. Counting Proposition 10.2
makes this number independent of the selection. For $m$ primitive
indices the full ordinary combinatorial count at $z$ is $2^m a_z$.

| Function | Return value | Reading the full count |
|---|---|---|
| `standalone.countPBP` | $\sum_z a_z$ in C, D, M and $\frac12\sum_z a_z$ in B | The signature grading has been summed out. The B division by two applies to the total. |
| `recursive.countB`, `recursive.countD` | Triple $F$ | Read $[p^a q^b]\,(A+H+J)$ and multiply by $2^m$. |
| `recursive.countC`, `recursive.countM` | $2^e a_z$ at the unique balanced signature | Multiply by $2^{m-e}$. |
| `recursive.countunip` | B or D polynomial, C or M scalar among ordinary types | Use the corresponding row above. `evalsignature` adds the components and preserves both variables. |

The original C and M scalar agrees with the single-selection count
exactly when $e=0$. It agrees with the full count exactly when no
primitive index remains after removing the possible first slot.

### The package's B table

[`drc.dpart2drc`](../combunipotent/drc.py#L1033) enumerates all selections
and reports a separate `countunip` result. Its B routine `gp_form_B`
gives each untagged diagram the unique exterior label yielding an even
first coordinate. It chooses B⁺ for odd $u$ and B⁻ for even $u$.

The table therefore contains the entire two-label coefficient for even
$a$ and zero for odd $a$. The two-label polynomial is symmetric under
exchange of its coordinates. To recover a requested odd-first signature,
read the swapped column $(b,a)$. Summing all selected rows of the
appropriate column already supplies the full count.

Equality of the two B labels' totals does not imply equality at each
ordered signature.

### Quaternionic package branches

`countCS` returns a polynomial in $p,q$. At a single row $x$ its
value is $\nu_{(x-1)/2}$. With at least three rows put
$j=(r_1-r_2)/2-1$. The update is zero for $j<0$ and otherwise

$$
(pq)^{r_2+1}\nu_j\,F_{CS}(r_3,r_4,\ldots).
$$

For a valid nonempty $D^\ast$ input, `countDS` evaluates `countCS` on the
residual rows at $(1,1)$. Its only possible ordered signature is
balanced. Neither of these package counters requires the additional
ordinary-type selection factor.

At empty $D^\ast$ the enumeration has one entry, but `countDS` passes the
empty partition to `countCS` and fails its odd-size assertion with
assertions enabled. This is separate from the ordinary D indexing
issue in section 2.

See [Standalone](../lean/CombUnipotent/CountingProof/Standalone.lean),
[LegacyFirstChoice](../lean/CombUnipotent/CountingProof/LegacyFirstChoice.lean),
[LegacyTagCount](../lean/CombUnipotent/CountingProof/LegacyTagCount.lean),
[LegacyStarCounts](../lean/CombUnipotent/CountingProof/LegacyStarCounts.lean)
and [LegacyReport](../lean/CombUnipotent/CountingProof/LegacyReport.lean).

## 5. Orthogonal tails

The tail used in the counting recursion is an ordered word of length

$$
k=\left\lfloor\frac{r_1-r_2}{2}\right\rfloor+1.
$$

Use the corrected cut height even when the first orthogonal slot is
selected. This slot exchanges the two row assignments in Counting (8.9).
Using the original unswapped cut in that case introduces
$(r_2-r_3)/2$ extra letters.

### B tail

Put

$$
h_B=\max(|L_1|,|R_2|)=r_2/2.
$$

Take the letters of $R_1$ strictly below height $h_B$.
Add one boundary letter $e_B$.

- When $h_B=0$ or $Q(h_B,1)\in\{\bullet,s\}$, take $c$ for
  B⁺ and $s$ for B⁻.
- Otherwise take $Q(h_B,1)$.

Sort the resulting multiset in the order $s<r<c<d$.

### D tail

For a nonempty D input put

$$
h_D=\max(|R_1|,|L_2|-1)
    =\max(0,(r_2-1)/2).
$$

Take the letters of $L_1$ strictly below height $h_D$.
Apply the exceptional replacement of its first letter by $c$ precisely
when all of the following conditions hold.

1. $r_2=r_3>0$.
2. At height $h_D+1$, the first two left columns contain $r,c$ respectively.
3. Every entry $P(i,1)$ with $h_D+1\le i\le |L_1|$ belongs to $\{r,d\}$.

Sort the resulting multiset in the same order as in B. The interval
condition prevents a second $c$ from being inserted into a column
that already contains one. It is the condition used in Counting
§10.4(a) and in the shape-based D descent of `standalone.py`.

At empty D, Counting uses the formal one-letter word $d$. This is a
counting boundary convention. Construction stops at the empty painting.

### Last letter and the historical shortcut

The mathematical last letter $x_\tau$ is the maximum of the corrected
tail word. Its three classes are

$$
\mathrm{DD}=\{d\},\qquad
\mathrm{RC}=\{r,c\},\qquad
\mathrm{SS}=\{s\}.
$$

[`compute_tail_symbol`](../standalone.py#L1979) often reads the original
first-column bottom letter directly. The following are the precise
discrepancies on admissible paintings with the indicated labels.

**B.** Let $a=|L_1|$, $b=|R_1|$ and $h=h_B$. An incorrect
result occurs exactly when

$$
a<b,\quad \gamma=B^+,\quad
(h=0\text{ or }Q(h,1)\in\{\bullet,s\}),\quad
Q(b,1)\in\{s,r\}.
$$

The correct maximum is $c$. The historical shortcut gives $s$ or
$r$, so it can change the SS versus RC distinction. The B⁻ branch
correctly identifies the maximum.

**D.** Let $a=|R_1|$, $b=|L_1|$. With the original partition supplied,
a discrepancy occurs exactly when

$$
b>a+1,\quad r_2=r_3>0,\quad
(P(a+1,1),P(a+1,2))=(r,c),\quad P(b,1)=r.
$$

Without the optional partition argument, omit the condition $b>a+1$.
The shortcut returns $r$ in place of $c$, preserving the RC class.

In every discrepancy the test for $d$ remains correct.
`build_pbp_bijection` uses only that test. Neither `countPBP` nor
`compute_AC` calls `compute_tail_symbol`.

For the full tail signature, sum the individual letter contributions
$(0,2),(2,0),(1,1),(1,1)$ for $s,r,c,d$, respectively.
A last letter $r$ alone does not imply that all letters are $r$.
The second signature coordinate vanishes exactly when the whole
nonempty tail consists of $r$'s.

See [the selected-tail definitions](../lean/blueprint/src/chapters/selection.tex),
[the tail chapter](../lean/blueprint/src/chapters/tail.tex),
[LegacyTail](../lean/CombUnipotent/CountingProof/LegacyTail.lean) and
[LegacyTailD](../lean/CombUnipotent/CountingProof/LegacyTailD.lean).

## 6. Descent

### Naive descent

`naive_descent(drc, gamma)` returns `(new_drc, new_gamma)`.
The first operation removes one column.

| Source | Removed column | Target |
|---|---|---|
| B⁺, B⁻ | $R_1$ | M |
| C | $R_1$ | D |
| D | $L_1$ | C |
| M | $L_1$ | B⁺ or B⁻ |

M descends to B⁻ exactly when the removed left word contains $c$.
Otherwise the label is B⁺.

For the redistribution step, let $A,B$ denote corresponding left and
right column words **after** removal of the prescribed first column.
Let $a,b$ be their respective prefix lengths through $s$, counting dots
and $s$. Write $A[a:]$ and $B[b:]$ for the suffixes after these prefixes.
Missing columns have length zero. Put $t$ equal to the length of $B$.

| Target | New left word | New right word |
|---|---|---|
| D | $\bullet^t s^{a-t}A[a:]$ | $\bullet^t$ |
| C | $\bullet^a A[a:]$ | $\bullet^a s^{t-a}$ |
| M | $\bullet^b s^{a-b}A[a:]$ | $\bullet^b B[b:]$ |
| B± | $\bullet^a A[a:]$ | $\bullet^a s^{b-a}B[b:]$ |

The admissible input inequalities ensure the required exponents are
nonnegative in the appropriate descent. Remove empty words after
redistribution. In the selected-shape algorithm a selected first C or M
slot must first be undone as described in section 7.

### Orthogonal corrections

The corrected descent is a modification of the naive result. The
following formulas use the source columns $L_j,R_j$.

**B⁺.** Put $a=|L_1|$ and $b=|R_2|$.

- If the first orthogonal slot is unselected, $r_2>0$, and
  $Q(a,1)\in\{r,d\}$, change the bottom of the new first left column
  to $s$.
- If the slot is selected and $Q(b,1)\in\{r,d\}$, change the bottom
  of the new first right column to $r$.
- B⁻ uses the naive result.

On legal selected shapes the slot is selected exactly when $a<b$.
The historical shape fallback tests $a+2\le b$ and includes an
additional right-column correction. At $b=a+1$, this additional check
changes the final $d$ to $r$ under the required source condition.
The combined implementation gives the correct cells on admissible inputs.

**D.** Put $a=|R_1|$ and $b=|L_2|$.

- If the first orthogonal slot is unselected and $b=a+1>0$, check
  $P(b,2)=c$ and $P(i,1)\in\{r,d\}$ for every $b\le i\le |L_1|$.
  When these checks hold, change the bottom of the new first left column
  to $r$.
- If the slot is selected, read $x=P(b-1,1)$. When
  $x\in\{r,c\}$, replace the last two entries of the new first left
  column by $r,x$.

For nonempty legal D inputs, the selected branch is characterized by
$b\ge a+2$. The first branch uses the whole interval in the original
first column. Using only its endpoints can identify two distinct
extended parameters and produce an illegal tail.

The cellwise proofs are in the
[selected descent chapter](../lean/blueprint/src/chapters/selected_descent.tex).
The [D exception analysis](../lean/CombUnipotent/MYD/DException.lean)
explains the correction to Construction.

### Optional selection argument

The historical interface is

```python
descent(drc, rtype, dpart=None, wp=None)
```

The `dpart` argument is unused. When `wp` is omitted the program uses
the shape tests above. When `wp` is supplied, the [B⁺](../standalone.py#L865)
and [D](../standalone.py#L919) branches test `1 in wp`.
The actual slot of $(2,3)$ is zero.

For D, replacing this Boolean test with `0 in wp` gives the correct
selected descent on every cell of a nonempty admissible input. The
original explicit test changes the result on an entire family of legal
selected paintings. The B⁺ test also reads the wrong index. Its separate
fallback correction must be accounted for when determining the effect
on the final cells.

The `compute_AC` and `build_pbp_bijection` call sites omit the optional
selection argument. Their comparisons use the shape-based branches.
See [LegacySelection](../lean/CombUnipotent/MYD/LegacySelection.lean).

### Descending the choices

In one-based row numbering, send each selected pair
$(i,i+1)$ with $i\ge2$ to $(i-1,i)$. Discard $(1,2)$.
`dual_descent_pp` operates on row pairs. `_descend_wp` implements this
map in terms of slot indices for the supported types.

```python
if rtype in ('C', 'M'):
    wp_prime = frozenset(i - 1 for i in wp if i >= 1)
else:
    wp_prime = frozenset(wp)
```

The unchanged B and D slot indices reflect the change in starting
position of the pairs after deleting the first row.

### Orbit descent and diagnostic chains

`orbit_descent` removes the first positive row and exchanges the types
C and D, or M and B. For the empty D partition it returns the single-box
C partition. Orbit descent without a painting records the B type without
its exterior label.

`descent_chain` records `(drc, gamma, signature, epsilon, dpart)` at
each step. It stops on an empty C, M or D painting. An empty B painting
can descend once more to empty M in this diagnostic chain. The function
uses a limit of 1000 iterations and catches descent exceptions, so a
returned list can be incomplete.

`descent_chain_signatures` retains the type, ordered signature and
painting bit at each step. It omits the independent selection data
needed to reconstruct a general extended parameter.

## 7. The recursive painting dictionary

`build_pbp_bijection(dpart, rtype)` creates the selected-shape lists
and the map to special paintings with independent decorations.

```python
bijection, table = build_pbp_bijection(dpart, rtype)
special_drc, wp = bijection[drc]
```

`table[wp]` is the list of all paintings on the shape specified by `wp`.
Every special painting maps to itself with the empty selection. If
there are no primitive indices, this is the complete dictionary.

### C and M inverse shape changes

When index zero is selected, the program first erases that decision
on the painting. Later choices remain unchanged.

For M, `twist_M_nonspecial` exchanges the first left and right words
and simultaneously translates their letters by

$$
c\leftrightarrow d,\qquad r\leftrightarrow s,\qquad
\bullet\mapsto\bullet.
$$

The operation allows empty partners and is self-inverse.

For C put $f=L_1$, $g=L_2$, $h=R_1$, and use Python indexing
and slicing in the following table. Let $k=|h|$ and
$\ell=|f|-k-2$. The selected shape guarantees $\ell\ge0$.
Write `ell` for $\ell$ and `+` for word concatenation.

| Test, in order | New $L_1$ | New $L_2$ | New $R_1$ |
|---|---|---|---|
| `f[-2]=='c'`, `k>0`, `f[k-1]=='r'` | `f[:k-1] + 'cd'` | `g` | `h + 's'*(ell+1)` |
| Remaining `f[-2]=='c'` cases | `f[:k] + '*'` | `g` | `h + '*' + 's'*ell` |
| `len(g)==k+1`, `g[-1]=='c'`, `f[-1]=='d'` | `f[:k] + '*'` | `g[:k] + 'r'` | `h + '*' + 's'*ell` |
| Remaining cases | `f[:k] + f[-1]` | `g` | `h + 's'*(ell+1)` |

All later words are unchanged. The tests are evaluated in the displayed
order. The third branch reads the final letter of $g$ only after the
length test succeeds.

The formulas agree with the inverse of Counting Lemma 10.3, including
the exceptional second-column cell. In particular, the exceptional cell
being $c$ already forces the second left column to have height $k+1$.
Filtering empty words recovers the canonical finite tuples.

See [LegacyTwist](../lean/CombUnipotent/CountingProof/LegacyTwist.lean)
and [LegacyTwistC](../lean/CombUnipotent/CountingProof/LegacyTwistC.lean).

### C and M inverse lookup

Build a table of the special paintings keyed by their descent and
descended label.

1. Apply the inverse first-pair change when required.
2. If that erases the only selected index, return the changed painting
   together with the original selection.
3. Otherwise descend the changed painting and save its resulting label.
4. Recursively map the descended painting into the special family of
   the smaller partition.
5. Look up the unique special painting whose descended diagram and
   label agree with that result and the saved label.

For M, read the descended B label **after** the first-column change.
The smaller dictionary uses untagged column tuples, so the saved label
is essential to the inverse query.

### B and D inverse lookup

The orthogonal special table uses the key

$$
\bigl(\operatorname{drc}(\nabla\tau),
      (p_\tau,q_\tau),
      \mathbf{1}_{x_\tau\ne d}\bigr).
$$

For B the historical dictionary uses B⁺ throughout its untagged
matching step. For a selected painting, descend with the shape-based
branch, recursively map the result into the smaller special family,
and substitute that painting in the first component of the key.

The original `compute_tail_symbol` shortcut supplies the correct third
component even when it misreads $c$. The orthogonal step preserves the
ordered signature and the selected tail multiset. The symplectic step
preserves the label, ordered signature and tail class of the next descent.
These invariants give existence and uniqueness of each requested special
entry, including the equal-row restrictions after two descents.

The resulting map is a bijection

$$
\coprod_{w\subseteq\mathrm{PP}}
  \mathrm{PBP}_\gamma(\check{\mathcal O},w)
\ \longrightarrow
  \mathrm{PBP}_\gamma(\check{\mathcal O},\varnothing)
  \times\mathcal P(\mathrm{PP}).
$$

It preserves the selection and ordered signature, and fixes the empty
selection. In B the exterior sign can be restored after the untagged
matching step.

The original finite column tuples occur without repetition as source
keys. The values form a permutation of the extended special-family list.
A query has no match exactly when its two tuples are absent from the
source list.

See [LegacyDictionary](../lean/CombUnipotent/CountingProof/LegacyDictionary.lean)
and [LegacyDictionaryList](../lean/CombUnipotent/CountingProof/LegacyDictionaryList.lean).

## 8. Associated cycle recursion

The historical interface is

```python
compute_AC(special_drc, wp, gamma, cache=None)
```

Supply a legal **special-shape painting**, an admissible independent
selection, and an effective exterior label. If the original painting
belongs to a selected shape, obtain `(special_drc, wp)` from the
dictionary in section 7 first.

### Signatures of marked diagrams

At row length $\ell=2h+e$, $e\in\{0,1\}$, let $(x,y)=E(\ell)$.
Its contribution to `_ils_sign` is

$$
\bigl((h+e)|x|+h|y|,\ h|x|+(h+e)|y|\bigr).
$$

The contribution to `_ils_firstcol_sign` is $(|x|,|y|)$ at odd
lengths and $(|y|,|x|)$ at even lengths.

Write $(u,v)$ for the source signature and $(\alpha,\beta)$
for its first-column signature. The auxiliary signature used in
Construction §9.5 is $(\beta,\alpha)$. Compute both pairs from the
source marks before truncation.

### Twists, augmentation and truncation

For an orthogonal character twist $(t_+,t_-)\in\{1,-1\}^2$,
`_ils_twist_BD` leaves even lengths unchanged. At length $2h+1$
it sends

$$
(x,y)\longmapsto
(t_+^{h+1}t_-^h x,\ t_-^{h+1}t_+^h y).
$$

The determinant twist uses $(-1,-1)$. The post-lift twist in B and D
uses $(1,-1)$ when the painting bit is one.

For an integer $j$, `_ils_char_twist_CM` implements $T^j$.
When $j$ is odd it negates both coordinates at lengths
$\ell\equiv2\pmod 4$. All other coordinates are unchanged.

Augmentation by $(a,b)$ prepends that pair to the tuple, increasing
every old length by one. The general signed truncation helper subtracts
a pair from the length-one entry. For each mark $x$ and proposed
decrement $t$, it requires $x\ge t\ge0$ or $x\le t\le0$.
A failed truncation gives no surviving term.

The specialized split branches in the program use the positive-entry
tests below.

### The four single-term lifts

`theta_lift_ils(ils, rtype, p, q)` takes a **target** type and target
signature. Its return value is a list of surviving ILS tuples.

For orthogonal targets B and D put

$$
a=p-u-\beta,\qquad b=q-v-\alpha.
$$

If either coordinate is negative, return the empty list. Otherwise
twist the source by $T^j$ and then prepend $(a,b)$.

| Target | Exponent $j$ |
|---|---|
| D | $(p-q)/2$ |
| B⁺, B⁻ | $(p-q+1)/2$ |

For C and M the target signature is $(n,n)$. Put

$$
a=n-u-\beta,\qquad b=n-v-\alpha.
$$

The historical exponent uses the source signature.

| Target | Historical exponent | Corrected exponent |
|---|---|---|
| C | $(u-v)/2$ | $(u-v)/2$ |
| M | $(u-v-1)/2$ | $(u-v+1)/2$ |

Apply the following branch rules.

1. If $a,b\ge0$, prepend $(a,b)$ and then apply $T^j$.
2. If $(a,b)\in\{(-1,-1),(-2,0),(0,-2)\}$, read the first source
   pair $(x_1,y_1)$. For $x_1>0$, produce
   $((0,0),(x_1-1,y_1),E(2),E(3),\ldots)$. For $y_1>0$, produce
   $((0,0),(x_1,y_1-1),E(2),E(3),\ldots)$. Apply $T^j$ separately
   to each surviving tuple, in this order.
3. In all other cases return the empty list.

All three historical B-to-M output branches use the same old exponent.
The corrected version uses the source signature before either possible
truncation. The inverse-direction M-to-B exponent remains unchanged.

The partial access to `ils[0]` in the split branch can fail for an
arbitrary empty source with a symplectic target and $n=-1$.
The associated-cycle recursion takes $n$ from a cell count, so that
failure cannot occur there.

These formulas describe the ordinary specialized lift used by the
program. The more general positive-defect formulas in Construction
§9.5 require the separate qualifications in the
[paper corrections](../papers/BMSZ_combinatorial_corrections.md).

### Recursive evaluation

An empty painting terminates `compute_AC` immediately. The decision
uses the number of cells in both diagrams.

| Label | Returned list |
|---|---|
| `B+` | `[(1, ((1, 0),))]` |
| `B-` | `[(1, ((0, -1),))]` |
| `C`, `D`, `M` | `[(1, ())]` |

For a nonempty painting on a cache miss, the essential recursion is

```python
z = signature(special_drc, gamma)
eps = epsilon(special_drc, gamma)
first = wp is not None and 0 in wp

child_drc, child_gamma = descent(special_drc, gamma)
child_wp = _descend_wp(wp, gamma) if wp else None
source = compute_AC(child_drc, child_wp or None, child_gamma, cache)

answer = []
for coeff, ils in source:
    if gamma in ('C', 'M') and first:
        ils = _ils_twist_BD(ils, (-1, -1))
    for lifted in theta_lift_ils(ils, gamma, *z):
        if gamma in ('B+', 'B-', 'D') and eps:
            lifted = _ils_twist_BD(lifted, (1, -1))
        answer.append((coeff, lifted))
```

Each level independently applies its own bit and twist. In B and D the
source is lifted first and the target may then be twisted. In C and M
the source may be determinant-twisted before lifting.

The descent call receives no `wp` argument. It acts on the special
painting, while `_descend_wp` updates the independent decoration.
The two choices stay synchronized under the recursive type changes.

### Cache and historical markings

The cache key is `(drc, rtype, wp if wp else None)`. The empty
decoration and `None` therefore share the same key. Empty paintings
return their base lists without consulting the cache. For a nonempty
painting the program computes the signature, bits and descent before
checking the cache. A hit bypasses the recursive call and lifting loop.

The mathematical cache comparison assumes an empty cache or a sound
preloaded cache whose valid keys contain the historical answer lists.
It also assumes no external mutation of stored answers. An arbitrary
preloaded value at a nonempty input can be returned verbatim.

To convert the complete historical result to the corrected marking,
apply the following relabelling once to every final ILS.

| Final label | Row lengths at which both marks change sign |
|---|---|
| B⁺, B⁻ | $3,5\bmod 8$ |
| M | $2,4\bmod 8$ |
| C, D | none |

This applies to the entire recursion, including split terms. It preserves
the order, coefficients and underlying signed diagrams. Equivalently,
compute with the corrected B-to-M exponent at every lift and omit the
final relabelling.

See [the marked diagram chapter](../lean/blueprint/src/chapters/ils.tex),
[LegacyAC](../lean/CombUnipotent/MYD/LegacyAC.lean),
[LegacyILS](../lean/CombUnipotent/MYD/LegacyILS.lean),
[StandaloneLift](../lean/CombUnipotent/MYD/StandaloneLift.lean) and
[CycleTransport](../lean/CombUnipotent/MYD/CycleTransport.lean).

## 9. Visualization and the independent lifting code

### Standalone lifting tree

`gen_lift_tree(dpart, rtype, format='svg', filename=None)` starts with
the special paintings, all primitive decorations and both exterior signs
in B. Its node key is `(drc, wp, gamma)`.

The tree follows shape-based descent and the independent selection update.
Its roots are empty paintings in C, D or M. Empty B nodes descend to
empty M. The historical graph computation then propagates
`FrozenMultiset` values from roots to children, applying the pre-lift and
post-lift character rules described in section 8.

The three renderings use the requested output format.

| Filename stem | Contents |
|---|---|
| `filename` | Local-system groups and their lift and character edges |
| `filename_ext` | One node per extended painting |
| `filename_comb` | Local-system headers, extended paintings and descent edges |

The local-system grouping uses the multiset and total cell count.
The grouping key permits different exterior labels to appear together.

The diagram display associates each selected slot with the following
**zero-based** column positions.

| Type | Left column | Right column |
|---|---|---|
| C, M | $i$ | $i$ |
| D | $i+1$ | $i$ |
| B | $i$ | $i+1$ |

`gen_descent_tree` is a separate display routine. The visual graph is
a diagnostic aid. The list comparison for `compute_AC` does not by
itself certify the grouping, layout or rendered edges.

### Package lifting routines

[`combunipotent/drclift.py`](../combunipotent/drclift.py) also implements
inductive lifting from smaller groups. Its entry points include the
following operations.

| Entry point | Role |
|---|---|
| `lift_drc_D_C`, `lift_drc_D_C_gd` | Ordinary and generalized D-to-C diagram lifts |
| `lift_drc_C_D` | C-to-D lifts with character choices |
| `lift_extdrc_B_M` | B-to-M lift using an extended B diagram |
| `lift_drc_M_B` | M-to-B lifts with character choices |
| `lift_DRCLS` | Joint propagation of diagrams and local-system data |
| `test_dpart2drcLS` | Induction driven by a dual partition |
| `test_purelyeven` | Induction driven by the group-side partition convention |

[`lsdrcgraph.py`](../combunipotent/lsdrcgraph.py) uses
`test_purelyeven`, builds a local-system graph through `LS_graph`,
and combines it with diagram data in `tdict_LSDRC_tograph`.

The distinction between dual and group-side partition conventions matters
when comparing individual diagrams across these entry points. A selected
diagram can be converted to an extended special parameter through the
dictionary in section 7 before evaluating the standalone cycle.

## 10. Verification boundaries

The principal formal comparisons cover the following mathematical results.

- The padded shape loops enumerate all legal primitive selections without
  duplicate shape keys.
- The ordinary strip generators enumerate exactly the admissible paintings
  at each shape.
- The counting recursions give the specified signature coefficients and
  selection factors.
- The inverse shape changes and recursive dictionary queries have the
  stated unique answers on valid inputs.
- The shape-based associated-cycle recursion gives the historical list,
  including the split terms, with the stated cache assumptions.
- The corrected marking is obtained by the explicit final relabelling.

The following distinctions remain important.

- An interpreter-level verification of Python list access, exceptions,
  dictionary mutation, serialization, SymPy and Graphviz is outside these
  mathematical comparisons. The empty D exception of the separate
  `dpart_to_bipartition` helper in section 2 follows from source inspection.
- The optional explicit-selection branch of `descent` has the index issue
  in section 6. The corrected shape-based recursion does not establish
  correctness of arbitrary calls to that interface.
- [`tests/test_compare_ls.py`](../tests/test_compare_ls.py) contains
  routines for comparing normalized outputs of the historical programs.
  Its conversion to `frozenset` loses repeated occurrences. Its comparison
  path can also skip inputs when an entry point raises an exception.
  Such a comparison cannot establish equality of ordered lists or
  multiplicities across the two implementations.
- Agreement of the complete independent `drclift.py` induction and graph
  pipeline with the standalone list recursion requires its own comparison.
  The formal dictionary theorem supplies the diagram correspondence used
  in that comparison.
- The identification of the combinatorial results with the relevant
  representation-theoretic objects uses the hypotheses listed in the
  [blueprint status chapter](../lean/blueprint/src/chapters/status.tex).

For a compact record of the original return values and known discrepancies,
see the [program audit](../lean/docs/blueprints/program_audit.md).
