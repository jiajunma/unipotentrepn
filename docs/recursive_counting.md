# Recursive counting of painted bipartitions

[Counting](../papers/BMSZ_counting_reduction_v4.pdf) §§8 and 10 counts paintings at an ordered signature. Three operations affect the answer independently. One can sum over signatures, sum over primitive selections, or include both labels in type $B$. The original programs make different choices.

## What each function counts

Let $\lambda=(r_1,r_2,\ldots)$ be a good-parity dual partition, $I$ its set of primitive pairs and $e=\mathbf 1_{(1,2)\in I}$. For the four ordinary types write $a_z$ for the number of paintings at signature $z=(u,v)$ for **one fixed selection**. Include both labels in $B$. Proposition 10.2 gives signature-preserving bijections between selections, separately for each label. The full combinatorial count at $z$ is therefore $2^{\# I}a_z$.

| Entry point | Return value | Reading the result |
|---|---|---|
| [`standalone.countPBP`](../standalone.py#L2067) | Number of paintings for one selection, summed over signatures, with a single label in $B$ | The two $B$ labels have equal totals. Their coefficients at a specified signature can differ. |
| [`countB`](../combunipotent/recursive.py#L138), [`countD`](../combunipotent/recursive.py#L56) | Three polynomials per selection | Add them and extract $[p^u q^v]$ to get $a_z$. Both $B$ labels are included. |
| [`countC`](../combunipotent/recursive.py#L114), [`countM`](../combunipotent/recursive.py#L200) | $2^e a_z$ at the unique balanced signature | Multiply by $2^{\# I-e}$ for the full count. |
| [`countCS`](../combunipotent/recursive.py#L237) | Full $C^*$ signature polynomial | Take the requested coefficient. |
| [`countDS`](../combunipotent/recursive.py#L224) | Full balanced $D^*$ count on nonempty inputs | Empty input triggers an assertion. Its mathematical count is one. |

In [recursive.py](../combunipotent/recursive.py), `evalsignature` adds the three orthogonal components and retains the variables. `countunip` performs this addition for $B,D$ and otherwise returns the selected function's result. Substitution $p=q=1$ adds **all** signature coefficients. The [display rule for untagged B paintings](../lean/CombUnipotent/CountingProof/LegacyTag.lean) in `gp_form_B` chooses the label giving even first coordinate. It displays the full two-label coefficient there and zero at odd first coordinates.

Proofs cover [independence of the selection](../lean/CombUnipotent/CountingProof/Independence.lean), [the standalone count](../lean/CombUnipotent/CountingProof/Standalone.lean), [the first-pair factor](../lean/CombUnipotent/CountingProof/LegacyFirstChoice.lean) and [the comparison at each real form](../lean/CombUnipotent/CountingProof/LegacyOrdinary.lean). In the four ordinary branches of `countunip`, the value read at $z$ is strictly below the full count exactly when $a_z>0$ and at least one primitive choice remains uncounted.

## Primitive pairs and ordered shapes

Use positive rows in weakly decreasing order, continued mathematically by zeros. In $B,M$ all rows are even. In $C,C^*$ all rows are odd with odd total, and in $D,D^*$ all rows are odd with even total. Write $M$ for $\widetilde C$. For the ordinary types the paper pair $(i,i+1)$ has program index $k\ge0$ given by

$$
 i=\begin{cases}
  2k+2 & B,D,\\
  2k+1 & C,M.
 \end{cases}
$$

It is **primitive** exactly when $r_i-r_{i+1}$ is positive and even. Thus the test on good-parity input is $r_i>r_{i+1}$ for $B,M$ and $r_i>r_{i+1}>0$ for $C,D$. A final odd row paired with zero is tailed. A final even row in the first slot can be selected.

The choice $\wp\subseteq I$ determines ordered diagrams $(\iota_\wp,\jmath_\wp)$ by (8.9). Write $L_j,R_j$ for their column heights, numbered from one. Put $(a,b)=(r_i,r_{i+1})$ and interchange $a,b$ when the pair is selected. Define

$$
 H_+(t)=\left\lfloor\frac{t+1}{2}\right\rfloor,\qquad
 H_-(t)=\left\lfloor\frac{\max(t-1,0)}{2}\right\rfloor .
$$

| Type | Separate column | Slots for pair index $k$ | Heights in left, right order |
|---|---|---|---|
| $B$ | $R_1=r_1/2$ | $(L_{k+1},R_{k+2})$ | $(a/2,b/2)$ |
| $M$ | none | $(L_{k+1},R_{k+1})$ | $(a/2,b/2)$ |
| $D$ | $L_1=H_+(r_1)$ | $(L_{k+2},R_{k+1})$ | $(H_+(b),H_-(a))$ |
| $C$ | none | $(L_{k+1},R_{k+1})$ | $(H_+(b),H_-(a))$ |

A tailed odd pair gives $(0,(a-1)/2)$, a vacant pair gives $(0,0)$, and an empty $D$ diagram has $L_1=0$. Omit zero heights. Each side is already weakly decreasing, since every row in an earlier pair dominates every row in a later pair. The ordered left diagram determines the selection.

The loops in [drc.py](../combunipotent/drc.py#L135) and [standalone.py](../standalone.py#L591) sort positive rows and pad as needed to make the paired part even in length. They append $0$ in $B,M$ and $-1$ in $C,D$. The sentinel $-1$ fails the nonnegative second-entry test and gives $(-1+1)/2=0$ in the left slot. Both routines drop nonpositive column heights and sort. Even on the empty input, the separate $B,D$ entry is available from padding. The distinct helper [`dpart_to_bipartition`](../standalone.py#L162) reads the first row directly on empty $D$ and raises an indexing error.

See [the column formulas](../lean/CombUnipotent/MYD/Primitive.lean), [integer padding and division](../lean/CombUnipotent/CountingProof/LegacyShapes.lean) and [the two orders of subset enumeration](../lean/CombUnipotent/CountingProof/LegacyShapesEnumeration.lean). The package enumerates combinations by cardinality. The standalone routine uses bit masks. Each gives $2^{\# I}$ distinct ordered shape pairs.

## Tail and tail symbol

For an ordinary orthogonal painting $(P,Q,\gamma)$ on the chosen shapes, measure the cut from the top, with one-based rows. Use

$$
 h_B=\max(L_1,R_2)=r_2/2,\qquad
 h_D=\max(R_1,L_2-1)=H_-(r_2).
$$

* In $B$ take $Q(i,1)$ for $h_B<i\le R_1$. Include one extra letter. Use $Q(h_B,1)$ if $h_B>0$ and this letter is $r$ or $d$. Otherwise include $c$ for $B^+$ and $s$ for $B^-$.
* In nonempty $D$ take $P(i,1)$ for $h_D<i\le L_1$. Replace the first letter by $c$ exactly under the [full interval condition](descent_algorithm.md#type-d). For empty $D$ use the formal letter $d$ for the class only. The empty painting itself has signature $(0,0)$.

Sort the multiset in order $s<r<c<d$. Its greatest letter is $x_\tau$ and its length is $\lfloor(r_1-r_2)/2\rfloor+1$. Each $r,s,c,d$ contributes $(2,0),(0,2),(1,1),(1,1)$ respectively to the tail signature. Thus the second component vanishes precisely when every letter is $r$.

On special nonempty shapes these cuts reduce to $L_1$ in $B$ and $R_1$ in $D$. If $(2,3)\in\wp$, using those special-shape cuts on the chosen shapes would add $(r_2-r_3)/2$ excess letters. The corrected cuts account for the exchanged heights. See [the selected tail](../lean/CombUnipotent/CountingProof/SelectedTail.lean), [the error in the printed word](../lean/CombUnipotent/CountingProof/PrintedTail.lean) and [the column test](../lean/CombUnipotent/CountingProof/TailLegality.lean).

The last-cell shortcut in [`compute_tail_symbol`](../standalone.py#L1979) can read $s$ or $r$ for $c$ in $B^+$ and $r$ for $c$ in $D$. Reading $s$ for $c$ changes the tail class. The test $x_\tau=d$ survives in both types. The recurrence below never calls this helper. The recursive dictionary uses only the $d$ test. See the [B comparison](../lean/CombUnipotent/CountingProof/LegacyTail.lean) and [D comparison](../lean/CombUnipotent/CountingProof/LegacyTailD.lean).

## Orthogonal signature polynomials

For one selection split the polynomial $\sum_\tau p^{p_\tau}q^{q_\tau}$ into a triple $F=(F_{\rm DD},F_{\rm RC},F_{\rm SS})$ according as $x_\tau$ belongs to $\{d\},\{r,c\},\{s\}$. Write

$$
 R=p^2,\quad S=q^2,\quad U=pq,\qquad
 \nu_j=\sum_{i=0}^j R^i S^{j-i},\qquad \nu_j=0\quad(j<0).
$$

Here $R,S,U$ are the weights of $r,s$ and either of $c,d$. Counting letters on both diagrams, put

$$
 (u_0,v_0)=(\#\bullet+2\#r+\#c+\#d,\ \#\bullet+2\#s+\#c+\#d).
$$

The [ordered signature](../standalone.py#L687) is $(u_0,v_0)$ in $D$, $(u_0+1,v_0)$ in $B^+$ and $(u_0,v_0+1)$ in $B^-$. In $C,M$ each coordinate equals the total number of boxes in the pair of diagrams.

The routine [`rs_n`](../combunipotent/recursive.py#L36) computes $\nu_j$. The empty $D$ input gives $(1,0,0)$. For a single $B$ row $2a$ the triple is

$$
 F_B(2a)=
 \left(U(p+q)\nu_{a-1},\ p\nu_a+qR\nu_{a-1},\ qS^a\right).
$$

Setting $a=0$ gives the empty $B$ value $(0,p,q)$.

### Tail factors and Proposition 10.11

For $r_2>0$ let $k=(r_1-r_2)/2+1$. The unrestricted and restricted tail triples are

$$
\begin{aligned}
 T_k &= \left(U\nu_{k-1}+U^2\nu_{k-2},\ (U+R)\nu_{k-1},\ S^k\right),\\
 H_k &= \left((U^2+SU)\nu_{k-2},\ U\nu_{k-1}+SR\nu_{k-2},\ S^k\right).
\end{aligned}
$$

A legal tail is a string of $s$'s and $r$'s in order, followed by at most one $c$ and at most one $d$. In the DD component the suffixes $d,cd$ give the two terms. In RC there is either a final $c$ or a final $r$ without $c,d$. In SS the whole word consists of $s$'s. Requiring $s$ or $c$ keeps the words containing $c$ and forces at least one $s$ in each of the other groups. This gives $H_k$.

Let $(A,B,C)$ be the inner triple after deleting two rows, with the surviving selection. Then

$$
 F_\lambda=U^{r_2-1}
 \begin{cases}
  (A+B+C)T_k & r_2>r_3,\\
  A T_k+B H_k & r_2=r_3.
 \end{cases}
$$

The [double-descent image](../lean/CombUnipotent/CountingProof/BDImage.lean) is unrestricted at a strict drop. At equality the inner DD class allows all tails, RC requires $s$ or $c$, and SS contributes nothing. The signature identity adds $(r_2-1,r_2-1)$ to the inner and tail signatures. This explains the common exponent in both branches.

For a two-row $D$ input, the code uses $-1$ for the missing third row and takes the strict branch. The pair $(2,3)$ is tailed. The inner triple $(1,0,0)$ makes the two formulas identical. [PrintedRecurrence](../lean/CombUnipotent/CountingProof/PrintedRecurrence.lean) proves the equivalent version using the primitive test.

The printed shift can change the ordered coefficients even though every shift gives the same total at $p=q=1$. With the correct inner polynomial, the required shift is uniquely $r_2-1$. If $m$ is the number of rows, the printed shift works exactly when $r_2=m+1$ in the primitive branch or $r_2=m$ in the other branch. The latter equality is impossible in $D$. See [shift rigidity](../lean/CombUnipotent/CountingProof/ShiftRigidity.lean) and [the original code's polynomial identity](../lean/CombUnipotent/CountingProof/LegacySignature.lean).

### Split signature at the zero dual orbit

For $\lambda=1^{2n}$ in type $D$ with $n>0$ there are no primitive pairs. Each two-row update sends $(A,B,C)$ to $(UA,(R+U)A+UB,S(A+B))$. Induction from the empty triple gives

$$
 A=U^n,\quad B=n(R+U)U^{n-1},\quad
 C=nSU^{n-1}+(n-1)U^n.
$$

The total polynomial is $n(p+q)^2(pq)^{n-1}$. The three coefficients of $p^nq^n$ are $1,n,n-1$, summing to $2n$ at the split signature. The sum over all signatures is $4n$. See the [coefficient proof](../lean/CombUnipotent/CountingProof/SplitZero.lean) and the [independent Cartan calculation](../lean/CombUnipotent/Specht/CartanMultiplicityD.lean).

## Symplectic and metaplectic counts

For a nonempty input, let $(A,B,C)$ be the triple of the smaller orthogonal partition obtained by deleting the first row. Use type $D$ after $C$ and type $B$ after $M$. Evaluate all three entries at $p=q=1$ and include both $B$ labels.

For **one selection**, Proposition 10.12 gives

$$
 a_z=\begin{cases}
   A+B+C &(1,2)\in I,\\
   A+B &(1,2)\notin I .
 \end{cases}
$$

The [one-step image](../lean/CombUnipotent/CountingProof/CMTargets.lean) contains the whole smaller family at a strict drop and excludes the SS class at equality. A single odd $C$ row gives a strict drop to zero but no primitive pair. Both readings give one, since the inner empty $D$ triple has no SS term. A single positive $M$ row does give a primitive pair. Empty $M$ has count one. See [the terminal cases](../lean/CombUnipotent/CountingProof/CMPrimitive.lean).

The strict non-base branch of [`countC`](../combunipotent/recursive.py#L114) and [`countM`](../combunipotent/recursive.py#L200) returns $2(A+B+C)$, accounting for the two decisions at the first primitive pair. The equal branch returns $A+B$. The explicit one-row $C$ base returns one. Hence these routines return $2^e a_z$ and coincide with the single-selection count exactly when $e=0$. They give the full count exactly when $\#I=e$. The [standalone recurrence](../standalone.py#L2198) takes $A+B+C$ in its strict branch. The [Lean proof of the factor](../lean/CombUnipotent/CountingProof/LegacyFirstChoice.lean) includes the base cases.

## Quaternionic counts

For $C^*,D^*$, only the empty selection contributes. For $C^*$ put $G_{(x)}=\nu_{(x-1)/2}$. On a longer valid input with leading rows $x,y$ and remaining partition $\mu$, Proposition 10.13 gives

$$
 G_{(x,y,\mu)}=(pq)^{y+1}\nu_{(x-y)/2-1} G_\mu .
$$

Equality $x=y$ gives the zero polynomial. The ordered signature count is the corresponding coefficient. For nonempty $D^*$, Proposition 10.14 gives $G_{\lambda_{\rm tail}}(1,1)$ after dropping the first row. For empty $D^*$ the dual descent is the single box, giving one. The historical routine slices the empty list and sends it back to the odd-total assertion in [`countCS`](../combunipotent/recursive.py#L237). The [recurrence](../lean/CombUnipotent/CountingProof/LegacyStar.lean), [coefficient identity](../lean/CombUnipotent/CountingProof/LegacyStarPolynomial.lean) and [exact empty-input discrepancy](../lean/CombUnipotent/CountingProof/LegacyStarCounts.lean) are formalized.

## Scope

The ordinary count above uses the [Counting](../papers/BMSZ_counting_reduction_v4.pdf) convention for the relevant special orthogonal groups. [Construction](https://doi.org/10.1090/jams/1082) treats orthogonal groups and includes a determinant choice on a nonzero residual orthogonal space. The [comparison](../lean/blueprint/src/chapters/exhaustion.tex) separates these parameter sets. See also the [descent algorithm](descent_algorithm.md), the [implementation audit](../lean/docs/blueprints/program_audit.md) and the [combinatorial errata](../papers/BMSZ_combinatorial_corrections.md).
