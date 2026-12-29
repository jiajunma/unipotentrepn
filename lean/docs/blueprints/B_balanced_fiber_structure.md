# Double descent fibers for the balanced step in type B

Suppose the row lengths of the dual partition are positive even integers in weakly decreasing order. The balance condition gives $r_2=r_3$.
Fix the empty choice set and put $h_P=r_2/2$, $h_Q=r_1/2$, $k=h_Q-h_P+1$.
After removing the first columns on the left and right, the new first column of the right diagram has height exactly $h_P$.
For a $B^+$ painting $\sigma$ after descent, write $x=Q_\sigma(h_P-1,0)$, with indices starting at zero.

[CorrespondenceB.lean](../../CombUnipotent/CountingProof/CorrespondenceB.lean)
uses `ValidCol0_B` to describe the two columns to be restored. When the first column on the left consists entirely of dots, the first column on the right requires a tail string of length $k-1$.
When the last cell of the first column on the left is $c$, the tail string of the first column on the right has length $k$. A tail string of length $j$ consists of zero or more $s$'s,
zero or more $r$'s, and an optional final $d$, giving $(j+1)+j=2j+1$ possibilities.
The two branches together give $4k$ possibilities, whose compatibility with $x$ remains to be checked.

| $x$ | Compatibility condition | Fiber size | Lean theorem |
|---|---|---|---|
| $d$ | All possibilities in both branches are allowed | $4k$ | `fiber_card_B_bal_Qd` |
| $r$ | The tail string in the second branch must begin with $s$ | $4k-2$ | `fiber_card_B_bal_Qr` |
| Dot or $s$ | Only the first branch is allowed | $2k-1$ | `fiber_card_B_bal_Qlow` |

When $x=r$, the boundary cell of the first column on the right cannot exceed $r$, and no additional $r$ may be placed in the same row.
The second branch therefore excludes two strings, the string consisting entirely of $r$'s and the same string with the last cell changed to $d$. When $x$ is a dot or $s$,
monotonicity across columns and the restriction to at most one $s$ per row force the boundary cell to be a dot. For each of these three cases, Lean provides
proofs of first-column extraction, lifting, and the round-trip identities, so the table gives exact cardinalities.

Exchanging the $B^+$ and $B^-$ labels preserves the diagram and its painting. Summing over both labels gives the
[balanced recurrence](balanced_double_descent_theorem.md).
