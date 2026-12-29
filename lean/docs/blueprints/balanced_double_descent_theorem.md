# Proof of the balanced recurrence in type B

We retain the notation of [double descent fibers](B_balanced_fiber_structure.md).
For the smaller partition, let $u,v,w$ be the respective counts in $B^+$ for $x=d$, $x=r$, and $x\in\{\bullet,s\}$.
Changing the label preserves $x$, so the three counts are the same in $B^-$.

[CorrespondenceB.lean](../../CombUnipotent/CountingProof/CorrespondenceB.lean)
's `card_B_combined` proves the total count and the counts for the two classes $DD$ and $SS$ by simultaneous induction.
When the first column of the right diagram is nonempty, $DD$ collects the $d$'s for both labels, and $SS$ collects the dots and $s$'s for $B^-$.
The remaining class $RC$ collects all entries other than $d$ for $B^+$ and the $r$'s for $B^-$. Hence

$$
(DD,RC,SS)=(2u,2v+w,w).
$$

By `card_B_bal_grouped_fiber`, the total count for both labels after restoring the first columns is

$$
2u\cdot4k+2v(4k-2)+2w(2k-1)=DD\cdot4k+RC(4k-2).
$$

Here we use $2(2k-1)=4k-2$. Subdividing further according to the last cell of the first column of the new right diagram,
`card_B_DD_alpha_bal_grouped_fiber` and `card_B_SS_alpha_bal_grouped_fiber`
give the other two equalities needed for the induction. Subtracting the counts of these two classes from the total recovers $RC$.
This agrees with the balanced branch in [Counting.lean](../../CombUnipotent/Counting.lean)
of `countPBP_B`.
