# B 型平衡递推的证明

沿用[双下降纤维](B_balanced_fiber_structure.md)的记号。
在较小的分拆上，设 $u,v,w$ 分别为 $B^+$ 中 $x=d$、$x=r$ 和 $x\in\{\bullet,s\}$ 的个数。
换标签保持 $x$，故 $B^-$ 中三个数相同。

[CorrespondenceB.lean](../../CombUnipotent/CountingProof/CorrespondenceB.lean)
的 `card_B_combined` 同时归纳证明总数、$DD$ 和 $SS$ 两类的计数。
在右图首列非空时，$DD$ 收集两种标签的 $d$，$SS$ 收集 $B^-$ 的点和 $s$。
剩下的 $RC$ 收集 $B^+$ 的所有非 $d$ 和 $B^-$ 的 $r$。故

$$
(DD,RC,SS)=(2u,2v+w,w).
$$

由 `card_B_bal_grouped_fiber`，补回首列后两种标签的总数为

$$
2u\cdot4k+2v(4k-2)+2w(2k-1)=DD\cdot4k+RC(4k-2).
$$

这里使用 $2(2k-1)=4k-2$。进一步按新右图首列的末格细分，
`card_B_DD_alpha_bal_grouped_fiber` 和 `card_B_SS_alpha_bal_grouped_fiber`
给出归纳所需的另外两个等式。由总数减去这两类可恢复 $RC$。
这与 [Counting.lean](../../CombUnipotent/Counting.lean) 中
`countPBP_B` 的平衡分支一致。
