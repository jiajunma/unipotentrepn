# 原 Lean 代码的组合证明核对表

旧版取 2026 年 4 月 18 日的 [17ad4b6](https://github.com/jiajunma/unipotentrepn/commit/17ad4b61f9b65a31ffb8ea6f0dbc3bb76eeb9d94)，复查版取中间提交 [4c2b8df](https://github.com/jiajunma/unipotentrepn/commit/4c2b8dfc497aaca7d346c19472856441ac71dee4)。
表中链接按提交固定旧版行号，最后一列指向本仓库可直接复核的证明。
应区分数学定义错误、定理假设过强、遗漏的比较以及过期的注释。

| 位置 | 实际问题 | 现行证明与适用范围 |
|---|---|---|
| [旧版 ShapeShiftC 第 319 行](https://github.com/jiajunma/unipotentrepn/blob/17ad4b61f9b65a31ffb8ea6f0dbc3bb76eeb9d94/lean/CombUnipotent/CountingProof/ShapeShiftC.lean#L319-L325) | 等式两边都取同一组形状，恒等双射只能给出 $\lvert A\rvert=\lvert A\rvert$，没有比较原始对选择前后的两个集合 | [ShapeShiftCFull](../../CombUnipotent/CountingProof/ShapeShiftCFull.lean) 用四个形状的关系构造双向映射，逐格证明逆性 |
| [旧版 MYD 第 5371 行](https://github.com/jiajunma/unipotentrepn/blob/17ad4b61f9b65a31ffb8ea6f0dbc3bb76eeb9d94/lean/CombUnipotent/MYD.lean#L5369-L5380) | 名为 complete 的引理把一个已有的等价及待证映射的单射性放进了假设。有限集推论本身正确，命题 11.15 仍需为具体映射证明这些条件 | [单射](../../CombUnipotent/MYD/BDQuasiInjection.lean)与[构造原像](../../CombUnipotent/MYD/BDQuasiImage.lean)证明准区别情形的实际双射 |
| [旧版 MYD 第 4387 行](https://github.com/jiajunma/unipotentrepn/blob/17ad4b61f9b65a31ffb8ea6f0dbc3bb76eeb9d94/lean/CombUnipotent/MYD.lean#L4387-L4402) | 带 closed 的引理要求源签名、首列签名统一，要求提升在标准分支，并假定了部分尾签名等式 | [两步公式](../../CombUnipotent/MYD/IntegralBranches.lean)处理严格、等行及零深度分支。[非消失](../../CombUnipotent/MYD/OrthogonalTests.lean)从合法参数归纳 |
| [旧版 MYD 第 197 行](https://github.com/jiajunma/unipotentrepn/blob/17ad4b61f9b65a31ffb8ea6f0dbc3bb76eeb9d94/lean/CombUnipotent/MYD.lean#L193-L201) | B 到 M 的扭转指数用 $(p-q-1)/2$，按修订后的约定应为 $(p-q+1)/2$。相差一次对合可以改变标记 | [提升定义](../../CombUnipotent/MYD.lean)采用修订后的指数。[换标](../../CombUnipotent/MYD/CycleTransport.lean)说明旧实现与新约定的关系 |
| [复查版 Lemma11_1_b](https://github.com/jiajunma/unipotentrepn/blob/4c2b8dfc497aaca7d346c19472856441ac71dee4/lean/CombUnipotent/MYD/Lemma11_1_b.lean#L126-L182) | 把 $r_1(\mathcal O)=1$ 和 $r_1(\check{\mathcal O})=1$ 混用。全一对偶分拆 $(1^{2m+2})$ 确有相同的基数，但 $m>0$ 时所有实际首对均落在所需集合之外 | [OrthogonalBase](../../CombUnipotent/MYD/OrthogonalBase.lean)从 BV 列证明轨道条件，直接证明首对双射。D 型非空基例是 $(2m+1,1)$ |
| [旧版 Counting 第 22 行](https://github.com/jiajunma/unipotentrepn/blob/17ad4b61f9b65a31ffb8ea6f0dbc3bb76eeb9d94/lean/CombUnipotent/Counting.lean#L22-L33) | 只在 $(p,q)=(1,1)$ 取值。共同指数任意平移都不改变总数，无法据此判断各实形式的计数 | [逐系数恒等式](../../CombUnipotent/CountingProof/PrintedRecurrence.lean)、[单步唯一性](../../CombUnipotent/CountingProof/ShiftRigidity.lean)与[多步判据](../../CombUnipotent/CountingProof/CMPrimitiveIteration.lean) |
| [复查版 SelectedRecurrence 第 64 行](https://github.com/jiajunma/unipotentrepn/blob/4c2b8dfc497aaca7d346c19472856441ac71dee4/lean/CombUnipotent/CountingProof/SelectedRecurrence.lean#L64-L72) | 用 $r_2>r_3$ 判分支。D 型仅两行时与原始对测试不同，所幸两种公式的值相同 | [PrintedRecurrence](../../CombUnipotent/CountingProof/PrintedRecurrence.lean)证明此时内层为 $(1,0,0)$ 并给出原判据版本 |
| [复查版 OrthogonalSplit](https://github.com/jiajunma/unipotentrepn/blob/4c2b8dfc497aaca7d346c19472856441ac71dee4/lean/CombUnipotent/Specht/OrthogonalSplit.lean#L53-L79) | 两个诱导式之差已对一般正秩证明，直接和涂色计数程序比较的推论仅限秩四 | [SplitZero](../../CombUnipotent/CountingProof/SplitZero.lean)证明正秩 $n$ 的涂色多项式为 $n(pq)^{n-1}(p+q)^2$，分裂签名的系数为 $2n$ |
| [复查版 CorrespondenceB](https://github.com/jiajunma/unipotentrepn/blob/4c2b8dfc497aaca7d346c19472856441ac71dee4/lean/CombUnipotent/CountingProof/CorrespondenceB.lean#L3241-L3249) | 旧进度说明称平衡分支仍有公理，实际已有证明。部分旧声明文档中仍保留历史用语 | [三类纤维](../../CombUnipotent/CountingProof/CorrespondenceB.lean)与[签名分布](../../CombUnipotent/CountingProof/SelectedB.lean)可据 Lean 实际依赖核对 |

**旧注释的编号和条带方向。** `Basic`、`PBP` 和 `LayerCuts` 里有些历史说明把涂色定义写成了 2.25。可直接核对的条文是 Counting 定义 2.8 与 2.24。$s,r$ 各自每行至多一次，故为竖条。$c,d$ 各自每列至多一次，故为横条。[PaperPainting](../../CombUnipotent/CountingProof/PaperPainting.lean)证明四次删除与层次单调等价，并给出固定形状上的双射。该证明也说明为什么在普通型允许的颜色表下，跨两图检查行唯一性与逐图检查相同。

## 读者如何核对

1. 查[勘误](../../../papers/BMSZ_combinatorial_corrections.md)确定使用的论文版本和符号约定。
2. 查[第 11 节索引](BMSZ_section11.md)或[计数索引](INDEX.md)找到实际映射。先看声明的前提和结论，再看证明依赖。一般的有限集引理、带假设的局部公式和完整的参数分类各有不同用途。
3. 在 [Lean 源码](../../CombUnipotent.lean)的导入环境中对具体声明执行 `#print axioms`。只依赖标准公理可排除占位证明，数学陈述是否准确仍需对照前两步。
