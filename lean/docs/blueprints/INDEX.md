# 组合证明索引

[带标签的蓝图](https://jiajunma.github.io/unipotentrepn/reader.html)将每条陈述链接到 Lean 声明。
[证明范围](../../blueprint/src/chapters/status.tex)列出尚需引用的结果。
两篇论文的页码和修正见[勘误](../../../papers/BMSZ_combinatorial_corrections.md)。

## 主定理和证明范围

| 位置 | 证明入口 |
|---|---|
| JAMS (2.2) 和 Theorem 2.1 | [十类群逐项输入](../../CombUnipotent/Theory/PaperRow.lean)、[同构类商集](../../CombUnipotent/Theory/PaperClasses.lean)、[有限性、计数与任意表示上的正定形式](../../CombUnipotent/Theory/PaperTheorem.lean) |
| JAMS §12.1 | [中心理想交与 Pfaffian](../../blueprint/src/chapters/central_ideals.tex)、[Proposition 12.1 的两个方向](../../blueprint/src/chapters/orthogonal_intertwiners.tex) |
| JAMS 第 90 页 | [普通酉群的 weakly fair 定理与逐图实现](../../blueprint/src/chapters/type_a_columns.tex)、[单一签名和余群](../../CombUnipotent/Theory/TypeAPacketLocal.lean) |
| JAMS §7–10 | [同一旗标上的波前诱导](../../blueprint/src/chapters/family_wavefront.tex)、[逐行退化主级数](../../CombUnipotent/Theory/FamilyNative.lean)、[逐次提升与积分估计](../../blueprint/src/chapters/induction_step.tex) |

以上主定理仍依赖[登记的经典结果](../../CombUnipotent/LocalAssumptions.lean)以及各行的模型与比较。
例如混合宇称还需要把实际诱导表示的特征标与墙上取值联系起来。

## 旧代码

[旧 Lean 代码核对表](lean_audit.md)分列旧版假设、证明缺口和现在使用的声明。
[原程序核对表](program_audit.md)分列单选择、双标签、指定签名、空输入和辅助检查的结论。
[原程序章](../../blueprint/src/chapters/original_programs.tex)给出对应的证明。
其中[签名表与列串](program_audit.md#从列串到签名表)、[新旧标记何时相同](program_audit.md#原标记与勘误后的标记)和[直接下降的正确范围](program_audit.md#直接调用下降时的条件)可按函数查阅。

## 实形式和幂零轨道

| 论文位置 | 证明入口 |
|---|---|
| Construction §§4.1–4.3 | [型与 Cartan 算子的分类](../../CombUnipotent/Orbit/FormClassification.lean)、[Hom 上的符号](../../CombUnipotent/Classical/HoweTrace.lean)、[矩映射](../../blueprint/src/chapters/moment.tex) |
| §9.1，(9.2)–(9.5) | [相容同态的存在性](../../CombUnipotent/Cayley/Realize.lean)、[紧群共轭唯一性](../../CombUnipotent/Cayley/Labels.lean)、[Kostant–Sekiguchi 对应](../../CombUnipotent/Cayley/Correspondence.lean) |
| (9.8)–(9.12) 和引理 9.2 | [分次轨道分类](../../CombUnipotent/Moment/Classification.lean)、[同一复轨道内的逐行比较](../../CombUnipotent/Cayley/Fixed.lean)、[几何下降](../../CombUnipotent/Moment/Extract.lean) |
| §9.6 和附录 A | [复轨道诱导](../../blueprint/src/chapters/complex_induction.tex)、[实轨道与重数](../../blueprint/src/chapters/real_induction.tex)、[开交条件与整数循环](../../CombUnipotent/Orbit/GeometricMap.lean) |
| §12.2 | [三盒检验与张量约定](../../../papers/BMSZ_unitary_12_5.md)、[给定表示论输入后的结论](../../CombUnipotent/Unitary/Construction.lean) |

在 (9.5) 中实侧代表为 $iE$。逐行公式取 $E$ 计算实侧的本原型，
取 $X$ 计算分次侧的核与像的商。对所有相容同态，这两组重数相等。
表示论中波前循环与弱关联循环的比较还要用 Schmid–Vilonen 定理。

## 计数

| 主题 | 证明与源码 |
|---|---|
| 定义 2.8、2.24 的逐层删除和每侧唯一性 | [原文绘色与 PBPSet 的等价](../../CombUnipotent/CountingProof/PaperPainting.lean) |
| 引理 2.7、(6.14)–(6.19) 与 A 型计数 | [弦的奇偶](../../CombUnipotent/CountingProof/StringParity.lean)、[秩与相关性](../../CombUnipotent/CountingProof/AConditionsRank.lean)、[合法输入与非零判据](../../CombUnipotent/CountingProof/AConditionsCount.lean) |
| 定义 8.5、引理 9.2 与命题 9.3 | [点图条件的必要性](../../CombUnipotent/CountingProof/RawCountExact.lean)、[逐签名误差](../../CombUnipotent/CountingProof/PaperOvercount.lean)、[由长度和标记恢复块](../../CombUnipotent/CountingProof/BlockSignsInduction.lean) |
| 任意选择的 M 型符号 | [两种首对与错读标签的纤维](../../CombUnipotent/CountingProof/SelectedTagPairs.lean) |
| 命题 8.2 的 D 型诱导子群 | [稳定子与重数](../../blueprint/src/chapters/branching.tex)、[独立的签名递推](../../CombUnipotent/CountingProof/SplitZero.lean) |
| 命题 8.1–8.2 的 Cartan 代表 | [矩阵计算](../../blueprint/src/chapters/matrix_orbits.tex)、[整根系及双陪集](../../blueprint/src/chapters/integral_cartans.tex)、[代表系假设的准确范围](../../CombUnipotent/Cartans/RepresentativeIff.lean) |
| 命题 10.2 与引理 10.3 | [任意选择集](../../blueprint/src/chapters/pair_shift.tex)、[C 型首列](lemma_10_3_C.md)、[M 型首列](lemma_10_3_M_shape_shifting.md) |
| 命题 10.8–10.10 的下降与恢复 | [任意选择下的像与原像](../../blueprint/src/chapters/selected_descent.tex)、[端点规则的完整行长判据](../../CombUnipotent/MYD/EndpointShapeTail.lean) |
| 命题 10.11 的逐系数修订 | [原始对判据](../../CombUnipotent/CountingProof/PrintedRecurrence.lean)、[平移唯一性](../../CombUnipotent/CountingProof/ShiftRigidity.lean)、[迭代公式](../../CombUnipotent/CountingProof/CMPrimitiveIteration.lean) |
| 命题 10.12 | [按签名和尾类分解下降像](../../CombUnipotent/CountingProof/CMPrimitive.lean) |
| 命题 10.11 的 B 型平衡步 | [双下降纤维](B_balanced_fiber_structure.md)、[按标签合并](balanced_double_descent_theorem.md) |
| 命题 10.11 的 D 型平衡步 | [单格交换](../swap_b0_cell_detailed.md)、[RC 纤维合并](../RC_aggregate_detailed.md)、[总数递推](../card_PBPSet_D_balanced_step_proof.md) |
| 各型计数与签名 | [基数](../../blueprint/src/chapters/counting.tex)、[签名系数](../../blueprint/src/chapters/signature_counts.tex)、[四元数情形](../../blueprint/src/chapters/quaternionic.tex) |

从实际逐格涂色查起，可依次阅读 [A 型盒函数](../../CombUnipotent/CountingProof/APaper.lean)、[坏部分](../../CombUnipotent/CountingProof/BadPaper.lean)、[星型](../../CombUnipotent/CountingProof/QuaternionicPaperInput.lean)、[六型与两种形状](../../CombUnipotent/CountingProof/PaperFamily.lean)和[两个计数入口](../../CombUnipotent/CountingProof/PaperCount.lean)。
[逐签名误差](../../CombUnipotent/CountingProof/PaperOvercount.lean)给出遗漏共同圆点的后果。
[复群 §2.9](../../CombUnipotent/CountingProof/APaperComplex.lean)按每个复轨道计数。

[有限性说明](../pitfalls_fintype.md)补充了 Lean 中按形状构造有限类型的方法。

## 伴随循环

[完整 AC 何时能恢复参数](ac_injectivity.md)给出好奇偶六型的行长充要条件、碰撞构造和固定签名判定。
[只比较特殊涂色的判据](ac_injectivity.md#只比较特殊涂色的固定签名判据)给出逐项解码和固定签名的[可执行核验](../../CombUnipotent/MYD/ChoiceReport.lean)。

- [统一标记图](../../CombUnipotent/MYD/StarMarkLabels.lean)、[逐签名判定](../../CombUnipotent/MYD/FixedACReport.lean)和[表示包所需的外部输入](../../CombUnipotent/MYD/ACUniformPacket.lean)
- [第 9 节的截断、增广、扭转与提升](../../blueprint/src/chapters/nonvanishing.tex)、[第 10 节的复合提升](../../blueprint/src/chapters/matching.tex)和[星型正缺陷修订](../../CombUnipotent/MYD/StarMarkErratum.lean)
- [首对选择方块](../../CombUnipotent/MYD/FirstPrimitiveSquare.lean)、[平衡提升](../../CombUnipotent/MYD/BalancedTheta.lean)和[(11.33) 的支撑与恢复](../../CombUnipotent/MYD/CMDescentTotalRecovery.lean)

[混合奇偶、扭转和强 AC](mixed_ac.md)给出普通型的碰撞族及紧剩余正交族的精确分界。

[第 11 节索引](BMSZ_section11.md)给出论文与 Lean 定义的对应关系。

- [固定实形式上的基数](../../CombUnipotent/MYD/FixedFormCount.lean)、[直接标记图计数](../../CombUnipotent/MYD/MarkedCountFull.lean)与[逐轨道计数](../../CombUnipotent/MYD/MarkedProductFibre.lean)
- [引理 11.10 的四行条件](../../CombUnipotent/MYD/TailRecovery.lean)、[恢复充要条件](../../CombUnipotent/MYD/SharpTailRecovery.lean)与[正负截断两族构造](../../CombUnipotent/MYD/RepeatedRows.lean)
- [递归算法](../../blueprint/src/chapters/algorithm.tex)与[引理 11.1 的首项及符号双射](lemma_11_1_proof.md)
- [完整尾列](../../blueprint/src/chapters/tail.tex)与[双下降恢复](../../blueprint/src/chapters/recovery.tex)
- [两步公式](../../blueprint/src/chapters/lemma_11_5.tex)与[非消失](../../blueprint/src/chapters/nonvanishing.tex)
- [引理 11.9 与交叉情形](../../blueprint/src/chapters/quasi.tex)和[单射及双射的条件](../../blueprint/src/chapters/main_bijection.tex)
