# Construction 第 11 节的组合证明

本文按 [JAMS 发表版](https://doi.org/10.1090/jams/1082)第 74–87 页排列。
[勘误](../../../papers/BMSZ_combinatorial_corrections.md)列出修订的公式和适用范围。
[旧代码核对表](lean_audit.md)说明如何区分通用引理和实际参数上的命题。
[六型 AC 单射定理及证明](ac_injectivity.md)给出全体有序签名上的充要条件，并区分单项性、固定签名及表示包上的结论。

## 定理与证明入口

在 B 型中合并两个标签，M 表示论文的 $\widetilde C$。以下先按好奇偶的对偶轨道叙述。

| 论文 | 结论与条件 | Lean 证明 |
|---|---|---|
| 引理 11.1 | BV 轨道至多一列，首对公式及带行列式位的双射 | [OrthogonalBase](../../CombUnipotent/MYD/OrthogonalBase.lean) |
| 引理 11.2 | $C^*$ 的首对到非负偶数对的双射 | [QuaternionicBase](../../CombUnipotent/CountingProof/QuaternionicBase.lean) |
| 引理 11.3、命题 11.4 | 原分拆上的完整尾列，双下降的像、逆映射和签名 | [AlgorithmTail](../../CombUnipotent/MYD/AlgorithmTail.lean)、[BDImage](../../CombUnipotent/MYD/BDImage.lean)、[BDInverse](../../CombUnipotent/MYD/BDInverse.lean) |
| 引理 11.5、11.6，命题 11.7 | 两条整数循环公式及三条首对公式。分裂两支支撑不交且系数为一 | [IntegralBranches](../../CombUnipotent/MYD/IntegralBranches.lean) |
| 命题 11.8 | 无重、非零及两种截断的非消失条件 | [OrthogonalTests](../../CombUnipotent/MYD/OrthogonalTests.lean)、[CycleWidth](../../CombUnipotent/MYD/CycleWidth.lean) |
| 引理 11.9、11.10 | 异号扭转的障碍，尾签名的精确恢复判据 | [Crossing](../../CombUnipotent/MYD/Crossing.lean)、[SharpTailRecovery](../../CombUnipotent/MYD/SharpTailRecovery.lean) |
| 引理 11.11、命题 11.12 | 一般 B、非空 D 上恢复行列式位和涂色的 $\varepsilon$ | [Determinant](../../CombUnipotent/MYD/Determinant.lean) |
| 引理 11.13、11.14，命题 11.15 | 准区别的正交输入，构造并反演实际映射 | [BDQuasiInjection](../../CombUnipotent/MYD/BDQuasiInjection.lean)、[BDQuasiImage](../../CombUnipotent/MYD/BDQuasiImage.lean) |
| 命题 11.16 | C、M 的下降像和唯一原像。空 M 恰好降到空 B⁺ | [CMImage](../../CombUnipotent/MYD/CMImage.lean)、[CMDescentTotal](../../CombUnipotent/MYD/CMDescentTotal.lean) |
| (11.24)–(11.29) | 首对为原始对时，跨签名的标记图双射、交换方块与整数系数恢复 | [FirstPrimitiveSquare](../../CombUnipotent/MYD/FirstPrimitiveSquare.lean) |
| (11.30)–(11.33) | 平衡时两支的支撑互斥，第二个签名出现当且仅当下降尾字为 d | [BalancedTheta](../../CombUnipotent/MYD/BalancedTheta.lean)、[CMDescentTotalRecovery](../../CombUnipotent/MYD/CMDescentTotalRecovery.lean) |
| 命题 11.17 | 一般 C、M 的非零性与签名恢复，准区别时的双射 | [CycleNonzero](../../CombUnipotent/MYD/CycleNonzero.lean)、[DescentSignature](../../CombUnipotent/MYD/DescentSignature.lean)、[CMQuasi](../../CombUnipotent/MYD/CMQuasi.lean) |
| 命题 11.18–11.19 | 四元数型的实际形状、全体选择和下降签名 | [QuaternionicExtended](../../CombUnipotent/CountingProof/QuaternionicExtended.lean)、[QuaternionicDescent](../../CombUnipotent/CountingProof/QuaternionicDescent.lean) |
| 命题 11.20–11.21，引理 11.22 | 四元数型的单下降、双下降和逐行递归 | [Quaternionic](../../CombUnipotent/CountingProof/Quaternionic.lean)、[QuaternionicCycle](../../CombUnipotent/CountingProof/QuaternionicCycle.lean) |
| 推回命题 4.10–4.13 | 固定实形式上的标记图和签名纤维，几何识别另列 | [FixedForm](../../CombUnipotent/MYD/FixedForm.lean)、[FixedFormCount](../../CombUnipotent/MYD/FixedFormCount.lean)、[QuaternionicExtended](../../CombUnipotent/CountingProof/QuaternionicExtended.lean) |

## 定义对应表

| Paper | Lean declaration | Status |
|-------|-----------------|--------|
| Def 9.3 (MYD) | `ILS = List (Z x Z)` | formalized |
| Eq (9.11) Sign | `ILS.sign` | formalized |
| §9.5 p. 66, swapped auxiliary signature | `ILS.firstColSign` | formalized |
| Eq (9.17) sign twist | `ILS.twistBD` | formalized |
| Eq (9.18) involution T | `ILS.charTwistCM` | formalized |
| Eq (9.19) T^2=id | `charTwistCM_involutive` | proved |
| Eq (9.20) augment | `ILS.augment` | formalized |
| Eqs (9.21)–(9.22) truncate | `ILS.truncate` | formalized |
| (9.26)–(9.29) 截断 | [有类型的截断与忘标记](../../blueprint/src/chapters/nonvanishing.tex) | 有符号的截断在 B、D 上只有零截量能在所有标记下下降 |
| (9.31) 缺陷 | [TypedThetaTarget](../../CombUnipotent/MYD/TypedThetaTarget.lean)、[StarMarkErratum](../../CombUnipotent/MYD/StarMarkErratum.lean) | 增广用 $(\delta,\delta)$，好提升的 $\delta=0$ |
| (9.32) 指数 | `ILS.thetaLift_{DC,CD,BM,MB}` | $B\to M$ 取 $(p'-q'+1)/2$，含分裂两支 |
| §9.5 单步系数 | [ThetaCoeff](../../CombUnipotent/MYD/ThetaCoeff.lean) | 固定源签名的偏逆及核，独立于递归标签的单射判据 |
| Eq (11.2) AC recursion | `AC.step`, `AC.fold` | formalized |
| Eq (3.3) signature | `PBP.signature` | formalized |
| Eq (3.6) epsilon | `PBP.epsilon` | formalized |
| §11.2 完整尾列 | `PBP.paperTailSymbols`, `PBP.paperTailSymbol` | formalized |
| tailContrib | `DRCSymbol.tailContrib` | formalized |
| §11.2 尾列签名 | `PBP.paperTailSignature` | formalized |
| gamma_tau | `PBP.paperGammaTau` | formalized |
| Sign preservations | `charTwistCM_sign`, `twistBD_sign`, ... | proved |
| theta lift sign (std) | `thetaLift_{CD,DC,MB,BM}_sign{,_std}` | proved |
| theta lift sign (split) | `thetaLift_{DC,BM}_sign_split` | proved |
| AC base sign | `AC.base_sign` | proved |
| AC step sign (all 5 types) | `AC.step_sign_{D,Bplus,Bminus,C,M}` | proved |

---

## 引理 11.3 和命题 11.4

先取 [完整尾列](../../blueprint/src/chapters/tail.tex)。B 型多一格，D 型用
区间条件决定是否改色。匹配的点不会出现在尾列中。末格是按层排序后的最大元，
因此 ε = 0 等价于末格为 d，p_t = 0 等价于末格为 s。
每格对 q_t 的贡献非负，只有 r 的贡献为零，所以 q_t = 0 等价于整列均为 r。
这就是 JAMS 第 77 页引理 11.3 的陈述。例子 [s,r] 的末格为 r，但 q_t = 2。

[双下降与恢复](../../blueprint/src/chapters/recovery.tex) 对应
`DualPart.prop_11_4` 和 `DualPart.prop_11_4_coordinates`。

## 引理 11.5–11.6 和命题 11.7–11.8

两步的共同指数为 (p_t − q_t)/2。见 [公式与符号](../../blueprint/src/chapters/lemma_11_5.tex)。
第一步有多个分支时，下一步逐项作用。分裂两支若同时非空，第一项的绝对值不同。
具体的 [扩展参数证明](../../blueprint/src/chapters/nonvanishing.tex) 使用
`DualPart.lemma_11_5_a`、`DualPart.lemma_11_5_b`、`DualPart.prop_11_7_split`
和 `DualPart.prop_11_8`，并单独处理不足两步的输入。

## 引理 11.9–11.10 的修订

若 $r_2=r_3>0$，双下降后使用引理 11.9 需要 $r_3>r_5$。
在原有截断比较前提下，即使不加行长假设，尾签名相等也恰好等价于两条尾列对 $c$ 的出现与否一致。
[例外模式的证明](../../blueprint/src/chapters/quasi.tex)同时处理正、负两种截断，
给出每种情形在 B、D 两型上的整族构造。引理 11.13 已经有准区别假设，不受这个修订影响。
