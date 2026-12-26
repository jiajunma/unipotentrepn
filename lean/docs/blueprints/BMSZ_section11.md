# Blueprint: [BMSZ] Section 11 — Combinatorial Associated Cycles

> 第 11 节的详细证明见带标签的蓝图。引理 11.3、11.5、11.6 和命题 11.7、11.8 已有新的 [Lean 证明及范围说明](../../blueprint/src/chapters/status.tex)。符号修正见[论文勘误](../../../papers/BMSZ_combinatorial_corrections.md)。

Source: [BMSZ] [JAMS](https://doi.org/10.1090/jams/1082), pages 74–87.

## Lean 形式化（总览）
- 核心：`CombUnipotent/MYD.lean`（ILS / AC.step / AC.fold / 早期 Section 11 引理）
- 子模块：`CombUnipotent/MYD/Prop11_5_AtomicDischarge.lean`, `CombUnipotent/MYD/SignatureDecomp.lean`, `CombUnipotent/MYD/Lemma11_1_b.lean`
- 索引：[INDEX.md](INDEX.md)

## Dependency Map: Paper → Lean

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
| Eq (9.31)-(9.32) theta lift | `ILS.thetaLift_{DC,CD,BM,MB}` | formalized |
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

## 后续结果

[证明状态与范围](../../blueprint/src/chapters/status.tex) 列出后续引理、
各型的输入条件、所引用的表示论定理及尚待补全的步骤。
