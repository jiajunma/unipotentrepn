# 原程序计算的对象和适用范围

[蓝图原程序章](../../blueprint/src/chapters/original_programs.tex)将历史 Python 分支的数学含义与两篇论文逐项对照。以下均假定输入为相应类型的好奇偶分拆，行长为正、弱递减，允许该类型的空分拆。所有行号从 1 开始。程序的 primitive pair **索引**从 0 开始。

## 先看 8 与 9

设对偶轨道为 $1^{2n}$，目标是 $\mathrm{SO}(n,n)$，$n>0$。此时没有 primitive pair。将 [`countD`](../../../combunipotent/recursive.py#L56) 的三个输出记作 $(A,B,C)$，取 $u=pq$。加入两行 1 时，原程序的更新为

$$
(A,B,C)\longmapsto (uA,\ (p^2+u)A+uB,\ q^2(A+B)).
$$

从 $(1,0,0)$ 开始，归纳得

$$
A=u^n,\qquad B=n(p^2+u)u^{n-1},\qquad
C=nq^2u^{n-1}+(n-1)u^n.
$$

相加得 $n(p+q)^2(pq)^{n-1}$。三个分量在 $p^nq^n$ 的系数分别为 $1,n,n-1$，所以固定分裂签名的计数为 **$2n$**。此前 $n=4$ 的分歧中，程序给出的 8 正确。把 $p,q$ 都置为 1 会加总所有签名，得到 $4n$。

[原递推的恒等式](../../CombUnipotent/CountingProof/LegacyOrdinary.lean)、
[按签名分布](../../CombUnipotent/CountingProof/SplitZero.lean)和
[直接 Cartan 计算](../../CombUnipotent/Specht/CartanMultiplicityD.lean)一致。
$2n+1$ 出自 Counting 第 53 页**命题 8.2** 的 D 型诱导项。诱导子群的 $W'_c$ 应为 $W_c$，最后才限制到 $W'_n$。详见[组合勘误](../../../papers/BMSZ_combinatorial_corrections.md)。

## 每个函数返回什么

记 $P$ 为所有 primitive pair，$e=\mathbf 1_{(1,2)\in P}$。$a_z$ 是任取一个合法选择后，签名 $z$ 上的涂色数。B 型的 $a_z$ 同时计两个标签。命题 10.2 说明 $a_z$ 与该选择无关。对普通四型，Counting 定理 2.27 组合侧的完整值为 $2^{\# P}a_z$。

| 入口 | 原返回值 | 读法或需补的因子 |
|---|---|---|
| [`standalone.countPBP`](../../../standalone.py#L2067) | 一个选择下所有签名的和，B 型固定一个标签 | B 型在第 2094 行除以 2。两标签等势并不表示它们在每个签名下等势 |
| [`countD`](../../../combunipotent/recursive.py#L56)、[`countB`](../../../combunipotent/recursive.py#L138) | 三个尾类的签名多项式。相加后 $[p^i q^j]$ 为 $a_{(i,j)}$ | 取出指定系数再乘 $2^{\# P}$。B 型已含双标签 |
| [`countC`](../../../combunipotent/recursive.py#L114)、[`countM`](../../../combunipotent/recursive.py#L200) | 唯一平衡签名上的 $2^e a_z$ | 尚需乘 $2^{\# P-e}$。已计入首对的选择 |
| [`countCS`](../../../combunipotent/recursive.py#L237) | 全部有贡献参数的签名多项式 | 取指定系数。非 quasi-distinguished 分拆的零多项式与断言失败要分开 |
| [`countDS`](../../../combunipotent/recursive.py#L224) | 合法非空分拆的平衡签名总数 | 无额外乘数。空分拆的正确值为 1，程序会在第 243 行断言失败 |

[`countunip`](../../../combunipotent/recursive.py#L269) 对 B、D 调用 [`evalsignature`](../../../combunipotent/recursive.py#L48) 把三项相加，保留变量。C、M、CS、DS 直接分派到对应函数。[`drc.dpart2drc`](../../../combunipotent/drc.py#L1095) 会打印这个结果和枚举列表长度，两处打印没有断言两者相等。B 型的 [`gp_form_B`](../../../combunipotent/drc.py#L907) 还为每幅图取第一坐标为偶的唯一标签。

设 $P'$ 在 B、D 取 $P$，在 C、M 取 $P$ 去掉 $(1,2)$。直接把普通型的原返回值（B、D 取系数）当作完整计数，**恰在签名有贡献且 $P'$ 非空时偏小**。C、M 的返回值恒正，故它直接等于总数当且仅当第 3、5、7……行都没有开始新的 primitive pair。另一个问题是它何时等于单选择计数，这恰好要求首对不可选。

B、D 的两分支都用移位 $(pq)^{r_2-1}$。D 仅有两行时，程序用 $r_3=-1$，因而进入严格分支。末行与补零的差是奇数，不构成 primitive pair。内层返回 $(1,0,0)$，两条更新恰给出同一三元组。这一处注释不准确，结果正确。

证明见[单选择计数](../../CombUnipotent/CountingProof/Standalone.lean)、
[原多项式的逐类等式](../../CombUnipotent/CountingProof/LegacySignature.lean)、
[首对因子](../../CombUnipotent/CountingProof/LegacyFirstChoice.lean)、
[指定签名的充要条件](../../CombUnipotent/CountingProof/LegacyOrdinary.lean)和
[四元数两型的系数及空图边界](../../CombUnipotent/CountingProof/LegacyStarCounts.lean)。

## 从列串到签名表

两个文件里都有名为 `dpart2drc` 的函数，入口决定了会枚举哪些选择。以下涉及包内的列串时，均先以 `reg_drc` 去掉空词。包的原始返回列表中可能保留空词。

| 函数 | 对应的对象和证明 |
|---|---|
| [`standalone.dpart2drc`](../../../standalone.py#L665) | 普通四型的特殊形状。除空 D 外，[直接读列高](../../CombUnipotent/CountingProof/LegacySpecial.lean)等于字典中的空选择，生成的[列串及次序](../../CombUnipotent/CountingProof/LegacySpecialOutput.lean)完全相同。每个选择的列表均无重复且长度为 `countPBP`，包括空 D 的字典条目 |
| [`compute_all_pbp`](../../../standalone.py#L3545) | 对特殊形状增加标签、签名和 $\varepsilon_\tau$。[直接按列串计算](../../CombUnipotent/CountingProof/LegacyAttributes.lean)在任一侧为空时也适用。[返回记录](../../CombUnipotent/CountingProof/LegacyRecords.lean)无重复，类型参数为 B 时长度是 `countPBP` 的两倍，C、D、M 为一倍。空 D 受直接入口的越界影响。B 的 `report=True` 只打印最后的 B⁻ 属性，返回列表仍含两种标签 |
| [`build_pbp_bijection`](../../../standalone.py#L1287) | 固定标签，遍历所有选择。在选定形状上的图与特殊形状上的图加选择集之间建立[保持选择和有序签名的双射](../../CombUnipotent/CountingProof/LegacyDictionary.lean)。[列串字典](../../CombUnipotent/CountingProof/LegacyDictionaryList.lean)的键、值各自无重复。查询失败恰好等价于输入列串不在源列表 |
| [`combunipotent.drc.dpart2drc`](../../../combunipotent/drc.py#L1052) | 六型的[完整签名表](../../CombUnipotent/CountingProof/LegacyReport.lean)。在指定签名对应的列上，对所有选择求和，得到该实形式的完整计数。空 $D^*$ 的列和仍为 1，但 `report=True` 会调用计数函数并触发断言 |

B 型若 $i$ 为偶数则直接查 $(i,j)$，若 $i$ 为奇数则查 $(j,i)$。这来自[两标签对换](../../CombUnipotent/CountingProof/LegacyTagSwap.lean)给出的双射，两个标签合计的系数关于 $p,q$ 对称。查表后无须再次乘 2。其余五型按原有序签名查表。

## 原程序的三个核验入口

以下 $a$ 表示 `countPBP`，$m$ 表示原始对总数。对每个普通型标签，$a>0$。
[两种枚举的集合比较](../../CombUnipotent/CountingProof/LegacyComparison.lean)以去除空词后的列串为键，B 型的外标签另计。

| 函数 | 在合法普通型输入上的结论 |
|---|---|
| [`run_tests`](../../../standalone.py#L3699) 中的一次比较 | 直接入口枚举空选择，包入口枚举全部选择。前者多出的图为零，缺少的图恰有 $a(2^m-1)$ 个，恰是所有非空选择的图。直接入口成功时，两集合相等当且仅当 $m=0$ |
| [`verify_pbp_bijection`](../../../standalone.py#L1405) | 各选择列表等长、总长度为 $a2^m$、字典键数等于总长度。无回调和使用包内全枚举回调时均通过。改用 `standalone.dpart2drc` 作回调时，字典一侧多出 $a(2^m-1)$ 张图 |
| [`verify_descent`](../../../standalone.py#L3567) | [逐条严格合法性和计数](../../CombUnipotent/MYD/LegacyDescentCheck.lean)证明，B 的返回值是 $(2a,0)$，C、M 和非空 D 是 $(a,0)$。空 M 降到空 B⁺，空 B 的两个标签均降到空 M |

空 D 调用直接读形函数会在进入核验循环之前失败。只走字典和包内枚举时仍有唯一空图。两种枚举的比较失败不能推出递推计数出错。

[原有的 27 组输入](../../../standalone.py#L3684)已按原次序写进
[LegacyExamples](../../CombUnipotent/CountingProof/LegacyExamples.lean)。
Lean 证明这些输入全部合法。按原测试的两个入口比较，有 11 组相同，16 组不同。
这 16 组恰好是可以选择至少一个原始对的输入。改用包内全枚举与字典核对，
则 27 组全都满足核验条件。这里比较的是上述分支的数学结果，未运行原脚本。

## 原标记与勘误后的标记

[`compute_AC`](../../../standalone.py#L1785) 的输入为特殊形状上的合法涂色和单独的选择集。它用未传 `wp` 的形状下降，同时递推选择集。[逐层比较](../../CombUnipotent/MYD/LegacyAC.lean)给出旧指数与原标记公式的关系。对每个完整输出施行一次[标记变换](../../CombUnipotent/MYD/CycleTransport.lean) $R_\gamma$ 即得到勘误后的列表，保持次序、系数和底层带符号图。这个变换可逆，所以同型的两个参数的循环是否相等也保持不变。

固定合法输入，旧、新**完整标记循环本身**相等的充要条件如下。行长末尾补零，条件须对所有 $j\ge 0$ 成立。

| 型 | 原列表可以直接沿用的条件 |
|---|---|
| $B^+,B^-$ | $r_{8j+2}=r_{8j+7}$ |
| $M$ | $r_{8j+1}=r_{8j+6}$ |
| $C,D$ | 无附加条件 |

满足条件时连列表次序也相同。条件失败时，旧、新的标记支集不交，去掉标记后仍相同。见[逐行判据](../../CombUnipotent/MYD/LegacyCycleEquality.lean)。

[单次调用](../../CombUnipotent/MYD/LegacyILS.lean)允许空缓存或正确缓存，即已有条目对每个有效键都存有原标记答案。[批量调用](../../CombUnipotent/MYD/LegacyBatch.lean)允许重复请求和不同类型、分拆共用缓存。重新执行同一批请求时返回相同列表，最终缓存不再改变。按字典输出的次序调用时，校正每个列表后得到全部扩展参数的答案，至多相差外层次序。

## 直接调用下降时的条件

以下涉及 [`descent`](../../../standalone.py#L832) 和 Counting 的选形下降，假定普通型的非空好奇偶分拆、合法选择 $w$ 和该形状上的合法涂色。下标 0 在 B、D 表示第 2、3 行，在 C、M 表示第 1、2 行。表中的相等同时要求两侧列串和输出标签都相等。

| 型 | 省略 `wp` | 显式传入 `wp=w` |
|---|---|---|
| B、D | 总是正确 | 原函数读下标 1。偏差恰为下面列出的情形。改读 0 后总是正确 |
| C、M | 恰在 $0\notin w$ 时正确 | 同左。函数不读取此参数 |

B⁺ 记 $a=c_1(P)$。当且仅当 $0\notin w$、$1\in w$、$a>0$ 且 $Q(a,1)\in\{r,d\}$ 时发生偏差。B⁻ 总是正确。见 [B 型判据](../../CombUnipotent/MYD/LegacySelectionB.lean)与[无限族的构造](../../CombUnipotent/MYD/LegacySelectionBFamily.lean)。

D 记 $m=c_2(P)$、$b=c_1(Q)$。偏差[恰分两种情形](../../CombUnipotent/MYD/LegacySelectionD.lean)。

- $0\notin w$、$1\in w$、$m=b+1$、$P(m,2)=c$，且所有 $m\le i\le c_1(P)$ 均有 $P(i,1)\in\{r,d\}$。
- $0\in w$、$1\notin w$ 且 $P(m-1,1)\in\{r,c\}$。

[列串修改](../../CombUnipotent/MYD/LegacyOrthogonalWords.lean)和[完整返回值](../../CombUnipotent/MYD/LegacyOrthogonalOutput.lean)的证明包括末尾的纠正和空列过滤。B、D 的这个下标问题只涉及显式传参。

C、M 的首对选中时，直接下降令 C 的左首列或 M 的右首列恰好多出 $(r_1-r_2)/2$ 格。`build_pbp_bijection` 先做逆移形，再调用朴素下降，因此所有选择都正确。见 [C、M 的形状与输出](../../CombUnipotent/MYD/LegacySelectionCM.lean)。

## 其他辅助函数

| 位置 | 判定和影响 |
|---|---|
| [`compute_tail_symbol`](../../../standalone.py#L1979) | 对长尾直接读原首列底格，和论文的有序尾多重集可能不同。B⁺ 可把 `c` 读成 `s` 或 `r`，前者改变 SS、RC 分类。D 可把 `c` 读成 `r`，同属 RC。B⁻ 正确。[`build_pbp_bijection`](../../../standalone.py#L1374) 只用“是否为 `d`”，该位始终正确。[B 型证明](../../CombUnipotent/CountingProof/LegacyTail.lean)、[D 型证明](../../CombUnipotent/CountingProof/LegacyTailD.lean)、[一般族](../../CombUnipotent/CountingProof/LegacyTailFamilies.lean) |
| [`verify_drc`](../../../standalone.py#L355) | 对合法 Young 形状，会误收列内次序颠倒的输入。原检查加上两侧各列相邻字母自上而下满足 $\bullet\le s\le r\le c\le d$ 就与论文等价。会影响用它验证的结果。[充要条件](../../CombUnipotent/CountingProof/LegacyVerify.lean)、[五个普通标签的误收族](../../CombUnipotent/CountingProof/LegacyVerifyFamilies.lean) |
| [`dpart_to_bipartition`](../../../standalone.py#L162) | 空 D 直接读 `rows[0]` 越界，影响该文件中的 `dpart2drc`、`compute_all_pbp` 等。普通 D 的 `countPBP` 和 `compute_AC` 另有正确空图基例 |
| [`drc.dpart2drc` 的显示选项](../../../combunipotent/drc.py#L1107) | `printdig=True` 且有图时，C、M 的两个整数占位符只收到一个整数。默认不开启此项 |

上述前两项不在 `countPBP`、`compute_AC` 的调用路径上。这两个函数也不向下降传入显式选择。原程序保留不动。Lean 检查数学分支、列串及顺序调用的缓存语义。行号、调用关系、越界方式和格式化问题另由源码核对。证明没有覆盖 Python 解释器、具体字典及多项式库的实现或并发读写。
