# 从涂色双分拆计算标记杨图与组合循环

本文采用 [Construction 发表版](https://doi.org/10.1090/jams/1082) §§3、9、11 的记号，结合 [Counting v4](../papers/BMSZ_counting_reduction_v4.pdf) §10 与[组合勘误](../papers/BMSZ_combinatorial_corrections.md)。记 $M=\widetilde C$。下文区分原程序返回的列表、修订后的标记循环和忘标记后的带符号循环。

## 输入和下降链

给定好奇偶对偶轨道 $\check{\mathcal O}$，用从大到小排列的正行长 $r_i$ 表示分拆，超出长度时取 $r_i=0$。Construction 的扩展参数 $\boldsymbol\tau=(\tau,\wp)$ 中，$\tau$ 始终画在空选择对应的特殊形状上，$\wp$ 独立取遍原始对集合的所有子集。Counting 的形状则随选择改变。见 [DualPart.extended 与 DualPart.family](../lean/CombUnipotent/MYD/Algorithm.lean#L69-L106)。

程序用从零开始的索引集 $w$ 表示 $\wp$，行号从一开始。每一步用当前选择决定扭转，递归调用按 (3.15) 更新选择。

| 当前类型 | 索引 $j$ 对应的行 | 下降类型 | 新索引集 |
|---|---|---|---|
| $B^\pm$ | $(2j+2,2j+3)$ | $M$ | $w$ |
| $D$ | $(2j+2,2j+3)$ | $C$ | $w$ |
| $C$ | $(2j+1,2j+2)$ | $D$ | $\{j-1\mid j\in w,\ j>0\}$ |
| $M$ | $(2j+1,2j+2)$ | $B^\pm$ | 同上 |

特殊形状上，$M$ 的左图首列含 $c$ 时下降到 $B^-$，否则到 $B^+$。$D$ 型例外改色的一项条件是 $P(i,1)\in\{r,d\}$ 对整个区间 $c_2(\iota)\le i\le c_1(\iota)$ 成立。见[下降与选择索引证明](../lean/CombUnipotent/MYD/LegacyAC.lean#L34-L101)。

## 标记、签名和首列

[标记杨图](../lean/CombUnipotent/MYD/MarkedSpan.lean#L13-L23) $E(i)=(p_i,q_i)$ 是正整数上的有限支撑整数对函数。程序列表下标为 $i-1$。忘标记后得到带符号图 $S(i)=(u_i,v_i)=(|p_i|,|q_i|)$，长度 $i$ 的行有 $u_i+v_i$ 条。列表尾部补零不改变行函数。形状给定时可[规范化列表长度](../lean/CombUnipotent/MYD/StarMarkNormalize.lean#L10-L33)。

| 类型 | 奇数行长 | 偶数行长 |
|---|---|---|
| $B,D$ | 任意整数对 | $p_i=q_i\in\mathbb N$ |
| $C,M$ | $p_i=q_i\in\mathbb N$ | 任意整数对 |
| $C^*$ | 两坐标均为非负偶数 | $p_i=q_i\in\mathbb N$ |
| $D^*$ | $p_i=q_i\in\mathbb N$ | 两坐标均为非负偶数 |

四元数型的合法标记唯一，见[忘标记及其逆](../lean/CombUnipotent/MYD/StarMarkEquiv.lean)。按 (9.11)，令 $h_i=\lfloor i/2\rfloor$、$e_i=i\bmod2$，则

$$
\operatorname{Sign}(E)=
\sum_{i\ge1}\bigl(h_i(u_i+v_i)+e_i u_i,\quad
h_i(u_i+v_i)+e_i v_i\bigr).
$$

对源图 $E'$，以 $(u_i,v_i)$ 记它忘标记后的坐标，程序的首列签名为

$$
(\alpha,\beta)=\sum_{i\text{ 奇}}(u_i,v_i)+\sum_{i\text{ 偶}}(v_i,u_i).
$$

Construction 第 66 页的辅助签名 $\vphantom{S}^{l}\operatorname{Sign}$ 等于 $(\beta,\alpha)$。见 [ILS.sign 和 ILS.firstColSign](../lean/CombUnipotent/MYD.lean#L42-L76)。

带符号图的朴素下降为 $N(S)(i)=S(i+1)$。按引理 9.2，给定下降类型允许的签名 $(p',q')$，置 $z=(p',q')-\operatorname{Sign}(N(S))$。若两坐标非负，下降图首项为 $S(2)+z$，其余项为 $S(i+1)$。见 [SYD.descend_spec](../lean/CombUnipotent/Orbit/Signed.lean#L281-L304)。

## 四种操作

1. **符号扭转 (9.17)**。令 $a=(-1)^{\epsilon^+}$、$b=(-1)^{\epsilon^-}$。在 $B,D$ 型的 $i=2k+1$ 处将两坐标变为 $(a^{k+1}b^kp_i,b^{k+1}a^kq_i)$，偶数行长保持不变。
2. **对合 $T$ (9.18)–(9.19)**。在 $C,M$ 中同时变号所有 $i\equiv2\pmod4$ 的坐标，故 $T^2=1$。
3. **增广 $A_z$ (9.20)、(9.25)**。插入首项 $z$，原各项行长增加一。新增首项须为符合目标型限制的非负整数对，否则给出零循环。
4. **截断 $\Lambda_z$ (9.21)–(9.26)**。对该型允许的下标 $z$，从 $E(1)$ 减去 $z$，保持后续项。$z$ 的每个坐标须落在零与相应带标记坐标之间，含端点，否则给出零循环。

四种操作均作整数线性延拓。空图基向量与零循环不同。$B,D$ 型非零截断一般不能经忘标记映射下降，见[截断判据](../lean/CombUnipotent/MYD/TruncationDescent.lean#L142-L174)及[行列式扭转配对恒等式](../lean/CombUnipotent/Orbit/Truncation.lean#L149)。

## 修订后的 theta 提升

记目标签名为 $(p,q)$，截断前源签名为 $(p',q')$。在 (9.30) 的轨道和签名条件下，令 $\mathcal O'$ 为 $\mathcal O$ 的下降轨道，$c_i$ 表示列高。置

$$
\delta=c_1(\mathcal O')-c_2(\mathcal O),\qquad
n_0=\frac{c_1(\mathcal O)-c_2(\mathcal O)}2.
$$

四元数型中，源、靶均有合法图时 $\delta$ 必为偶数。有源图且 $\delta$ 为奇数时目标纤维为空，提升取零。对合法的源、靶图，目标项系数在其带符号图下降到给定源图时为一，否则为零。见 [star_even、star_odd_empty 和 starTheta_coeff](../lean/CombUnipotent/MYD/StarMarkAll.lean#L11-L53)。

### 目标为 $B,D,C^*$，式 (9.31)

设 $\delta=2k$。修订后的增广量为

$$
z=(p-p'-\beta+\delta,\ q-q'-\alpha+\delta).
$$

**两坐标各加 $\delta$，截断下标仍为 $(k,k)$。** 提升公式为

$$
\widehat\vartheta(E')=A_z\bigl(T^{\gamma_T}\Lambda_{(k,k)}E'\bigr).
$$

$B$ 取 $\gamma_T=(p-q+1)/2$，$D$ 取 $(p-q)/2$，$C^*$ 省略 $T$。印刷式只加 $k$，使存活项的签名各少 $k$，也可能丢掉整个纤维。普通型好下降到 $B,D$ 时 $\delta=0$。见[增广量修正](../lean/CombUnipotent/MYD/TypedThetaCorrection.lean#L99-L117)、[四元数型判据](../lean/CombUnipotent/MYD/StarMarkErratum.lean#L33-L47)和[正则下降仍有正缺陷的反例族](../lean/CombUnipotent/MYD/StarMarkRegular.lean#L11-L20)。

### 目标为 $C,M,D^*$，式 (9.32)

普通型公式为

$$
\widehat\vartheta(E')=
T^{\gamma_T}\sum_{j=0}^{\delta}
A_{(n_0,n_0)}\bigl(\Lambda_{(j,\delta-j)}E'\bigr).
$$

$C$ 取 $\gamma_T=(p'-q')/2$。$B\to M$ 的历史程序取 $(p'-q'-1)/2$，修正后取 **$(p'-q'+1)/2$**。所有分裂项共用截断前的源签名。$D^*$ 省略 $T$，只取偶数 $j$。

普通型好下降到 $C,M$ 只出现 $(\delta,n_0)=(0,a)$、$a\ge0$，或 $(1,0)$。后一种分别尝试删去 $(1,0)$、$(0,1)$，对应的首项坐标必须严格为正。见[分支判据](../lean/CombUnipotent/MYD/TypedThetaGood.lean#L22-L45)。在好下降、合法分拆及目标签名条件下，修订公式与相应程序算子在[六型源纤维的整数张成空间](../lean/CombUnipotent/MYD/GoodFibreLift.lean#L126)上相等。

## 沿下降链反向递推

原程序在两张涂色图都为空时停止。$B^+$ 返回首项 $(1,0)$，$B^-$ 返回 $(0,-1)$，$C,D,M$ 返回空图，系数均为一。判据是[涂色深度为零](../lean/CombUnipotent/Orbit/Algorithm.lean#L64)，也涵盖 $C$ 型对偶分拆 $[1]$。

令 $\varepsilon_\tau=0$ 当且仅当任一图首列含 $d$。在 $C,M$ 步令 $\varepsilon_\wp=\mathbf1_{0\in w}$，使用当前步尚未下降的选择。按 (11.2)，

$$
L_{\boldsymbol\tau}=
\begin{cases}
\widehat\vartheta(L_{\boldsymbol\tau'})\otimes(0,\varepsilon_\tau),
 & B,D,\\
\widehat\vartheta\bigl(L_{\boldsymbol\tau'}\otimes
(\varepsilon_\wp,\varepsilon_\wp)\bigr),& C,M,\\
\widehat\vartheta(L_{\boldsymbol\tau'}),& C^*,D^*.
\end{cases}
$$

四元数型用[相应的涂色下降](../lean/CombUnipotent/MYD/StarMark.lean#L29)，与普通型程序分开。两步公式 (11.10) 的指数另由完整尾列计算，修正后 $B,D$ 均取 $(p_t-q_t)/2$。见[两步提升](../lean/CombUnipotent/MYD/TwoStep.lean)和[分裂两族](../lean/CombUnipotent/MYD/FirstPair.lean)。

## 支集、重数与输入恢复

对每个合法普通型好奇偶扩展输入，[cycle_nonzero](../lean/CombUnipotent/MYD/CycleNonzero.lean#L60) 证明结果非空。每项有指定的 [BV 形状](../lean/CombUnipotent/Orbit/Algorithm.lean#L162)和[签名](../lean/CombUnipotent/MYD/Algorithm.lean#L175)，[系数均为一，忘标记后各项仍互异](../lean/CombUnipotent/MYD/Multiplicity.lean#L220-L221)。

令 $t$ 为表中配对位置上正等行对的**不同长度数**。遍历所有签名及相应标签时，最大支集为 $2^t$，且有同一特殊涂色对所有选择达到上界。所有循环都是单项当且仅当分拆为 quasi-distinguished。见[精确上界与逆命题](../lean/CombUnipotent/MYD/QuasiCriterion.lean)。

对固定好奇偶分拆，取所有有序签名下合法标签的无交并。普通型由完整标记循环恢复标签的充要条件是对每个 $j\ge0$，排除 $r_i=r_{i+3}>0$，其中 $B,D$ 取 $i=2j+2$，$C,M$ 取 $i=2j+3$。因此没有连续四条等长正行是充分条件。四元数型无需行长限制。见[起始行定义](../lean/CombUnipotent/MYD/ACInjectionLabels.lean#L13)和[六型单射判据](../lean/CombUnipotent/MYD/ACUniformLabels.lean#L76-L107)。此处使用合法标签，空 $D$ 不重复计入两种行列式位。

## 原程序核查及边界

在 $C,M$ 的好下降中，$(p-p'-\beta,p-q'-\alpha)$ 两坐标相等，故程序额外列出的 $(-2,0),(0,-2)$ 分支在这里不可达。按[首项读取判据](../lean/CombUnipotent/MYD/LegacyILS.lean#L18-L50)，空源列表触发越界需要 $p=-1$，合法目标签名排除了这种情况。

原 [standalone.py](../standalone.py#L1579-L1864) 保留历史指数。对完整输出作一次变号即可得到修正版。$B$ 变号行长为 $3,5\bmod8$，$M$ 为 $2,4\bmod8$，$C,D$ 保持不变。该[对合](../lean/CombUnipotent/MYD/Relabel.lean#L13-L28)保留底层带符号图、系数和项序，见[新旧循环比较](../lean/CombUnipotent/MYD/StandaloneLift.lean#L61-L89)。

`compute_AC` 按形状下降。另行调用 [`descent(..., wp=...)`](../standalone.py#L832-L922) 时，原程序在 $B^+,D$ 把 $(2,3)$ 的索引误写为 1，正确值为 0。见 [D 型反例族](../lean/CombUnipotent/MYD/LegacySelection.lean#L179-L217)。对合法扩展输入，从空缓存或已有正确条目的缓存开始，[LegacyILS.run_eq 与 corrected](../lean/CombUnipotent/MYD/LegacyILS.lean#L141-L213) 证明数学递归返回同一历史列表，重标记后等于修订循环。选择参数 `None` 与空集等价。

这些证明覆盖组合公式和程序的数学分支。Python 运行时和含错误条目的缓存不在保证范围内。[整个表示包的比较](../lean/CombUnipotent/MYD/ACUniform.lean)还需要 Howe 对应、循环比较和计数等外部输入。好奇偶标签判据不能直接推广到混合奇偶包。几何可容许轨道数据的识别、振子表示及真空特征微分恒等式的依赖见[形式化边界](../lean/blueprint/src/chapters/status.tex)。
