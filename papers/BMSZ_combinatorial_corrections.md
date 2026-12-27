# 两篇 BMSZ 论文的组合勘误及形式化对照

Construction 的页码、式号和定理编号以 [JAMS 发表版](https://doi.org/10.1090/jams/1082)
为准，2026 年 9 月 21 日在线发表，正文页码从 1 起。Counting 仍以
[Counting and reduction v4](BMSZ_counting_reduction_v4.pdf) 为准。
[蓝图 PDF](../docs/blueprint.pdf) 与 [可按标签阅读的蓝图](https://jiajunma.github.io/unipotentrepn/reader.html)
使用相同的 TeX 源文件。
可直接阅读[合并勘误](BMSZ_correction.pdf)（[TeX](BMSZ_correction.tex)）。积分部分也可单独下载为
[积分勘误](BMSZ_integral_correction.pdf)（[正文 TeX](BMSZ_estimates.tex)）。

| 位置 | 保留的约定 | 改动 |
|---|---|---|
| JAMS 页 19、76，定义 3.14、§11.2，Counting §10.5 | D 型例外的改色位置和颜色 | 调用引理 3.12 及定义尾列时，要求 $P(i,1)\in\{r,d\}$ 对 $c_2(\iota)\le i\le c_1(\iota)$ 都成立，与 Counting §10.4(a) 一致 |
| JAMS 页 24–25，(4.10) 后、(4.11)–(4.12) | 引理 4.1 的 $J,L$、(4.10) 的双线性伴随、$J_W,L_W$、(4.13) | Hom 上的形式乘 $d$，湮灭空间取 $-i$，两条交换式的符号随之反转 |
| JAMS 页 26–27、58，引理 4.3、§4.3、引理 8.21 | 页 32–33 的中心特征 $e^{it}$ 和 (6.3)，页 59 引理 8.23 的微分恒等式 | 像空间特征值取 $-id\lambda$，目标侧角色取逆，中间竖箭头取 $iL_W$ |
| JAMS 页 60，(9.1) 后 | 第四条正定归一化 | 删除“前三条推出 Hermitian 性”的断言 |
| JAMS 页 66，(9.29) 前 | 页 65 的带标记截断 (9.26) | 直接对非负行数定义截断，越界给零，删去“一般可经 (9.27) 下降”的断言。保留页 71 命题 10.5(b) 的两项 |
| JAMS 页 66，(9.31) | $B,D,C^*$ 截断前的源签名、首列签名以及 $\Lambda_{\delta/2,\delta/2}$ | 增广中的两项各加 $\delta$，原式各加 $\delta/2$。好提升无改动 |
| JAMS 页 67，(9.32) | 页 63–64 的 (9.16)、增广和截断条件 | 仅 $B\to M$ 的指数改为 $(p'-q'+1)/2$ |
| JAMS 页 68，(9.35) 后 | (9.36)、(9.37) 的实型分组 | 仅在复轨道的两张三列表内互换 $C^*,D^*$ |
| JAMS 页 68，(9.37) 最后一行 | 系数 2、截断下标和 $(1,1)$ | 最后一对中的两个数改成 $(-1-\delta_0)/2$ |
| JAMS 页 77，(11.10) | (11.11)–(11.14) 的运算次序 | B 型删去额外的 $+1$，与 D 型同为 $(p_t-q_t)/2$ |
| JAMS 页 80–81，引理 11.10 | 严格分支和等行分支的推导 | 若 $r_2=r_3>0$，增加假设 $r_3>r_5$。页 82 引理 11.13 已满足 |
| JAMS 页 82，引理 11.14 | 标记图的轨道与选择集 | $\mathrm{MYD}$ 中的 $\check{\mathcal O}$、$\check{\mathcal O}''$ 分别改为 $\mathcal O$、$\mathcal O''$。证明末尾的 $\wp\in\mathrm{PP}_\star(\check{\mathcal O})$ 改为 $\wp\subseteq\mathrm{PP}_\star(\check{\mathcal O})$ |
| JAMS 页 84，(11.25) | $C$ 的指数，两支都用截断前的签名 | $M$ 同步使用 (9.32) 的 $(p'-q'+1)/2$ |
| JAMS 页 87，(11.37) | 下降后循环的类型与轨道 | 等式右端改为 $\mathrm{MYD}_{C^*}(\mathcal O')$，下文识别为 $\mathrm{SYD}_{C^*}$，其中 $\mathcal O'$ 是下降后对偶分拆的 BV 对偶 |
| JAMS 页 94，附录 A.2，(A.6) 后 | $V_S$ 的定义和 A.7 的参数 | 统一写 $\dim V_S=\max(\dim\ker X_0-\dim E,0)$ |
| Counting (2.17) 前 | 定义 2.24 的标签和 (2.17) 的签名 | 计数符号中的 $\{\alpha\}$ 改为 $\{\gamma\}$ |
| Counting §4.3，页 32，(4.13) 前 | 第二条微分条件，定义 4.2 及 (4.13)–(4.14) | 第一条中的 $\xi_{\mathfrak b'}(\beta)$ 改为 $\xi_{\mathfrak b'}(w\beta)$ |
| Counting 命题 7.4 证明 | 四元数一般线性群的计数 | 同时引用命题 7.2 |
| Counting §6.1，页 40–42 | (6.4)–(6.7) 的取向和 (6.13) 的直和 | 在 (6.4) 前把顶次配对写成 $\det[\langle u_i,v_{m+1-j}\rangle]$，$m=\dim V$。原式在 $m=2n$、$n$ 奇数时给 (6.7) 的取向自配对 $-1$ |
| Counting §6.2，页 43–44 | (6.14)–(6.18) 及所有计数 | (6.15) 后 $A^{\mathbb R}$ 的坏行沿用原秩的奇偶性。两张格陪集表的首项都加上 $n$ 奇的 $\widetilde A$ |
| Counting 命题 8.2，页 53 | $D$ 型整项在最后限制到 $W'_{n_g}$ | 把 $W'_c$ 改为 $W_c$ |
| Counting §8.2，页 53 | 实根和虚根列表 | 实根补入 $\pm e_i\pm e_j$（$2t<i<j\le 2t+a$），虚短根写成 $\pm e_k$。实 Weyl 群和符号公式不变 |
| Counting §8.2，页 54 | 命题 8.1、8.2 的求和指标 | 在 $(c,d)$ 的取值范围中加 $n_b-c-d\le 2t$ |
| Counting §§8.1–8.4 | (6.5)、(6.7)、(8.2)、(8.4)、(8.8) 和 (8.10) | 命题 8.1、8.2 及 (8.16) 中直接诱导到 $W'$ 时，将 $H_t$ 的嵌入用 $(1,-1)^t$ 共轭。$|\sigma|=t>0$ 时，以该嵌入下含 $\eta$ 的分量定义 I。零秩取平凡表示。(8.5) 选非负坐标，只在对角时使用 |
| Counting 定义 8.5，页 57–58 | (8.6)、(8.7) 和两侧允许的颜色 | 补上定义 2.24(1) 的条件，即两图的圆点格集合相同 |
| Counting 命题 8.6 证明，页 59 | $D^*$ 型坏部分的 Weyl 群及其诱导 | 取 $\widetilde\tau_b=(\tau_{L,b},\tau_{R,b})$。按命题 8.1 取 $C_b=\operatorname{Ind}_{H_{n_b/2}}^{W'_{n_b}}\eta$，删去其后的限制 |
| Counting 命题 9.3，页 61–62 | 命题与轨道上界 | 删除单轨道断言。先用 fine 型选次商，计数穷尽后由重数 1 得不可约 |
| Counting §10.5，(10.7) 下方 | $k$、尾列的颜色和排序规则 | 仅当 $(2,3)\in\wp$ 时，B 型的 $c_1(\iota)$ 改为 $c_2(\jmath)$，D 型的 $c_1(\jmath)$ 改为 $c_2(\iota)-1$ |
| Counting §10.6，命题 10.11，页 72–73 | 尾多项式、两类递推和总数算法 | 两支公因子的指数统一为 $r_2(\check{\mathcal O})-1$ |

积分勘误对应页 36–37 的引理 6.8、命题 6.12 和引理 6.13，页 39–40 的命题 7.4，
页 45–46 的引理 7.11，页 72 的 (10.4) 前和页 74 的定理 10.9 证明末段。
见[积分估计与反例](https://jiajunma.github.io/unipotentrepn/reader.html#chap:integration)。

## 1. 实形式与标记

令 $\epsilon$ 表示双线性形式的对称性，$d=\dot\epsilon$。
单个空间上 $J$ 反线性，$L$ 复线性，$J^2=\epsilon d$，$L^2=d$，
$JL=LJ$。取 $a=1$ 或 $i$，使 $a^2=d$，写 $S=L/a$。
正定的 Hermitian 形式是 $h(x,y)=B(Lx,Jy)$，带签名的形式是
$H(x,y)=aB(x,Jy)$。两者满足 $H(Sx,y)=h(x,y)$。
实群是等距群中与 $J$ 交换的部分。$\theta=\mathrm{Ad}(L)$ 在实李代数上给出
Cartan 分解。实的 $\mathfrak p$ 中幂零元只能为零，图表参数化用的是复化后的负特征空间。

令 $V$ 为提升的目标，$V'$ 为源，$W=\mathrm{Hom}(V,V')$。保留
$J_W f=J'fJ^{-1}$ 和 $L_W f=L'fL=iS'fS$。采用

$$
\Omega(f,g)=d\,\mathrm{tr}(f^*g),\qquad \mathcal X=\ker(L_W+i).
$$

当 $d=-1$ 且 $f\ne0$ 时，裸迹使正定性测试得到负值。
在上述极化中 $S'f=-fS$，而 $Sf^*=f^*S'$，因此下降保持核端的行符号。
具体命题见 [forms.tex](../lean/blueprint/src/chapters/forms.tex) 和
[HoweTrace.lean](../lean/CombUnipotent/Classical/HoweTrace.lean)。

**(9.1) 后只须删去一句推论。** 保留第四条和标准模上的 $J,L$。
若 $B_n$ 满足全部归一化条件，$iB_n$ 满足前三条，但相应的对角值是非零纯虚数。
加上第四条后，允许的形式恰为 $B_n$ 的正实数倍。
见[标准模的正定归一化](https://jiajunma.github.io/unipotentrepn/reader.html#lem:hom_positive)。

**(4.7)、(9.16) 沿用发表版。** $d=-1$ 时正分次是 $\ker(L-i)$。
在[二重覆盖](https://jiajunma.github.io/unipotentrepn/reader.html#thm:half_47)
上写 $z^2=\det(g|_{V_+})$。真半行列式为 $z$，纤维特征标须先除以 $z$，
才能在矩阵群上读取行标记。Lean 证明了[稳定子的 Levi 分解](https://jiajunma.github.io/unipotentrepn/reader.html#thm:half_levi)
及[两种行列式读法相同](https://jiajunma.github.io/unipotentrepn/reader.html#thm:hom_char)。
在稳定子表示的模型中，[标记](https://jiajunma.github.io/unipotentrepn/reader.html#thm:hom_916)
与代表元和三元组的选择无关。满射使用页 64 的非空条件。

[Weights.lean](../lean/CombUnipotent/Classical/Weights.lean) 计算了两个作用在
$\mathcal X$ 上的迹。假定引理 8.23 的真空角色微分恒等式，目标侧指数是
$-(p'-q')/2$。$M=\widetilde C$ 的 genuine 约定再减 $1/2$。
由 $T^2=1$ 得 $T^{-(p'-q'+1)/2}=T^{(p'-q'+1)/2}$。
普通项和分裂两项都用截断前的源签名。逆方向 $M\to B$ 仍取
$(p-q+1)/2$。详见 [PBP.marked_lift_BM](../lean/CombUnipotent/Classical/Marking.lean)。
在秩一，轨道的行是 $(1,0)$，标记是 $(-1,0)$。

旧递推与新递推还通过 [AC.fold_relabel](../lean/CombUnipotent/MYD/Relabel.lean)
逐项对应。$R_B$ 同时变号的行长为 $3,5\bmod 8$，$R_M$ 为
$2,4\bmod 8$。它们不改变底层 signed Young diagram。两次提升的 B 型指数
相加后，除尾差的一半外只多出 $p''-q''+1$，这是偶数。
[TwoStep.lean](../lean/CombUnipotent/MYD/TwoStep.lean) 和
[FirstPair.lean](../lean/CombUnipotent/MYD/FirstPair.lean) 给出按项计算和整列计算，
包括分裂两族的重排。

**(9.29) 能否由忘标记得到。** 写 $U$ 为 (9.27)，$z$ 为长度一的合法截断标记。
在整个标记图群上有 $P U=U\Lambda_z$ 的签名图线性算子 $P$ 存在，
当且仅当类型是 $C,M,C^*,D^*$ 之一，或者 $z=(0,0)$。
对 B、D 的非零 $z$，只需比较长度一的两个标记图 $[z]$ 与 $[-z]$。两者忘标记后相同。
先截断时前者给空图这个基向量，后者给零向量。因此即使允许 $P$ 是任意函数也无解。
[有类型的截断](../lean/blueprint/src/chapters/nonvanishing.tex)给出两向证明。
发表版命题 10.5(b) 已合并两个扭转项，所需恒等式见[双提升](../lean/blueprint/src/chapters/matching.tex)。
页 71–72 引理 10.6 的证明需对两项分别用 (10.2)–(10.5)。两项差都有效，忘标记后总和为零，
所以各项均为零，详见[积分比较](../lean/blueprint/src/chapters/estimate_dependencies.tex)。

**(9.31) 的增广量。** 以下对 $B,D,C^*$ 使用截断前的源签名 $(u,v)$、
源首列签名 $(\alpha,\beta)$ 和目标签名 $(p,q)$。设 $\delta=2k$。
在截断 $\Lambda_{k,k}$ 后，前两对各减 $(k,k)$。
若把新增的首对写作

$$
  (p-u-\beta+b,\ q-v-\alpha+b),
$$

则每一个非零输出的签名均为 $(p+b-2k,q+b-2k)$。所以对任何一个存活项，
输出签名正确当且仅当 $b=2k=\delta$。印刷式的 $b=k$ 在正缺陷下少了 $(k,k)$。
好提升的 $\delta=0$，两个公式完全一致。
[B、D 的全族证明](../lean/CombUnipotent/MYD/TypedThetaTarget.lean)取 $p,q\ge k>0$，
$p+q$ 符合目标型的奇偶，目标列高为 $[p+q]$，源列高为 $[2k]$。
源只有长度一的 $(k,k)$。两个公式都不为零，印刷式给 $(p-k,q-k)$。

$C^*$ 还须区分两种失效方式。先不要求正则，取 $k=2r>0$，
源和目标都是列高 $[2k]$、签名 $(k,k)$。印刷式给出空图，系数一，落在目标群之外。
在定义 8.6 的正则正缺陷情形，$c_1=c_2$，印刷式首对之和为 $-2k$，
从而所有项都被杀掉。对每个 $k>0$，取目标列高 $[2k,2k]$、源列高 $[4k]$，
两边签名均为 $(2k,2k)$。目标只在长度二有标记 $(k,k)$，它确实下降到源图，
修正式给出系数一。见[正则性和下降](../lean/CombUnipotent/MYD/StarMarkRegular.lean)
与[两种失效](../lean/CombUnipotent/MYD/StarMarkErratum.lean)。
这一步证明的是签名、形状与系数。和几何提升、余不变量空间的识别仍须用表示论。

**(11.10) 的单独影响。** 固定已修正的内部提升，只在 B 的两步公式中多加印刷式的 $1$。
行长模 4 余 3 的两坐标同时变号，忘标记的循环不变。
若对每个 $j\ge 0$ 都有 $r_{4j+2}=r_{4j+5}$，带标记循环也相同。
这等价于去掉第一行之后，每个正行长的重数都被 4 整除。
否则新旧带标记支撑不交。这个检验与同时更换整条链上 (9.32) 的指数不同。
见[整系数的两步公式与末端](../lean/blueprint/src/chapters/nonvanishing.tex)。

## 2. 尾列的最小修订

Counting §10.5 中 $k$ 由前两行决定。选中 $(2,3)$ 后，(8.9) 把两列交换，
截取高度也要跟着换列。B 型总取 $r_2/2$，D 型总取 $\max(0,(r_2-1)/2)$。
对任意合法选择，印刷式比规定的 $k$ 格恰好多出
$\mathbf 1_{(2,3)\in\wp}(r_2-r_3)/2$ 格。选中时这个差为正整数。
没有选中时，B 型的多重集正确。D 型还须排除端点改色在已有 $c$ 时再插入
一个 $c$ 的情形，这时印刷式恰有两个 $c$。
[任意选择的判据](../lean/CombUnipotent/CountingProof/PrintedTail.lean)和
[尾列存在唯一性](../lean/CombUnipotent/CountingProof/TailLegality.lean)
证明了上述两项检查的充分性。每当印刷式给出合法的 $k$ 格尾列时，它都与修订后相同。

**D 型端点规则的行长判据。** 固定好奇偶的 D 型分拆和任意合法选择 $\wp$。
Construction 的原始涂色取在特殊形状上，只把 $\wp$ 当作标签。
原下降有一个二元纤维，等价于有一条原尾列含两个 $c$，也等价于

$$
 r_2=r_3>0,\qquad r_1\ge r_2+4.
$$

Counting 取由 $\wp$ 指定的形状。上述端点障碍的存在条件相同，
但 (10.7) 的列长还会受选中 $(2,3)$ 影响。
所以原式对该选择的全部涂色都给出合法尾列，当且仅当 $(2,3)\notin\wp$ 且没有上述障碍。
对全部选择均正确，当且仅当 $r_3=0$，或 $r_2=r_3$ 且 $r_1\le r_2+2$。
见[端点障碍的形状判据](../lean/CombUnipotent/MYD/EndpointShapeTail.lean)
与[下降和纤维的证明](../lean/blueprint/src/chapters/recovery.tex)。

例如 $B^+$ 的 $(2,2)$ 取右图一行 $sr$，D 的 $(3,3,1,1)$ 取左图两行 $sr$，
都只选 $(2,3)$。原式分别给出 $c,s$ 和 $s,s$，两者均应只有一格。
修正后分别为 $c$ 和 $s$。反例和任意选择时的长度证明见
[SelectedTail.lean](../lean/CombUnipotent/CountingProof/SelectedTail.lean)。

对 D 型的 $\check{\mathcal O}=(5,1,1,1)$，左图按列写成 $(rcd,c)$ 和
$(srd,r)$，右图都为空。二者的签名都是 $(5,3)$，且 $\varepsilon=0$。
按引理 3.12 的端点条件执行定义 3.14，两幅图都下降到单格 $r$，
使 (3.14) 失去单射性。第一幅图按同一判据得到的尾列 $ccd$ 也不合法。
改用 Counting §10.4(a) 和 standalone 的整段条件，只排除首列中间含 $c$
的情形。两幅图分别下降到 $c,r$，尾列分别为 $rcd,srd$。
[DException.lean](../lean/CombUnipotent/MYD/DException.lean) 同时证明了判据的
等价性、原文反例和修订后的两个组合循环。引理 3.12 的局部改色本身仍合法。

[原下降的全部纤维](../lean/CombUnipotent/MYD/EndpointFailure.lean) 可以统一描述。
在 Construction 的扩展参数中，固定 D 型分拆、选择、签名及 $\varepsilon$。
按原规则下降，每个纤维至多两点。恰有两点当且仅当其中有涂色通过端点检验，
且左首列超出段含 $c$。此时 $\varepsilon=0$。设右首列高 $b$，超出段的 $c$
在第 $k$ 行，从零编号。把左图 $(b,0),(b,1),(k,0)$ 三格的 $(r,c,c)$ 改成
$(s,r,r)$，就得到另一个原像。恢复下降目标首列末格是否改过色后，
由修订后的命题 3.15(b) 每种选择至多产生一个原像。

**引理 11.3 沿用发表版。** 页 77 的最后一条已明确检查整列。
D 型 $\check{\mathcal O}=(3,1)$ 可取左列从上到下为 $s,r$，右图为空。
其尾部末格为 $r$，但签名为 $(2,2)$。每格的第二权非负且仅在 $r$ 上为零，
故等价条件必须检查全列。末格为 $r$ 仍可推出 $p_t\ge 2$ 和
$\varepsilon_\tau=1$。命题 11.8 的证明本来就分别讨论 $q_t=0$ 和 $q_t>0$。
[引理 11.3 和四组界](../lean/CombUnipotent/MYD/TailCorrection.lean)
与 [从对偶分拆开始的检查](../lean/CombUnipotent/MYD/AlgorithmTail.lean)
覆盖了该例。

实现还需要区分列高差的原始权和与论文定义的完整尾部。
B 型按 §11.2 多取一个边界符号，D 型在特殊情形把首个多出的 $r$ 换成 $c$。
这是实现补全。完整尾部使用 PBP.paperTailSignature 和 PBP.paperGammaTau。

**引理 11.10 的精确修订。** 固定好奇偶的 B 型或非空 D 型对偶分拆。
考虑原文的两种比较，即正截断相等且 $\varepsilon$ 相同，或负截断相等且非零。
令 $a=r_1-r_2$。[截断分类](../lean/CombUnipotent/MYD/SharpTailRecovery.lean)
证明，尾签名不同必有 $r_2=r_3=r_4=r_5>0$，交换两边后只有下表两种可能。

| 截断 | 共同的 $\varepsilon$ | 左尾签名 | 右尾签名 | 附加限制 |
|---|---|---|---|---|
| 正 | 1 | $(a+2,0)$ | $(a+1,1)$ | $a\ge 0$ |
| 负 | 0 | $(a+1,1)$ | $(a,2)$ | $a>0$ |

两种情形下，右边的尾列多重集都由左边把一次 $r$ 换成 $c$ 得到。
因此在原比较前提下，**两尾签名相同当且仅当两条尾列同时含 $c$ 或同时不含 $c$**。
此判据也恰好等价于两尾列多重集相同。正截断在 $\varepsilon=0$ 时总能恢复尾签名。
负截断只需排除 $r_1>r_2=r_5>0$。

[两族构造](../lean/CombUnipotent/MYD/RepeatedRows.lean) 对所有 $m\ge 0$ 取
B 型 $(y+2m,y,y,y,y)$，其中 $y$ 为正偶数，或 D 型 $(y+2m,y,y,y,y,1)$，
其中 $y$ 为正奇数。每对涂色都可取空选择且总签名相同。
记 $K(t,y)$ 为系数一的单项 $[(t,0),(0,0),(0,0),(0,0),(y,0)]$。
正截断一行可取两个完整循环都等于 $K(2m+1,y)$，正截断非零。
$m>0$ 时，负截断一行可取两个负截断都等于 $K(2m,y)$。
这也包含[原先的六行反例](../lean/CombUnipotent/MYD/BalancedCollision.lean)。

**任意后缀及完整循环。** [任意后缀的构造](../lean/CombUnipotent/MYD/RepeatedSuffix.lean)
证明上述表中的行长限制也是充分的。正截断的例外总可以使两个完整循环相同。
对给定的好奇偶 B 或非空 D 分拆，存在尾签名不同而完整循环相同的两个参数，
当且仅当 $r_2=r_3=r_4=r_5>0$。负截断的例外还须 $r_1>r_2$。
在等行段之前接回任意合法前缀，可使两个参数依旧有同一有序签名，
空选择，且整个循环完全相同。因此共同首标记的归纳恢复与反方向的构造一起，
给出[六型、全体签名的单射充要条件](../lean/docs/blueprints/ac_injectivity.md)。
仅固定一个实形式时，存在碰撞的签名未必是所给签名。

等行分支在双下降后调用[引理 11.9](../lean/CombUnipotent/MYD/Crossing.lean)，
需要原图的 $r_3>r_5$。[行长条件版](../lean/CombUnipotent/MYD/TailRecovery.lean)
由此得到。引理 11.13 已假设 quasi-distinguished，因而不出现正的 $r_2=r_3$。
命题 4.12 和 4.13 的组合结论对一般输入仍成立。

**引理 11.14 的两类参数。** 涂色取在对偶轨道上，标记图的各行重数由
$\mathcal O$ 决定。两次下降后同理。恢复原选择集时，内层选择和首对的一位
共同给出原始对集合的一个子集。见[双下降的逆映射](../lean/CombUnipotent/MYD/BDQuasiImage.lean)。

**式 (11.37) 的下降。** 对非空 $D^*$ 对偶分拆，去掉左图首列，得到尾分拆上的
$C^*$ 涂色。标记图同时去掉只由形状决定的首对 $(m-b_0,m-b_0)$。
因此两原循环相等当且仅当两下降循环相等，且共同的下降图直接给出命题 11.19 的签名等式。
见[下降等价与循环等式](../lean/CombUnipotent/CountingProof/QuaternionicDescent.lean)。
在 $C^*$ 轨道至多一列时，[引理 11.2](../lean/CombUnipotent/CountingProof/QuaternionicBase.lean)
还给出首对到非负偶数对的双射，两个分量之和固定为轨道分拆的大小。

## 3. 按签名计数

**Counting 第 32 页的平移条件。** 固定 $\mathfrak b'$ 后，微分之差为
$$
d\Gamma_{\nu+\beta}-d\Gamma_\nu
=\xi_{\mathfrak b'}(w(\nu+\beta)-\rho)-\xi_{\mathfrak b'}(w\nu-\rho)
=\xi_{\mathfrak b'}(w\beta).
$$
若按原印第一条取微分，右端会是 $\xi_{\mathfrak b'}(\beta)$，
迫使 $w$ 固定 $Q$ 的每个元素。定义 4.2 中 $\xi$ 随参数变动，不需加 $w$。
见 [平移的必要性和存在唯一性](../lean/CombUnipotent/Cartans/RealParameterBorelWeight.lean) 与
[秩一反例](../lean/CombUnipotent/Cartans/RealParameterBorelOrbit.lean)。

**两种奇数秩。** 长 $d$ 的串上 $2\lambda$ 的坐标为 $d-1-2j$。
对 $\widetilde A$ 的奇数秩，坏行长为奇数，故 $\Lambda_b$ 取整，
$\Lambda_g$ 取半整。此时 $n_g$ 偶，$n_b$ 奇，(6.17) 已排除这一支。
对 $\mathrm{GL}_3(\mathbb R)$ 的 $(2,1)$，坏行 $(2)$ 在秩二若重新
判断会变成好行。保留原秩下的名称即可，命题 7.1 的两个因子用同一公式。
见 [WeightCoset.lean](../lean/CombUnipotent/CountingProof/WeightCoset.lean)。

**A 型的数值相关性。** 奇秩实一般线性群且坏块非空，恰好是把坏块按其自身秩
重新分类会改变坏行奇偶性的全部情形。对酉型，令 $B$ 为坏块大小。
(6.17)–(6.18) 只要求 $B$ 为偶数且 $B\le2\min(p,q)$。
(2.6) 另要求每个坏行长度出现偶数次。满足该条件后，剩余签名唯一，
为 $(p-B/2,q-B/2)$，正计数还须该签名在好部分的支撑内。
存在数值相关的签名而所有签名的计数都为零，当且仅当 $B$ 偶且存在奇重数的坏行长。
见[标签、相关性和支撑](../lean/blueprint/src/chapters/type_a.tex)。

**B 型 Cartan 参数。** 取 $\mathrm{SO}(3,2)$ 和 $\check{\mathcal O}=(1^4)$。
这时 $n_b=2$，原文允许 $t=a=c=d=0$，会给出 $t_1=1,t_2=-1$。
加上 $n_b-c-d\le 2t$ 恰好保证两个指数非负。逆向由
$t=t_1+t_2$ 和 $a=c+d+a_g$ 恢复原参数，见
[CartanB.lean](../lean/CombUnipotent/CountingProof/CartanB.lean)。

**第 53 页命题 8.2 的 D 型诱导子群。** $\mathrm{SO}(4,4)$ 的对偶零轨道
$(1^8)$ 在印刷式中确实给出 **9**。在原文实 Cartan 参数化下，从定理 4.5 的稳定子公式出发得到 **8**，
涂色递推也给出 **8**。差额来自最大分裂 Cartan 上的平凡分量群字符。
命题 8.2 位于 §8.1。紧接的 §8.2 只展开了 B 型。

在命题的好部分记 $n=n_g$，$(p_g,q_g)$ 为剩余签名，取行列式一的整个
$\mathrm{SO}(p_g,q_g)$。D 型有 $\Lambda_g=\mathbb Z^n$，$W_g=W'_n$。
将 D 行的 $W'_c$ 改为 $W_c$，保留末尾对 $W'_n$ 的限制。修订后的各项为

$$
\left.\operatorname{Ind}_{H_t\times W_s\times W_r\times W_c\times W_d}^{W_n}
\left(\eta\boxtimes\overline{\mathrm{sgn}}\boxtimes
\overline{\mathrm{sgn}}\boxtimes 1\boxtimes 1\right)\right|_{W'_n},
\qquad
\begin{aligned}
 2t+c+d+2r&=p_g,\\
 2t+c+d+2s&=q_g .
\end{aligned}
$$

这里 $\eta$ 见 (8.2)，$\overline{\mathrm{sgn}}$ 是 (7.4) 的置换符号。
$W'_n$ 是坐标变号之积为 $1$ 的子群。先看定理 4.5 所需的实际稳定子。

取 $t$ 个复数对、$s$ 个负定和 $r$ 个正定紧平面，另有 $a=c+d$ 条分裂坐标。
在复双曲基中，每条权线 $x$ 与相反权线 $\iota x$ 配对。
实共轭的置换 $b$ 在复数对上交换两个坐标并反转两个权，在紧坐标上反转权，
在分裂坐标上固定权线。实共轭在负定紧平面上另带负号。
[实对角群](../lean/CombUnipotent/Specht/CartanCoordinatesTorus.lean)
由 $z_xz_{\iota x}=1$、$z_{b x}=\overline{z_x}$ 给出，记为 $T$。
它分离所有权线，所以正规化矩阵必为单项矩阵。保持配对使其支撑置换来自带符号置换。
若交换正、负紧平面，则[实结构条件](../lean/CombUnipotent/Specht/CartanCoordinatesConjugation.lean)
将迫使 $|z_x|^2=-1$。配对之间的置换对行列式贡献平方，互逆乘子相消，
只剩每对内部的变号。于是[正规化子商群](../lean/CombUnipotent/Specht/CartanCoordinatesQuotient.lean)为

$$
N(T)/T\simeq W'_n\cap(H_t\times W_s\times W_r\times W_a).
$$

把这一矩阵计算用于原文时，使用实 Cartan 的共轭分类及
$T\simeq(\mathbb C^\times)^t\times\mathrm{SO}(2)^{s+r}\times(\mathbb R^\times)^a$
的拓扑描述。固定 $\xi$，定义 4.2 在 $\nu=0$ 规定 $d\Gamma_0=\delta(\xi)$。
(4.2) 中 $D_{s+r}$ 的正根半和及紧虚正根之和有整数坐标。
这里 $s+r<2$ 时相应根集为空。复数对上的半根 $\pm(e_i+e_j)/2$ 在相应紧圆上也是整数权。
因此 $\Gamma_0$ 在恒等分支上唯一，剩下的选择是 $\{\pm1\}^a$ 的字符。
(4.5) 的虚根平移在分裂符号矩阵上平凡。
[矩阵共轭](../lean/CombUnipotent/Specht/CartanCoordinatesAction.lean)
在符号上只留下坐标置换，所有置换都能实现。
[字符轨道](../lean/CombUnipotent/Specht/SplitCharacters.lean)由所选子集大小 $d$ 唯一决定。
在适合该取向的坐标下，[稳定子](../lean/CombUnipotent/Specht/CartanStabilizerD.lean)为

$$
W_\gamma=W'_n\cap(H_t\times W_s\times W_r\times W_c\times W_d).
$$

偶数次变号的条件只施加一次。若有未配对坐标，完整诱导子群含奇数次变号，
故诱导后限制等于从上述交群直接诱导。若正秩下全是复数对，限制会保留
[两种共轭嵌入](../lean/CombUnipotent/Specht/CartanRestrictionD.lean)的贡献。
对最大分裂 Cartan，轨道大小为 $\binom nc$，合计 $2^n$。
印刷式把每个 $c>0$ 项的维数翻倍，[维数总和](../lean/CombUnipotent/Specht/SplitDimension.lean)
就成了 $2^{n+1}-1$。

**平凡重数的差额。** 对偶轨道 $(1^{2n})$ 满足 $\lambda=0$。由 (7.1)，
稳定子是整个 $W'_n$，两次符号相消，故 (7.2) 只取平凡重数。
当 $n>0$ 时，[虚根符号](../lean/CombUnipotent/Specht/CartanSignD.lean)
在每个复数对的同时变号上为负，故 $t>0$ 时任何取向都无贡献。
紧平面上两根 $e_i\pm e_j$ 的方向符号之积恰在置换逆序时为负。
由 Frobenius 互反，每个轨道贡献一份平凡表示当且仅当 $t=0$ 且 $s,r\le1$。
对 $(n,n)$ 有 $s=r$，两支分别给出 $n+1$ 和 $n-1$ 项，合计 $2n$。

[逐项比较](../lean/CombUnipotent/Specht/OrthogonalTerm.lean)表明印刷式多出平凡重数
恰在 $t=s=r=d=0$，即 $c=n$。此时真实稳定子已是整个 $W'_n$。
印刷式从 $W'_n$ 诱导平凡表示到 $W_n$，再限制回 $W'_n$，得到两份平凡表示。
故[原式与直接轨道和](../lean/CombUnipotent/Specht/CartanMultiplicityD.lean)依次为 $2n+1$ 和 $2n$。

独立地，[签名递推](../lean/CombUnipotent/CountingProof/SplitZero.lean)给出实际涂色的
签名多项式 $n(xy)^{n-1}(x+y)^2$。三类尾项在 $(n,n)$ 的系数依次为 $1,n,n-1$。
Lean 已核验给定实结构下的矩阵正规化子、分裂符号作用及有限群重数计算。
实 Cartan 的共轭分类、拓扑分量群和定义 4.2 的参数识别，以及定理 4.5、
式 (7.2) 到表示计数的联系仍是外部输入。

**相等双分拆的两个分量。** 若 $|\sigma|=r>0$，则 $\sigma$ 标记的是
$S_r$ 的表示，不能作为页 55 印刷式中 $S_{2r}$ 的输入。
固定其不变对称型，在双分拆模型中交换两半并取转置。
由 (8.2) 的成对变号可知，$\eta$ 型向量只在每对各取一个坐标时非零。
在标准坐标处取值将此空间等同于 $\operatorname{End}_{S_r}(\sigma)$，
故为一维，交换对合在其上为正。单次变号互换两个分量。
[WeylComponents.lean](../lean/CombUnipotent/CountingProof/WeylComponents.lean)
证明二者不可约，[WeylDiagonal.lean](../lean/CombUnipotent/CountingProof/WeylDiagonal.lean)
证明在 $\operatorname{Ind}_{H_r}^{W'_{2r}}\eta$ 中的重数依次为 1 和 0。

**坐标决定哪支叫 I。** 上段先按 (8.1) 的标准嵌入计算。仅按该嵌入把含
$\eta$ 的分量叫 I 会与 (8.4) 冲突。在 $D_2$ 的 $(2,2)$ 例子中，
$\lambda=(1/2,1/2)$ 的稳定子由普通交换生成，$\eta$ 在其上为正，
但 (8.4) 给 II。见 [RankTwoTest.lean](../lean/CombUnipotent/CountingProof/RankTwoTest.lean)。

在 (6.5)–(6.7) 的相容基下，四元数配对部分的实条件为
$a_{2i}=\overline{a_{2i-1}}$，虚根为 $e_{2i-1}-e_{2i}$。
所以 (4.6) 的符号在普通交换上为负，在负交换上为正。令
$v=(1,-1)^r$。保持抽象字符 (8.2)，把嵌入改为 $h\mapsto vhv^{-1}$，
即得到这个字符。见 [CartanReal.lean](../lean/CombUnipotent/CountingProof/CartanReal.lean)
及 [CartanCharacter.lean](../lean/CombUnipotent/CountingProof/CartanCharacter.lean)。
诱导到整个 $W$ 时这是内共轭，不影响公式。

相对于标准嵌入的交换对合，此时 I 的特征值为 $(-1)^r$。
另一方面，左胞定义中两次符号在稳定子上相消，全正权的稳定子在
$(\sigma,\sigma)$ 上恰固定一条交换为正的直线。每个负坐标翻转一次交换号，
故两者相合恰当且仅当负坐标数与 $r$ 同奇偶。这给出原 (8.4)，
也给出非负坐标下的 (8.5)。见
[DoubleBranch.lean](../lean/CombUnipotent/Specht/DoubleBranch.lean)
和 [CartanBranch.lean](../lean/CombUnipotent/CountingProof/CartanBranch.lean)。

**坏奇偶部分。** 对 $B$ 型 $(1,1)$，左图只有一格，右图为空。
仅按定义 8.5 的三个条件，左格可填 $\bullet,c,d$，共三种。
要求两图圆点重合后剩 $c,d$，与 $\mathrm{GL}_1(\mathbb R)$ 的两种涂色相符。
[BadExample.lean](../lean/CombUnipotent/CountingProof/BadExample.lean) 核验三个基数。
一般地，令 $v$ 为左列去掉 $d$ 的高度加上右列高度。该列共同圆点数为
$\lfloor v/2\rfloor$。这同时给出引理 9.2 的逆映射，见
[BadPair.lean](../lean/CombUnipotent/CountingProof/BadPair.lean)
和 [BadGL.lean](../lean/CombUnipotent/CountingProof/BadGL.lean)。

**定义 8.5 的完整误差。** 对 (8.6)–(8.7) 的坏部分，写 $b(\lambda)$ 为相应 GL 涂色数，
$R$ 为仅满足印刷三条件的两幅图的独立涂色数。
$R=b(\lambda)$ 当且仅当坏部分为空或类型为 $C^*,D^*$。
任一非空普通型都严格多算。$C,D$ 给出 $R=b(\lambda)^2$。
对 $B,M$，写 $L$ 为左半图，$\mathcal S(L)$ 为每列至多删一格后所得的全部子图，
包括 $L$ 本身。此时

$$
 R=\sum_{\nu\in\mathcal S(L)}\#\mathcal S(\nu).
$$

见[精确误差](../lean/CombUnipotent/CountingProof/RawCountExact.lean)。
在 (8.15) 中还要指定实形式并计入好部分。固定合法有序签名及相关分支，
漏掉圆点格相同的条件会严格多算，当且仅当该签名有贡献、坏部分非空，
且类型为 $B,C,D,M$ 之一。若好部分在该签名处为零，两边同时为零。
[逐签名误差](../lean/CombUnipotent/CountingProof/PaperOvercount.lean)
给出原计数与修订计数之比在分母非零时恰为 $R/b(\lambda)$。

**命题 9.3 的证明，页 61–62。** 保留命题和轨道上界，删去开头“波前循环只有一个轨道”的断言。
例如 $\widetilde C$ 型的 $\check{\mathcal O}_b=(1,1)$，从秩一线性因子的 genuine 角色诱导到
$\mathrm{Mp}_2(\mathbb R)$，两个正则实轨道的系数各为 1。
四元数因子 $\mathrm{SO}^*(4)$ 从 $\mathrm{GL}_1(\mathbb H)$ 诱导也有两项。
在 JAMS (9.37) 中分别取空源图和 $\kappa=1,2$ 即可看出。
[符号图计算](../lean/CombUnipotent/Theory/InductionTwoOrbits.lean)
和[实矩阵共轭类](../lean/CombUnipotent/Theory/InductionTwoClasses.lean)
分别给出有限计算和应用波前诱导公式后的结论。

只需把原证明的计数提前。所有不可约次商仍由无穷小特征和轨道上界落在目标包中。
实线性情形在分块抛物的紧图使用文中的外幂族。对角变号要求外幂基向量恰好包含
符号块的全部坐标，其余块一个也不取。这条线在每个块上按所需的行列式角色作用，
所以所有测试类型的重数之和为 1。元辛情形两侧保留同一个 genuine 半行列式角色，
把外幂换成共轭外幂时，在实正交块上的计算相同。四元数情形只取平凡紧类型。

每个诱导表示先选出含测试类型的不可约次商。按极小主系列中的 Vogan 参数，
不同线性输入选出不同的次商，四元数情形只有一个输入。由推论 8.7 和引理 9.2
的计数，这些次商已经穷尽目标包。于是包内每个表示都含测试类型。
由紧类型重数的可加性，任何一个诱导表示的合成长度至多为 1，且不为零。

Lean 从[分阶段诱导的截面](../lean/CombUnipotent/Theory/SectionSplitData.lean)构造商映射。
同一组截面给出[主系列和商的紧群模型](../lean/CombUnipotent/Theory/FineStage.lean)。
把全群上的轨道界传给特殊群时，须说明如何取出需要的分支。只有一个陪集时使用
[限制同构](../lean/CombUnipotent/Theory/PrincipalDirect.lean)。若有两个极大旗轨道，
则由 [Pfaffian 中心元的两个相反特征值](../lean/CombUnipotent/Theory/PrincipalHalf.lean)
分开两项。对每个包外坐标取系数，就得到[所需的支撑结论](../lean/CombUnipotent/Theory/PrincipalSupport.lean)。
在这些模型、相应的标准模公式和 Vogan 参数识别下，
[命题 9.3](../lean/CombUnipotent/Theory/PrincipalChoice.lean)给出实际的不可约表示及双射。
这段说明列出证明中用到的比较，勘误正文只需替换单轨道论证。

在命题 9.3 的有限模型中，给长度 $n$、符号 $\epsilon$ 的 GL 块配置弦
$(\epsilon,n-1-2j)$，$0\le j<n$。
按符号和绝对值计数，从相差 2 的两项相减即可恢复每种块长的重数。
这给出[带符号置换轨道的单射](../lean/CombUnipotent/CountingProof/BlockSignsOrbit.lean)
及[归约的基数论证](../lean/CombUnipotent/CountingProof/BlockSignsInduction.lean)。
用[实际分裂 Cartan 的字符](../lean/CombUnipotent/Theory/SplitVogan.lean)，
只需检查单个坐标在 $-1$ 和 $e^2$ 上的值即可恢复符号和指数。
[主级数中的识别](../lean/CombUnipotent/Theory/FineVogan.lean)使用登记主级数对共同
fine 次商的分离定理。两种数据须同时取 Weyl 轨道。
在 [$D$ 型 $(4,4,2,2,2,2)$ 的例子](../lean/CombUnipotent/Theory/FineVoganCollision.lean)中，
两种不同的 painting 有相同的紧类型和相同的指数置换轨道。

在 $D^*$ 型，$\mathcal O'_b$ 是 (2.11) 中 $\mathrm{GL}_{n_b}$ 的轨道，
有 $n_b$ 格。页 59 将此图重复两次，总格数为 $2n_b$。
按 (8.6)、(8.7) 各列高度减半后，两个分图相等，总格数恰为 $n_b$。
例如 $(3,2,2,1)$ 有 $n_b=2$，两张图各一格。
见 [WeylRanks.lean](../lean/CombUnipotent/CountingProof/WeylRanks.lean)。

同页定义 $C_b$ 时须直接诱导到 $W'_{n_b}$。若先诱导到 $W_{n_b}$ 再限制，
则因 $H_{n_b/2}\subset W'_{n_b}$，变号字符在诱导子群上恒为 1。
当 $n_b>0$ 时，对角表示的整个限制给出的重数就从 1 变成了 2。
见 [EvenInduction.lean](../lean/CombUnipotent/Specht/EvenInduction.lean)。

**命题 10.1 证明中的列指标。** 第 64 页在 (10.1)、(10.2) 后两次以 $j$ 为变量统计第 $i$ 列的圆点。按 (2.3) 的坐标约定，
两处都要把 $(i,j)$、$P(i,j)$、$Q(i,j)$ 改成 $(j,i)$、$P(j,i)$、$Q(j,i)$。
$C^*$ 中左列全为点，故 $c_i(\iota_\wp)$ 等于该列点数。
$D^*$ 中仍以 $c_{i+1}(\iota_\wp)$ 为第 $i$ 列点数的下界。
两型的右图点集与左图相同，故该数至多为 $c_i(\jmath_\wp)$。
命题的结论保持不变。见[列的逐格条件](../lean/CombUnipotent/CountingProof/QuaternionicPaperColumns.lean)
和[非空迫使选择为空](../lean/CombUnipotent/CountingProof/QuaternionicPaperInput.lean)。

**M 型的 (10.5)–(10.6)。** 原文先逆移形再作朴素下降。直接用原始列时，
未选 $(1,2)$ 就检查 $P$ 首列是否有 $c$，选中则检查 $Q$ 首列是否有 $d$。
满足对应条件时取 $B^-$，否则取 $B^+$。
当首对已选，若形状和格色都按逆移形后的图下降，唯独标签仍检查原始 $P$，
则固定选择下恰好一半涂色被误标，这个混合规则也失去单射性。
若完全跳过逆移形，则[朴素下降](../lean/CombUnipotent/CountingProof/CMDescent.lean)
在固定形状下仍单射，但[输出的右首列](../lean/CombUnipotent/MYD/LegacySelectionCM.lean)多出 $(r_1-r_2)/2$ 格。
[标签配对](../lean/CombUnipotent/CountingProof/SelectedTagPairs.lean)
给出两向条件。按 (10.6) 的复合次序读取时无须改式。

**好奇偶部分。**

令 $r_i=r_i(\check{\mathcal O})$，$k=(r_1-r_2)/2+1$。
命题 10.9 中的对角平移对应 $(xy)^z$。去掉前两行，总次数相差 $r_1+r_2$。
尾多项式总次数为 $2k$。因此 $2z+2k=r_1+r_2$ 唯一给出 $z=r_2-1$。
这与两次下降中 D 型的 $2c_1(Q)$ 及 B 型的 $2c_1(P)-1$ 一致，
这里 $P,Q$ 指特殊形状上的两张图。印刷式 (a) 和 (b) 分别使用
$c_1(\check{\mathcal O})$ 和 $c_1(\check{\mathcal O})-1$。

[逐系数公式](../lean/CombUnipotent/CountingProof/PrintedRecurrence.lean)
使用原文判据 $(2,3)\in\mathrm{PP}_\star(\check{\mathcal O})$。
D 型只剩两行时，第二行与补上的零行之差为奇数，故该对不在原始对集合中。
此时内层三元组为 $(1,0,0)$，两支给出同一个平移后的尾多项式。
对于不受限尾列取 $e=0$，受限尾列取 $e=1$。三类 $d,\{r,c\},s$ 的首指数
依次遍历 $[1,2k-1-e]$、$[1,2k-e]$、$\{0\}$ 中的整数，每项一次。
从所求签名中减去 $(z+i,z+2k-i)$ 后取内层系数求和，负坐标贡献零。

[平移指数的唯一性](../lean/CombUnipotent/CountingProof/ShiftRigidity.lean)
适用于每个合法选择以及任一尾类或三类总和。令 $N$ 为签名总维数。
三类多项式均非零。换用指数 $z$ 后，支撑的总次数为
$N+2(z-(r_2-1))$。因此只要指数有误，总次数 $N$ 上的所有系数就都变成零，
而取值 $(1,1)$ 永远不变。令 $m=c_1(\check{\mathcal O})$ 为正行数，
印刷式对全部签名正确当且仅当原始对分支 $r_2=m+1$ 或另一分支 $r_2=m$。
D 型的 $m$ 偶而 $r_2$ 奇，后一种相等不可能。

[OrthogonalSignatures.lean](../lean/CombUnipotent/CountingProof/OrthogonalSignatures.lean)
进一步证明了每个好奇偶 B、D 对偶轨道在空选择时的逐系数等式。
固定尾类后，尾签名唯一决定整列。两次下降给出到候选对的单射，
总数相等使三个尾类上的单射同时成为满射，从而保留每个单项式的重数。
[SwapB.lean](../lean/CombUnipotent/CountingProof/SwapB.lean) 给出任意选择下
分别保持两个 B 标签和签名的双射。[SelectedB.lean](../lean/CombUnipotent/CountingProof/SelectedB.lean)
把 B 型三类多项式的等式推广到全部选择。
[SelectedRecurrence.lean](../lean/CombUnipotent/CountingProof/SelectedRecurrence.lean)
和 [SelectedCM.lean](../lean/CombUnipotent/CountingProof/SelectedCM.lean)
进一步证明了任意合法选择下的命题 10.11 和 10.12，等式右边取原选择两次或一次
下降得到的选择。D 型换列保留整个尾列和等行例外判据。

**全部展开后的指数。** 单步平移唯一，但不同层的偏差可能相消。
设 $m$ 为正行数，$h=\lfloor m/2\rfloor$。把命题 10.11 的印刷式一直迭代到底，
得到的全部系数都正确当且仅当

$$
 \sum_{j=1}^h r_{2j}=h(m-h+1)+\#\mathrm{PP}_\star(\check{\mathcal O}).
$$

见[迭代判据](../lean/blueprint/src/chapters/selected_descent.tex)。
这一等式只检验最终结果，不能代替逐步的 $r_2-1$。

**给定有序签名的非零判据。** 先检查分拆和实形式本身合法。
设 $g$ 是好部分，$m_b$ 是坏部分大小的一半，下面的 $r_i$ 均取自 $g$。
定义

$$
 L(g)=\sum_{j\ge1}r_{2j}-\#\mathrm{PP}_\star(g)-
       \mathbf 1_{\{\star=D,\ g\ne\varnothing\}},\qquad
 L_*(g)=\sum_{1\le j\le\lfloor\ell(g)/2\rfloor}(r_{2j}+1).
$$

称所有完整对严格，是指对每个 $2j\le\ell(g)$ 都有 $r_{2j-1}>r_{2j}$。
令 $g'$ 表示去掉首行的好部分，空图的 $g'$ 仍为空。下表列出总计数为正的充要条件。

| 类型 | 条件 |
|---|---|
| $B,D$ | $\min(p,q)\ge m_b+L(g)$ |
| $C,M$ | 所有合法输入 |
| $C^*$ | $g$ 的所有完整对严格，且 $\min(p,q)\ge m_b+L_*(g)$ |
| $D^*$ | $g'$ 的所有完整对严格。若原分拆非空而 $g$ 为空，还须取分支 I |

见[普通正交型的签名区间](../lean/blueprint/src/chapters/selected_descent.tex)
和[混合六型的判据](../lean/blueprint/src/chapters/selected_descent.tex)。

## 4. 轨道诱导

**从矩阵到轨道标签。** 页 60 的两个矩阵分别给出
$X=H+i(E+F)$ 和 $iE$。[相容同态](../lean/CombUnipotent/Cayley/Compatible.lean)
同时满足复共轭和负转置的交换图。
[存在性](../lean/CombUnipotent/Cayley/Realize.lean)和
[紧群共轭唯一性](../lean/CombUnipotent/Cayley/Labels.lean)
给出 [Kostant–Sekiguchi 双射](../lean/CombUnipotent/Cayley/Correspondence.lean)。
在[固定复轨道](../lean/CombUnipotent/Cayley/Fixed.lean)内，$E$ 的本原型指数
逐行等于 $X$ 的分次核商重数。因此两侧可用同一张带符号杨图计算。

页 66 (9.29) 中的带符号截断应直接定义。在 B 型，第一行标记 $(1,0)$、$(-1,0)$ 忘标记后相同，
但带标记的 $\Lambda_{(1,0)}$ 只保留前者。因此原文所说的一般下降不成立。
在命题 10.5(b) 中，对原项和行列式扭转项先分别做带标记提升，再忘标记相加。
每个非零坐标在两次中恰有一次为正，恰好得到两种允许的带符号删格项。
详见[截断与行列式扭转](../lean/CombUnipotent/Orbit/Truncation.lean)。

按 JAMS 页 67 的 (9.34)，
$\kappa\ge c_2(\mathcal O')$。给前 $\kappa$ 行各加两格后，按复李代数的奇偶条件取
支配序最大的分拆。因此正交一支是 $B,D,D^*$，辛一支是 $C,\widetilde C,C^*$。
例如 $C^*$ 的复轨道行长为 $[2]$，取 $\kappa=2$，直接得到 $[4,2]$，已满足辛条件。
原分组给出 $[4,1,1]$。这个输入没有 $C^*$ 带符号图。凡有四元数型带符号图时
$c_1(\mathcal O')$ 与 $\kappa$ 都是偶数，两种分组给相同的列长。

在 (9.37) 的 $\delta_0<0$ 奇数分支，置 $t=(1-\delta_0)/2$。
截断仍删去 $(t,t)$。由 $c_2-c_3=2$ 及 $c_1-c_2=2(t-1)$，增补量依次为
$(1,1)$、$(t-1,t-1)$，重数 2 取自附录 A.7(b)。例如 $C$ 型零轨道
$[1,1]$ 取 $\kappa=1$，原式给签名 $(3,3)$，修正后为 $(2,2)$。
§10.1 的 good descent 在 (9.37) 的类型中总有 $\kappa\ge c_1(\mathcal O')$，
所以主归纳不经过这条分支。

附录 A.2 记 $u=\dim\ker X_0$，$\kappa=\dim E$。
若 $\kappa\ge u$，$S^*|_{\ker X_0}$ 单射，故 $V_S=0$。
若 $\kappa<u$，其核与 $R_0$ 不交，投影后维数仍为 $u-\kappa$。
因此取正部即可。[分块矩阵的秩](../lean/CombUnipotent/Orbit/ParabolicRank.lean)
进一步从 (A.8)、(A.11) 两类代表元直接算出 §9.6 修订后的三列和全部后续列。

[复轨道计算](../lean/CombUnipotent/Orbit/Induction.lean)证明了支配序刻画，
[引理 10.3](../lean/CombUnipotent/Orbit/Doubling.lean)证明下降回原图。
[式 (9.33)](../lean/CombUnipotent/Orbit/FullLevi.lean) 直接使用全等距群和非空
Zariski 开集的定义。对任意幂零 GL 块，先将其列长各并入两次，再作经典型
collapse，就得到唯一的诱导轨道。固定两个 Levi 矩阵后，该轨道在对应的幂零根基
平移中仍然开且稠密。这里已证明所用的 CM 公式。Counting (2.11) 还需区分
特殊正交群的分支，见[相应的几何证明](../lean/CombUnipotent/CountingProof/LeviOrbit.lean)。
[带符号图](../lean/CombUnipotent/Orbit/SignedInduction.lean)和
[整数线性延拓](../lean/CombUnipotent/Orbit/InductionCycle.lean)验证目标轨道、
签名和每项系数。[实中心化子指数](../lean/CombUnipotent/Orbit/ParabolicIndex.lean)
证明了 A.6(b)、A.7(b)，直接从定义 A.2 得到重数。A.7(b) 中指数为 2 时，
取实向量 $t\in\ker X^2$ 使 $B(Xt,t)\ne0$，在 $\langle Xt,t\rangle$ 上取负恒等，
在正交补上取恒等，便得到交换两条零线的实等距变换。
[带符号项的识别](../lean/CombUnipotent/Orbit/SignedBlock.lean)
按各个长度的原始 Hermitian 型的正负指数读图，证明了原来长度至少为 2 的行
增长两格后符号不变，同一个双曲平面给出 (9.37) 所需的 $(1,1)$。
[由实幂零元读图](../lean/CombUnipotent/Orbit/PrimitiveType.lean)验证了六类群的行限制、
Jordan 列长和 (9.9) 的总签名。[Witt 分解下的诱导](../lean/CombUnipotent/Orbit/WittSignature.lean)
从矩阵同时读出两端的图，并证明目标图是源图的一个唯一参数项。
[矩阵实现](../lean/CombUnipotent/Orbit/MatrixInduction.lean) 反向构造每个带符号项，
并核对中心化子指数给出的系数。
[开轨道判据](../lean/CombUnipotent/Orbit/ParabolicGeometry.lean)证明在实抛物子代数中，
与 $\mathcal O_0+\mathfrak u_{\mathbb R}$ 相交的轨道满足定义 A.1 当且仅当具有修正后的分拆。
[原群上的计算](../lean/CombUnipotent/Orbit/AmbientOpen.lean)在交集的每一点验证重数，
[几何诱导映射](../lean/CombUnipotent/Orbit/GeometricMap.lean)证明了 (9.38) 的整数线性延拓。
定理 A.3 和波前循环到弱伴随循环的比较仍是表示论输入。

## 5. 实现与证明边界

[standalone.py](../standalone.py) 的计数递推保留。对每个好奇偶输入和每个合法选择，
[countPBP_exact](../lean/CombUnipotent/CountingProof/Standalone.lean) 证明 Lean 中的旧计数入口
等于实际涂色列表长度。B 型按单个标签计算。乘以 $2^{|\mathrm{PP}|}$ 后，
恰为相同标签下提升结果非空的扩展输入数。

[原程序核对表](../lean/docs/blueprints/program_audit.md)区分单个选择、单个标签和指定签名的完整计数。
[`recursive.py`](../combunipotent/recursive.py) 中 B、D 的共同移位已正确使用 $r_2-1$。
对分拆 $1^{2n}$，原 D 型三项的分裂系数分别为 $1,n,n-1$。
C、M 的函数已经计入首对选择。其余选择对应的因子见
[原程序章](../lean/blueprint/src/chapters/original_programs.tex)。

还有一处差异来自 `run_tests` 比较的两个集合。固定普通型标签，记
$a=\mathtt{countPBP}$，$m=|\mathrm{PP}|$。直接入口成功时只列出空选择的图，
包内入口列出全部选择的图。去掉空词后，前者包含于后者，
[集合差的基数](../lean/CombUnipotent/CountingProof/LegacyComparison.lean)恰为
$a(2^m-1)$。这解释了有原始对时的比较失败。`verify_pbp_bijection` 用包内
全枚举核对字典时两边一致。[下降核验](../lean/CombUnipotent/MYD/LegacyDescentCheck.lean)
涵盖每一条有效输入记录。空 D 直接读首行会在进入核验循环前越界。

原实现 `theta_lift_ils` 的 B 到 M 三处分支使用旧指数。
[形状下降与选择集的分开递推](../lean/CombUnipotent/MYD/LegacyAC.lean)给出数学分支的逐项等式。
辅助函数 `compute_tail_symbol` 在长尾上有时会误读底格，
但 `countPBP` 和 `compute_AC` 都不调用它。
完整的尾部签名和末格用 [PBP.paperTailSignature 和 PBP.paperTailSymbol](../lean/blueprint/src/chapters/tail.tex)。
[新旧标记对照](../lean/CombUnipotent/MYD/StandaloneLift.lean) 覆盖实际下降链和分裂项，
[整系数循环群的同构](../lean/CombUnipotent/MYD/CycleTransport.lean) 说明系数和循环相等性保留。
新旧循环的[精确相等条件](../lean/CombUnipotent/MYD/LegacyCycleEquality.lean)为
$B^\pm$ 中对所有 $j\ge0$ 有 $r_{8j+2}=r_{8j+7}$，M 中有 $r_{8j+1}=r_{8j+6}$，
C、D 无附加条件。行长末尾补零。条件不成立时，带标记的支集不交。
这个比较适用于[从空缓存或正确缓存出发的顺序调用](../lean/CombUnipotent/MYD/LegacyBatch.lean)。

`compute_AC` 使用特殊形状上的涂色，选择集另行下降。Counting 中按不同选择换形的
集合由 DualPart.family 给出，Construction 中的扩展参数由 DualPart.extended 给出。
[DualPart.computeAll](../lean/CombUnipotent/MYD/Algorithm.lean) 保留每个输入，
区分下降检查失败和成功返回空列表。Lean 检查的是写出的论文规格，
没有宣称与历史程序在任意输入上逐行等价。

进一步按[六型签名表](../lean/CombUnipotent/CountingProof/LegacyReport.lean)查原程序时，
B 型第一坐标为奇数需先交换两坐标。非空普通型输入在
[递归字典](../lean/CombUnipotent/CountingProof/LegacyDictionaryList.lean)中按所有选择枚举，
[直接读形的入口](../lean/CombUnipotent/CountingProof/LegacySpecialOutput.lean)只枚举特殊形状。
B、D 显式传入 `wp` 时，原程序将第 2、3 行这一对的零基索引 0 误读成 1。
[返回值的逐型判据](../lean/CombUnipotent/MYD/LegacyOrthogonalOutput.lean)也证明省略 `wp` 时两型均正确。
这处下标问题不影响 `compute_AC`。

全局证明进度见 [蓝图末章](../lean/blueprint/src/chapters/status.tex)。
[穷尽性证明](../lean/blueprint/src/chapters/exhaustion.tex)把非消失、参数恢复和基数上界
连接到定理 3.16(b)，并列出使用的表示论假设。

## 6. 对主定理的影响

Counting 的定理 2.27 对每个固定实群 $G$ 计数，因此仅检查
$x=y=1$ 还不够。§8.4 通过推论 8.7 和命题 10.1、10.2 使用的是固定签名下
计数对 $\wp$ 的独立性。§10.6 中修正后的公因子只依赖 $\check{\mathcal O}$，
同一分拆的所有选择都乘同一个因子。因此修正保留了命题 10.2 的归纳比较。
[Independence.lean](../lean/CombUnipotent/CountingProof/Independence.lean)
已直接证明命题 10.2 的全部四型以及 §8.4 的组合等式。证明对每个选择构造
保持有序签名的双射，B 型分别处理两个标签。四元数两型的非空选择没有贡献。
因此推论 8.7 给出的计数只需原来的因子，推论 8.7 的表示论证明另计。

Construction 的定理 2.1 断言可酉化。标记变换保留底层图、各项系数及重复与否，
而且可逆，故组合上的分离论证可以随标记一起转移。这个事实不能单独推出表示的
可酉性。原构造的参数 $\pi_\tau$ 须按修正后的 theta lifting 统一定义。
固定原标号下逐个表示的等式和 associated cycle 的具体标记，必须采用修正后的公式。
对第 12 节的酉群，另见[定理 12.5 的三盒检验](BMSZ_unitary_12_5.md)。
若采用文中 $g\otimes h$ 的作用，原递推可能得到零表示。使用光滑对偶是
该约定下的修订建议，具体表示论输入列在[条件定理](../lean/CombUnipotent/Unitary/Construction.lean)中。
积分修正改变了命题 6.12 的一般增长指数，并给命题 7.4 增加了严格不等式。
在[定理 10.9 的最后一次归纳](https://jiajunma.github.io/unipotentrepn/reader.html#thm:induction_margin)
中，行长满足 $r_1\ge r_2$，故 $D=r_1-r_2+\delta\ge\delta$，增长损失为零。
单行时源群紧，直接使用单变量估计。关于实际表示的比较还需要
[定理 10.9 所列的输入](https://jiajunma.github.io/unipotentrepn/reader.html#thm:ten_10_9)。
目前没有得到分类、穷尽性或可酉性主陈述的反例。

两篇文章在混合情形的衔接可以直接检查。先由
[标准模的两次诱导](../lean/CombUnipotent/Theory/StandardSections.lean)和 Counting (9.5)
算出整个普通块上的角色。由[块外总重数非负](../lean/CombUnipotent/Theory/DistributionPositive.lean)
推出[实际诱导的不可约性和互异性](../lean/CombUnipotent/Theory/StandardLabels.lean)。
再处理[三个限制分支](../lean/CombUnipotent/Theory/StandardModels.lean)，回到全群。
对于已给定的几何模型、标准模比较、好宇称构造及极大稳定理想识别，
[商集上的分类](../lean/CombUnipotent/Theory/StandardApplication.lean)证明参数
$(x,y)$ 对应的正是原始正规化诱导表示在 JAMS (2.2) 中的拓扑同构类。
这些输入在实际群上的构造和经典定理的使用范围见[蓝图](../lean/blueprint/src/chapters/status.tex)。
