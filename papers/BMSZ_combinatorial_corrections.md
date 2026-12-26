# 两篇 BMSZ 论文的组合勘误及形式化对照

Construction 的页码、式号和定理编号以 [JAMS 发表版](https://doi.org/10.1090/jams/1082)
为准，2026 年 9 月 21 日在线发表，正文页码从 1 起。Counting 仍以
[Counting and reduction v4](BMSZ_counting_reduction_v4.pdf) 为准。
[蓝图 PDF](../docs/blueprint.pdf) 与 [可按标签阅读的蓝图](https://jiajunma.github.io/unipotentrepn/reader.html)
使用相同的 TeX 源文件。
可直接阅读[两页勘误](BMSZ_correction.pdf)（[TeX](BMSZ_correction.tex)）。第二页也可单独下载为
[积分勘误](BMSZ_integral_correction.pdf)（[正文 TeX](BMSZ_estimates.tex)）。

| 位置 | 保留的约定 | 改动 |
|---|---|---|
| JAMS 页 19、76，定义 3.14、§11.2，Counting §10.5 | D 型例外的改色位置和颜色 | 调用引理 3.12 及定义尾列时，要求 $P(i,1)\in\{r,d\}$ 对 $c_2(\iota)\le i\le c_1(\iota)$ 都成立，与 Counting §10.4(a) 一致 |
| JAMS 页 24–25，(4.10) 后、(4.11)–(4.12) | 引理 4.1 的 $J,L$、(4.10) 的双线性伴随、$J_W,L_W$、(4.13) | Hom 上的形式乘 $d$，湮灭空间取 $-i$，两条交换式的符号随之反转 |
| JAMS 页 26–27、58，引理 4.3、§4.3、引理 8.21 | 页 32–33 的中心特征 $e^{it}$ 和 (6.3)，页 59 引理 8.23 的微分恒等式 | 像空间特征值取 $-id\lambda$，目标侧角色取逆，中间竖箭头取 $iL_W$ |
| JAMS 页 60，(9.1) 后 | 第四条正定归一化 | 删除“前三条推出 Hermitian 性”的断言 |
| JAMS 页 66，(9.29) 前 | 页 65 的带标记截断 (9.26) | 直接对非负行数定义截断，越界给零，删去“一般可经 (9.27) 下降”的断言。页 71 命题 10.5(b) 合并两项 |
| JAMS 页 66，(9.31) 前 | 截断下标和 $T$ 的指数 | 增广参数末项改为 $(\delta,\delta)$。总签名和首列签名各减一次截断量。好下降时 $\delta=0$ |
| JAMS 页 67，(9.32) | 页 63–64 的 (9.16)、(9.31) 中的指数、截断条件 | 仅 $B\to M$ 的指数改为 $(p'-q'+1)/2$ |
| JAMS 页 68，(9.35) 后 | (9.36)、(9.37) 的实型分组 | 仅在复轨道的两张三列表内互换 $C^*,D^*$ |
| JAMS 页 68，(9.37) 最后一行 | 系数 2、截断下标和 $(1,1)$ | 最后一对中的两个数改成 $(-1-\delta_0)/2$ |
| JAMS 页 77，(11.10) | (11.11)–(11.14) 的运算次序 | B 型删去额外的 $+1$，与 D 型同为 $(p_t-q_t)/2$ |
| JAMS 页 80–81，引理 11.10 | 严格分支和等行分支的推导 | 若 $r_2=r_3>0$，增加假设 $r_3>r_5$。页 82 引理 11.13 已满足 |
| JAMS 页 84，(11.25) | $C$ 的指数，两支都用截断前的签名 | $M$ 同步使用 (9.32) 的 $(p'-q'+1)/2$ |
| JAMS 页 94，附录 A.2，(A.6) 后 | $V_S$ 的定义和 A.7 的参数 | 统一写 $\dim V_S=\max(\dim\ker X_0-\dim E,0)$ |
| Counting §6.1，页 40–42 | (6.4)–(6.7) 的取向和 (6.13) 的直和 | 在 (6.4) 前把顶次配对写成 $\det[\langle u_i,v_{m+1-j}\rangle]$，$m=\dim V$。原式在 $m=2n$、$n$ 奇数时给 (6.7) 的取向自配对 $-1$ |
| Counting §6.2，页 43–44 | (6.14)–(6.18) 及所有计数 | (6.15) 后 $A^{\mathbb R}$ 的坏行沿用原秩的奇偶性。两张格陪集表的首项都加上 $n$ 奇的 $\widetilde A$ |
| Counting 命题 8.2，页 53 | $D$ 型整项在最后限制到 $W'_{n_g}$ | 把 $W'_c$ 改为 $W_c$ |
| Counting §8.2，页 54 | 命题 8.1、8.2 的求和指标 | 在 $(c,d)$ 的取值范围中加 $n_b-c-d\le 2t$ |
| Counting §§8.1–8.4 | (6.5)、(6.7)、(8.2)、(8.4)、(8.8) 和 (8.10) | 命题 8.1、8.2 及 (8.16) 中直接诱导到 $W'$ 时，将 $H_t$ 的嵌入用 $(1,-1)^t$ 共轭。$|\sigma|=t>0$ 时，以该嵌入下含 $\eta$ 的分量定义 I。零秩取平凡表示。(8.5) 选非负坐标，只在对角时使用 |
| Counting 定义 8.5，页 57–58 | (8.6)、(8.7) 和两侧允许的颜色 | 补上定义 2.24(1) 的条件，即两图的圆点格集合相同 |
| Counting 命题 8.6 证明，页 59 | $D^*$ 型坏部分的 Weyl 群及其诱导 | 取 $\widetilde\tau_b=(\tau_{L,b},\tau_{R,b})$。按命题 8.1 取 $C_b=\operatorname{Ind}_{H_{n_b/2}}^{W'_{n_b}}\eta$，删去其后的限制 |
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

## 2. 尾列的最小修订

Counting §10.5 中 $k$ 由前两行决定。选中 $(2,3)$ 后，(8.9) 把两列交换，
截取高度也要跟着换列。B 型总取 $r_2/2$，D 型总取 $\max(0,(r_2-1)/2)$。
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

**引理 11.10 的适用范围。** D 型 $\check{\mathcal O}=(1^6)$，左图一行
分别为 $rdd,rcd$，右图空。两个输入的签名同为 $(4,2)$，$\varepsilon=1$，
循环同为系数一的 $[(1,0),(0,0),(0,0),(0,0),(1,0)]$，正截断也非零。
尾签名却为 $(2,0)$ 和 $(1,1)$。
[BalancedCollision.lean](../lean/CombUnipotent/MYD/BalancedCollision.lean)
逐步核验两条下降链和循环。此例每列只有一格，整段判据和端点判据一致。
等行分支在双下降后调用引理 11.9，需要原图的 $r_3>r_5$。
[Crossing.lean](../lean/CombUnipotent/MYD/Crossing.lean) 证明引理 11.9，
[TailRecovery.lean](../lean/CombUnipotent/MYD/TailRecovery.lean)
证明增加上述条件的引理 11.10。唯一引用它的引理 11.13 已假设
quasi-distinguished，因而不出现正的 $r_2=r_3$。
命题 4.12 和 4.13 的组合结论对一般输入仍成立。

## 3. 按签名计数

**两种奇数秩。** 长 $d$ 的串上 $2\lambda$ 的坐标为 $d-1-2j$。
对 $\widetilde A$ 的奇数秩，坏行长为奇数，故 $\Lambda_b$ 取整，
$\Lambda_g$ 取半整。此时 $n_g$ 偶，$n_b$ 奇，(6.17) 已排除这一支。
对 $\mathrm{GL}_3(\mathbb R)$ 的 $(2,1)$，坏行 $(2)$ 在秩二若重新
判断会变成好行。保留原秩下的名称即可，命题 7.1 的两个因子用同一公式。
见 [WeightCoset.lean](../lean/CombUnipotent/CountingProof/WeightCoset.lean)。

**B 型 Cartan 参数。** 取 $\mathrm{SO}(3,2)$ 和 $\check{\mathcal O}=(1^4)$。
这时 $n_b=2$，原文允许 $t=a=c=d=0$，会给出 $t_1=1,t_2=-1$。
加上 $n_b-c-d\le 2t$ 恰好保证两个指数非负。逆向由
$t=t_1+t_2$ 和 $a=c+d+a_g$ 恢复原参数，见
[CartanB.lean](../lean/CombUnipotent/CountingProof/CartanB.lean)。

**页 53 的撇号。** 对 $\mathrm{SO}(n,n)$，$n>0$，取对偶零轨道 $(1^{2n})$。
(8.9) 给出单行和空图，对应平凡表示。命题 8.2 中 $r=s$。
由 Frobenius 互反，限制到 $W'_n$ 后平凡表示的重数是限制前平凡字符与
变号字符重数之和。前者要求 $t=0$ 且 $r=s\le1$，一共
$(n+1)+(n-1)=2n$ 项。后者在原文的 $t=r=s=d=0,c=n$ 那一项又出现一次。
把 $W'_c$ 改为 $W_c$ 即去掉多出的一次，此时 $c,d$ 两个颜色块都允许独立变号。
见 [OrthogonalTerm.lean](../lean/CombUnipotent/Specht/OrthogonalTerm.lean)
和 [OrthogonalSplit.lean](../lean/CombUnipotent/Specht/OrthogonalSplit.lean)。
例如 $D_4$ 原式给 9，修正后给 8，与涂色程序的 8 一致。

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

在 $D^*$ 型，$\mathcal O'_b$ 是 (2.11) 中 $\mathrm{GL}_{n_b}$ 的轨道，
有 $n_b$ 格。页 59 将此图重复两次，总格数为 $2n_b$。
按 (8.6)、(8.7) 各列高度减半后，两个分图相等，总格数恰为 $n_b$。
例如 $(3,2,2,1)$ 有 $n_b=2$，两张图各一格。
见 [WeylRanks.lean](../lean/CombUnipotent/CountingProof/WeylRanks.lean)。

同页定义 $C_b$ 时须直接诱导到 $W'_{n_b}$。若先诱导到 $W_{n_b}$ 再限制，
则因 $H_{n_b/2}\subset W'_{n_b}$，变号字符在诱导子群上恒为 1。
当 $n_b>0$ 时，对角表示的整个限制给出的重数就从 1 变成了 2。
见 [EvenInduction.lean](../lean/CombUnipotent/Specht/EvenInduction.lean)。

**好奇偶部分。**

令 $r_i=r_i(\check{\mathcal O})$，$k=(r_1-r_2)/2+1$。
命题 10.9 中的对角平移对应 $(xy)^z$。去掉前两行，总次数相差 $r_1+r_2$。
尾多项式总次数为 $2k$。因此 $2z+2k=r_1+r_2$ 唯一给出 $z=r_2-1$。
这与两次下降中 D 型的 $2c_1(Q)$ 及 B 型的 $2c_1(P)-1$ 一致，
这里 $P,Q$ 指特殊形状上的两张图。印刷式 (a) 和 (b) 分别使用
$c_1(\check{\mathcal O})$ 和 $c_1(\check{\mathcal O})-1$。

| 输入，空选择 | 单项式 | 实际涂色 | 印刷式 | 修正后 |
|---|---|---:|---:|---:|
| $B[2,2]$，合并两个标签 | $x^4 y$ | 1 | 0 | 1 |
| $D[1,1]$ | $x^2$ | 1 | 0 | 1 |

[SignatureCounts.lean](../lean/CombUnipotent/CountingProof/SignatureCounts.lean)
证明次数约束，验证这些输入的全系数，并证明在 $(1,1)$ 处还原原数值递推。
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

## 4. 轨道诱导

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

原实现 theta_lift_ils 的 B 到 M 三处分支使用旧指数，原 compute_tail_signature
只算列高差的原始权和。后者没有参与 countPBP 和 compute_AC 的递归，现已删除。
完整的尾部签名和末格用 [PBP.paperTailSignature 和 PBP.paperTailSymbol](../lean/blueprint/src/chapters/tail.tex)。
[新旧标记对照](../lean/CombUnipotent/MYD/StandaloneLift.lean) 覆盖实际下降链和分裂项，
[整系数循环群的同构](../lean/CombUnipotent/MYD/CycleTransport.lean) 说明系数和循环相等性保留。
compute_AC 使用特殊形状上的涂色，选择集另行下降。Counting 中按不同选择换形的
集合由 DualPart.family 给出，Construction 中的扩展参数由 DualPart.extended 给出。
[DualPart.computeAll](../lean/CombUnipotent/MYD/Algorithm.lean) 保留每个输入，
区分下降检查失败和成功返回空列表。Lean 检查的是写出的论文规格，
没有宣称与历史程序在任意输入上逐行等价。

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
现有检查未发现需要改变分类、穷尽性或可酉性主陈述的理由。
