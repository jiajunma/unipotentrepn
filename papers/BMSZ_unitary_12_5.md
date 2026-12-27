# Construction §12.2，Theorem 12.5 的张量约定

依据 [JAMS 发表版](https://doi.org/10.1090/jams/1082) 第 90–92 页。
固定第 91 页的乘积 Hermitian 型、中心特征 $t\mapsto e^t$ 和普通作用
$(g,h)(v\otimes w)=gv\otimes hw$。下面对“自然同态”的解读是这一个作用。
第 91 页没有把该同态写成矩阵公式。若本意是在签名基下令第二因子按 $\bar h$ 作用，
则有另一种保留原递推的写法，见下文的比较。

## 建议的最小改动

在第 92 页 Theorem 12.5 之前的递推式中，只在非空分支把 $\pi_{\tau'}$ 换成光滑逆表示 $\pi_{\tau'}^\vee$。

$$
\pi_\tau=(\omega_{\tau,\tau'}\widehat\otimes\pi_{\tau'}^\vee)_{G_{\tau'}}.
$$

保留两个零维初值、PUP、Lemma 12.3 和 Theorem 12.5 的目标陈述。
此处与 §4 的 $J,L$ 符号问题独立。下文区分原式的反例、这个改动通过的检验和一般证明所需的表示论输入。

## 三盒检验

取 $U(2,1)$，对偶分拆 $(1,1,1)$。恰有一个涂色 $\bullet\bullet r$，
依次下降到 $sr,r,\varnothing$。群依次为
$U(2,1),\widetilde U(1,1),U(1,0),\widetilde U(0,0)$。
合法性、唯一性和下降见 [Example.lean](../lean/CombUnipotent/Fock/Example.lean)。

将连续两步用的振子表示 $X,Y$ 限制到共同的 $\widetilde U(1,1)$。
第 91 页的乘积型使它们分别来自两正一负、一正零负份标准空间。
交换第二个张量积的两个因子保持该型。原式要求连续双线性映射在这两份作用的对角子群下不变。
在合并的多项式模型中取三对正变量 $x_i,y_i$ 和一对负变量 $u,v$。记 $E_x=x\partial_x$。
这样的映射杀掉下列三算子的像。

$$
H_1=\sum E_{x_i}-E_u+1,\qquad
H_2=\sum E_{y_i}-E_v+1,\qquad
D=a\sum\partial_{x_i}\partial_{y_i}+buv,\quad b\ne0 .
$$

算子取自 [Funke–Hofmann, Appendix B, Lemma B.2](https://www.maths.dur.ac.uk/users/jens.funke/unisingular-last.pdf#page=42)
的 $r=s=1$ 情形。前两式除以 $2i$，最后一式可取 $a=-4\lambda,b=-1/\lambda$。
两份正负数之差都是一，故两个半迹相加为一。微分公式及多项式在光滑向量中的稠密性是外部输入。

若单项式缺少 $u$ 或 $v$，相应权严格为正。其余写成 $uvM$，利用 $DM$ 将取值归结到
$u$ 次数更低的项，所以所有单项式上的取值都为零。
设下、上两步的商映射为 $r_0,q$。固定下层任意向量 $z$，
$(x,y)\mapsto q(x\otimes r_0(y\otimes z))$ 正是这样的映射。
连续性、纯张量张成空间的稠密性和两次满射性给出最终商为零。
因此原式在这个输入上不能取值于所列不可约表示集合。

改用光滑逆表示后，零维特征相消。下一个商由圆群权重为零的真空系数检测为非零。
再限制到共同的中间群，$X$ 分解为 $Y$ 及一对互为共轭的因子。
收缩后一对得到连续等变满射 $B:X\to Y$。若下层商 $P$ 非零，
可取下层向量 $z$ 使得
$(x,d)\mapsto\langle r_0(Bx\otimes z),d\rangle$ 在 $X\times P^\vee$ 上非零。
它连续且不变，故修订后的上层商非零。这一步另用振子表示的正交直和分解、光滑对偶的分离性和完备投射张量积的延拓性质。

上述依赖列在 [LocalAssumptions.lean](../lean/CombUnipotent/LocalAssumptions.lean) 的
`unitaryTensors`、`unitaryDuals`、`unitaryJacobi`、`unitarySum` 四项。
其中 `unitaryFock` 已由 [Jacobi 协变性与实曲线求导](../lean/CombUnipotent/Fock/CovariantRealization.lean)
推出。所用的稠密多项式模型、辛李代数作用和实际群作用与微分的相容性仍是输入。
[两种递推的比较](../lean/CombUnipotent/Fock/Scope.lean) 不以任何一次提升的非零性为假设。

## 若“自然同态”采用共轭下层作用

取签名基下的 $\theta(h)=\bar h$，在行列式平方根盖上取
$\theta(h,z)=(\bar h,\bar z)$。它固定覆盖核。两种[张量作用](../lean/CombUnipotent/Fock/CovariantTensor.lean)
都保持第 91 页的乘积型，故单由保型不能区分它们。在 $U(1,1)$ 上取
$h=i\,1_2$，两种作用的第二因子分别为 $i\,1_2$ 与 $-i\,1_2$，切换盖的分支无法改变这一差别。

对递推中实际出现的下层表示 $P$，需要 MVW 同构
$E:P\longrightarrow P^\vee$，它是复线性拓扑同构且满足
$E P(h)=P^\vee(\theta h) E$。此时可以明确指定 $g\otimes\bar h$ 的作用并保留原递推。
的确，$1\widehat\otimes E$ 将共轭约定下的对角作用变成
$\omega(g,\theta h)\widehat\otimes P^\vee(\theta h)$。
由于 $\theta$ 满射，令 $h$ 取遍小群时产生的闭关系子空间正好等于普通作用配光滑逆表示的闭关系子空间。
于是两种 Hausdorff 商等变同构，逐步归纳得到同一递推结果。见
[闭关系与张量延拓](../lean/CombUnipotent/Fock/CovariantTransfer.lean)
以及[对所有涂色的比较](../lean/CombUnipotent/Fock/CovariantConvention.lean)。
这里只须另用普通酉群的 MVW 定理。对真表示，先扭去相位字符使之下降到普通群；
因相位在 $\theta$ 下变为其逆，把普通群的同构拉回去即得所需同构。Lean 已核对
[下降及对偶](../lean/CombUnipotent/Fock/OppositionDual.lean) 和
[这一约定下的定理 12.5](../lean/CombUnipotent/Fock/OppositionCount.lean)。
普通张量下的三盒反例不使用 MVW。

## 一般签名图的计算

记两次反线性收缩为 $A,B$，两端算子为 $T=AB,N=BA$。
由[迹公式](../lean/CombUnipotent/Unitary/MomentTrace.lean)，两个矩映射在普通张量作用下同号。
若大端列长为 $(a,x)$，小端维数为 $\sum x_i$，则 $B$ 满射，
$Q(T^{j+1}u,v)=R(Bv,N^j Bu)$。因此在 $N$ 处读到的图正好删去一列。
在 $-N$ 处读图时，恰好要交换每个偶数行长的正负重数。
[反向构造](../lean/CombUnipotent/Unitary/IncidenceCriterion.lean) 也已验证。
有关振子约定与删列方向的区别，参见 [Trapa, Remark 2.4 与 Conjecture 2.5](https://www.math.utah.edu/~ptrapa/dub10.pdf#page=11)。

按修订约定，每个合法涂色对应唯一一条逐步满足矩映射关系的签名图路径，得到 Counting 的双射。
按原约定，在深度模四为二或三处交换幂型的两项。
[精确判据](../lean/CombUnipotent/Unitary/TowerDefect.lean) 给出路径何时存在。
例如行长至少为三、两种符号重数不等的矩形图均无此路径。
到这里为止是轨道计算。三盒例子有上面的独立 Fock 证明。下面说明在一般情形下如何从路径判定商是否为零。

## 从矩阵到光滑商

在固定的 Hermitian 空间上，[共轭分类](../lean/CombUnipotent/Unitary/NilpotentClass.lean)
给出有相同签名图的两个自伴幂零算子之间的等距同构。
所以相邻两步可以在中间群用[同一个矩阵](../lean/CombUnipotent/Unitary/MatrixPath.lean)。
设 $Q,R$ 分别为大端和小端的型，在第一变量线性。取小端签名基下的共轭 $j$，
在 Hom 模型用大端型 $-iQ$ 和小端型 $R$。令 $F=Aj$，则 $F^*=ijB$，并且

$$
FF^*=iT,\qquad F^*F=j(-iN)j,\qquad
\operatorname{tr}_{\mathbb R}(F_z^* F_w)=2\operatorname{Im}_{\mathbb R}(Q\otimes R)(z,w).
$$

这里虚部取实坐标。Heisenberg 群律中的半迹因此正好给出第 91 页的中心项。
小群作用经 $h\mapsto jhj$ 传到 Hom 模型。见
[坐标](../lean/CombUnipotent/Unitary/HomCoordinates.lean)、
[实迹](../lean/CombUnipotent/Unitary/RealTrace.lean)、
[等变性](../lean/CombUnipotent/Unitary/HomEquivalence.lean) 和
[满秩判据](../lean/CombUnipotent/Unitary/MaximalIff.lean)。

把实际张量进去的小群表示记为 $Y$。在同型商记号中输入为 $Y^\vee$。
按 [Gómez–Zhu, Theorem 1.1](https://arxiv.org/pdf/1302.3744#page=4)，
全提升在 $iT$ 处的广义 Whittaker 模型对应于 $Y$ 在 $-iN$ 处的模型。
修订式中 $Y=\pi_{\tau'}^\vee$。下层酉性和两个共轭线性同构将
$\pi_{\tau'}$ 在 $iN$ 处的非零检验送到所需的检验，由此推出上层非零。
这里没有假设实群 Whittaker 模型的维数等于关联循环重数。

重数另用 [Zhu, Proposition 4.4 及 Remark 4.9](https://arxiv.org/pdf/1802.01774#page=21)
的关联特征上界。这里还用到光滑全提升的有限向量构成代数提升的商。以 Jordan 串的生成端标记行，
写 $\sigma$ 为偶数长度行换号，$\partial$ 为删列。大端紧群轨道 $F$
至多由小端的 $\sigma\partial F$ 贡献，[紧群矩映射](../lean/CombUnipotent/Unitary/CompactMoment.lean)
中的转置即给出这个 $\sigma$。取逆表示时又有一个转置，二者抵消。
下层的重数一因此给出指定单轨道的上界。用无穷小特征转移和轨道闭包界，
每个不可约成分在顶层都有贡献。加性和非零性遂给出不可约性及准确的循环。
最后应用极大本原理想判据和第 90 页的好宇称酉性，完成递推。
好宇称酉性本身已另行归约到普通酉群的 weakly fair 定理和逐图几何模型。

所有表示论输入列在 [LiftInputs.lean](../lean/CombUnipotent/Unitary/LiftInputs.lean)，
通过上述假设类统一调用。其中包括从零维出发的初始情形，以及光滑商的有限向量和代数提升的比较。
[递推](../lean/CombUnipotent/Unitary/Recursion.lean) 得到的顶层循环区分涂色。
在 Counting 和 Construction 取同一表示包的条件下，Counting (7.11) 给出满射，
见 [Theorem 12.5](../lean/CombUnipotent/Unitary/Construction.lean)。

## 原式的适用范围

记 $E_i$ 为长 $i+1$ 的行的正负重数对，$s_i(E)$ 为删去 $i$ 列后的签名，
$\bar p$ 表示交换两个分量。给定上述表示论输入，原式的商非零当且仅当

$$
\overline{s_{i+2}(E)}\ \le\ E_i+s_{i+2}(E)\qquad(i\ge0)
$$

逐分量成立。非零商迫使下层非零。由上界和路径唯一性，每层都有唯一顶层轨道且重数为一。
反过来，若有原式的路径，设小端路径矩阵为 $N$，则普通张量给出的矩阵对为 $T,-N$。
此时转移所需的正是原式小端在 $iN$ 处的非零检验。
详见 [必要性](../lean/CombUnipotent/Unitary/PrintedRank.lean)、
[充分性](../lean/CombUnipotent/Unitary/PrintedTest.lean) 和
[双射判据](../lean/CombUnipotent/Unitary/PrintedBijection.lean)。

## 结论的范围

在普通张量作用下，三盒例子影响第 92 页具体递推映射的良定义性。它没有给出 Counting 的计数、
抽象表示的酉性或其他类型主定理的反例。上述一般结论是对明确列出的经典结果的归约。
在[主定理对任一固定签名的证明](../lean/CombUnipotent/Theory/TypeAPacketLocal.lean)中，
先由中心作用、关联簇界与逐图的顶维支撑确定好宇称表示包，再由普通酉群的
weakly fair 定理和非零同态得到正定形式。这个证明不依赖第 92 页的递推。
[逐图比较与仍需的输入](../lean/blueprint/src/chapters/type_a_columns.tex)列出了适用范围。
