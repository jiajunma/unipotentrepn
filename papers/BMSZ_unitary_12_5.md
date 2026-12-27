# Construction §12.2，Theorem 12.5 的张量约定

依据 [JAMS 发表版](https://doi.org/10.1090/jams/1082) 第 90–92 页。
固定第 91 页的乘积 Hermitian 型、中心特征 $t\mapsto e^t$ 和普通作用
$(g,h)(v\otimes w)=gv\otimes hw$。下面对“自然同态”的解读是这一个作用。
若另取同态，例如在标准签名基下令第二因子按 $\bar h$ 作用，须明确写出并另行比较。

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
`unitaryTensors`, `unitaryDuals`, `unitaryFock`, `unitarySum` 四项。
[两种递推的比较](../lean/CombUnipotent/Fock/Scope.lean) 不以任何一次提升的非零性为假设。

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
这是一条轨道结论。只有三盒例子在上面另行给出了表示为零的论证。

## 结论的范围

三盒例子影响第 92 页具体递推映射的良定义性。它没有给出 Counting 的计数、
抽象表示的酉性或其他类型主定理的反例。对所有输入，仍须将实际光滑全提升
与所计算的轨道联系起来，并证明其不可约性、属于指定包和酉性。
仅由签名图双射与三盒非零性尚不能得出这些结论。
