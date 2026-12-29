# 论文原文与 Lean 对照

**先读适用条件。** [目录底表](entries.tsv) 中每行给出原文编号、状态、待办、外部输入、勘误、blueprint 标签、命题内容和已证范围。[页码表](headings.tsv) 列出两篇论文的全部编号。A 指 [Construction and unitarity](../../../papers/BMSZ_construction_unitarity.pdf) 的 JAMS 发表版，C 指 [Counting and reduction](../../../papers/BMSZ_counting_reduction_v4.pdf) 的 v4。A-A.3 表示前者附录定理 A.3。按命题起始页定位。A-2.4 与 A-3.16 等重述各占一个原文编号。

|编号|定理|命题|引理|推论|结果小计|其余编号|合计|
|---|---:|---:|---:|---:|---:|---:|---:|
|A|18|30|62|1|111|28|139|
|C|12|39|34|7|92|54|146|
|合计|30|69|96|8|203|82|285|

## 证据怎么读

- **P** 表示在指明的数学表述下已有证明。修订行只对修订后的范围计数。**E** 表示原文引用的结果在本库也有证明。
- **H** 表示 Lean 证明了一条有实质前提的推论。**F** 表示只证了部分方向、部分对象或替代引理。**S** 表示只有命题接口。**N** 表示尚未定位到相应形式化。
- 对作为外部结果引用的条目，**Y** 表示有部分或有条件的实现，**T** 表示只登记了陈述，**X** 表示尚未找到陈述。跨论文的引用若指向本项目研究对象，仍要跟进该对象。
- **D** 表示有定义或等价编码，**R** 表示只作读者索引。例子、猜想和假设不计作已证定理。尚未找到的项允许由更精确的证据改判。
- 例如 `thm:paper_2_1@theorem_2_1` 指 [blueprint 标签](https://jiajunma.github.io/unipotentrepn/reader.html#thm:paper_2_1) 内指定的声明。仅列标签时应连同该条的整组声明和前提阅读。投影字段、形式化陈述、带输入模型的定理都不能当作无条件实现。
- [外部输入类](../../CombUnipotent/LocalAssumptions.lean) 记录指定索引上的数学前提。即使仅用标准内核公理，一个定理仍可能有这个类、普通参数、模型字段或空索引。输入栏给出需要查验的理论方向，不能据此推断某条证明必经某个字段。

## 勘误索引

以[勘误](../../../papers/BMSZ_correction.pdf)和[积分估计](../../../papers/BMSZ_estimates.tex)为准。编号映射到受影响的调用处，也包括不必改动的原式。

|编号|查验重点|
|---|---|
|A01|D 型下降须查整段。A-3.14 的改动修复 A-3.15(b)、A-2.4(b) 与 A-5.2 的单射，参数集不变。|
|A02|保留 J、L、(4.10)、(4.13)、(6.3)。改 Hom 上的形式、极化、目标真空特征及 A-8.21 竖箭头。|
|A03|A-6.8 有混合项。D＝μ＋N−ν′，L(D)＝max(δ−D,0)。A-6.12 的输出扣 L(D)。A-6.13 单查零伙伴。|
|A04|E＝N′＋N″−2ν。A-7.4 要 D、E 为正且和大于 δ。A-7.10 用 ṗ/2。A-7.11 区分普通与超收敛。A-10.6 同时用两种行列式扭转。|
|A05|(9.1)、(9.29)、(9.31)、(9.32) 的形式与标记约定，连同 (11.10)、(11.25) 的指数。|
|A06|(9.35) 后复轨道分组互换两种四元数型，(9.37) 末行改最后一对并保留系数 2。|
|A07|A-11.10 在 r₂＝r₃＞0 时补 r₃＞r₅。A-11.13 的应用满足该条件。|
|A08|A-12.5 取共轭第二嵌入或普通张量加光滑对偶。|
|A09|附录 §A.2 取 d＝max(dim ker X₀−dim E,0)。|
|C01|一般无穷小特征保留稳定子固定维数。特殊参数上才按相应分支计算去权。|

## 定位后续工作

- P0 先补主证明真正调用的量词及输入。AN 处理单、双积分，DB 处理倍群及退化主系列，CY 处理正则矩映射和圈，WF 处理波前诱导，PA 处理好奇偶主入口，CT 处理带权计数，MI 处理全群及混合归约。
- P1 跟进 AH 的振子模型、GE 的稳定子和轨道几何、TY 的 A 型。P2 的 RF 用于 A-2.2 的一般实形，EE 单列图例核验。
- 输入缩写中 HC、HOWE、DPS 指实群结构和 Harish-Chandra 理论、Howe 对应、退化主系列。CW、OSC、PAR、CLIFF 分别指光滑表示范畴、振子、抛物诱导、Clifford 理论。CELL、PRIM、FILT、BUNDLE、SV、AG 指胞腔与计数、原始理想、好滤过、齐性丛、Schmid–Vilonen、代数几何。MODEL 指必须构造的具体模型，TYPEA 与 RF 分别指 A 型及一般实形的额外定理。

## 重建编号表

在 Lean 项目下运行，集群上使用已装入本地工具链的 Slurm 节点。两种文本提取各自保留分页，同页同编号、同种类的重复行只取首次。四个跨页引文在程序中显式排除。程序检查编号顺序、分类和页码相同。数学内容由逐条审阅确定。

```bash
work=$(mktemp -d)
for mode in layout raw
do
  pdftotext "-$mode" ../papers/BMSZ_construction_unitarity.pdf "$work/A.$mode"
  pdftotext "-$mode" ../papers/BMSZ_counting_reduction_v4.pdf "$work/C.$mode"
done
lean --run blueprint/papers/Headings.lean "$work"/{A.layout,A.raw,C.layout,C.raw} "$work/result.tsv"
diff -u blueprint/papers/headings.tsv "$work/result.tsv"
```

PDF 的 SHA-256 分别为

- A `7e8ca1d514d59edce5699dc156dda47280839637f5d0b2c18651d68b1ffda1c9`
- C `1394994203fb811e0be4927614fd776945c8b47de46094a8ad1ea47828ba5e8f`
