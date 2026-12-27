# 固定形状的涂色集为什么有限

[Finiteness.lean](../CombUnipotent/Finiteness.lean) 在固定类型和左右形状后，
把每个涂色限制到左右两图的格子上，得到一对取值于有限符号集的函数。
两张图的格子集合均有限，因此这个函数空间的乘积也有限。

限制映射是单射。两组限制相等时，图内每格的符号相等。图外的值由
涂色定义固定为点，因此两组涂色函数处处相等。类型和形状已经固定，
其余证明字段由证明无关性处理。关键声明为
`PaintedYoungDiagram.restrict_injective` 和 `PBPSet.restrict_injective`。

`Finite.of_injective` 给出有限性，`Fintype.ofFinite` 提供非计算的有限类型实例。
枚举算法及其证明见[组合算法](../blueprint/src/chapters/algorithm.tex)。
