# BMSZb 引理 10.3 的 C 型换形

Lean 的入口是 [ShapeShiftCFull.lean](../../CombUnipotent/CountingProof/ShapeShiftCFull.lean)
中的 `shapeShiftCEquiv` 和 `card_PBPSet_C_shapeShift`。
[ShapeShiftC.lean](../../CombUnipotent/CountingProof/ShapeShiftC.lean)
保留了只编辑左边第一列的旧工具 `shapeShiftC`，其假设要求右图不动。
它的恒等特例只验证工具本身。下文给出真正改变两个形状的映射。

## 高度和坐标

设源为 $(P,Q)$，目标为 $(P',Q')$。`ShapeShiftC.Rel` 要求第一列高度满足

$$
(h_P,h_Q)=(k+1,m),\qquad (h_{P'},h_{Q'})=(m+1,k),\qquad 0\le k<m,
$$

其余各列高度分别相同。这正是 §10.2 把首对 $(1,2)$ 加入 $\wp$ 时的换形条件。
两侧高度变化量为 $m-k$，可能大于一。

以下行列一律从 **零** 起算。纸面上的 $P(c_1(\iota_\wp),1)$
是 `P.paint k 0`，新左图的末格是 $(m,0)$。旧工具 `shiftPaintP_C_concrete`
的两个参数是这两个末格的行下标。第二列与原来第一列等高意味着第二列高度为 $k+1$。

## 正向

右图缩到新形状，保留所有仍在图中的颜色，外部填默认的点。
左图按下表修改，未列出的格子保持原色。区间为空时无需填格。

| 条件 | 第一列置 $r$ 的行 | 第一列末端 | 其他修改 |
| --- | --- | --- | --- |
| (a.1) $P(k,0)\ne\bullet$，$k>0$ 且 $P(k-1,0)=c$ | $k-1\le i<m-1$ | 第 $m-1,m$ 行填 $c,d$ | 无 |
| (a.2) $P(k,0)\ne\bullet$ 的其他情况 | $k\le i<m$ | 第 $m$ 行填原来的 $P(k,0)$ | 无 |
| (b.1) $P(k,0)=\bullet$ 且 $P(k,1)=r$ | $k\le i<m$ | 第 $m$ 行填 $d$ | 将 $P(k,1)$ 从 $r$ 改为 $c$ |
| (b.2) $P(k,0)=\bullet$ 的其他情况 | $k\le i<m-1$ | 第 $m-1,m$ 行填 $c,d$ | 无 |

若 $P(k,1)=r$，由形状及行内 $r$ 唯一性可知第二列恰好高 $k+1$，
且 $P(k,0)=\bullet$。`shapeShiftCEquiv_b1` 验证了这个分支的颜色变化。

## 逆向

记 $A=P'(m-1,0)$、$B=P'(m,0)$。左图截短到高度 $k+1$，再按次序处理下列情况。

1. 若 $A=c$ 且 $k>0$、$P'(k-1,0)=r$，把 $k-1,k$ 两行首格还原成 $c,d$。
2. 若 $A=c$ 且上一条不适用，把 $(k,0)$ 还原成点。
3. 若 $A=r$、$B=d$ 且 $P'(k,1)=c$，把 $(k,0)$ 还原成点，$(k,1)$ 还原成 $r$。
4. 其余情形把 $(k,0)$ 还原成 $B$。

右图第一列补回 $k\le i<m$ 的格子。若还原后的 $P(k,0)$ 为点，
则 $Q(k,0)$ 也填点，其余补回的格子填 $s$。对应的逐格公式是
`shapeShiftCEquiv_Q` 和 `shapeShiftCEquiv_symm_Q`。

## Lean 证明

`ShapeShiftC.gridEquiv` 用 $0,1,2,3$ 表示左图的 $\bullet,r,c,d$，
用 $4$ 标识图外。左图的点决定了右图的全部颜色。具体地，点必须落在右图内，
而右图第 $j+1$ 列存在的每一行，第 $j$ 列必须为点。这两个条件保证右图每行至多一个 $s$。
左图还须满足横纵单调、横向不得重复 $r$、纵向不得重复 $c,d$。
编码和解码互逆，因此这些条件与项目的 `PBPSet .C` 公理等价。

`ShapeShiftC.patch` 只替换第一列和第二列的候选格 $(k,1)$。
源的第一列中 $c$ 若出现在末格之前，只能位于 $k-1$，其下必为 $d$。
目标第一列从第 $k$ 行起没有点，在倒数第二格之前只能是 $r$。
这些限制给出 `ShapeShiftC.up` 和 `ShapeShiftC.down` 中的分支，
使两向的合法性与逐格互逆性都能在编码中验证。最后 `shapeShiftCEquiv`
经编码等价得到两个 `PBPSet` 的双射，再用 `Fintype.card_congr` 取基数。

这里证明的是首对的换形。命题 10.2 涉及任意原始对集合，仍需相应的下降或计数论证。
