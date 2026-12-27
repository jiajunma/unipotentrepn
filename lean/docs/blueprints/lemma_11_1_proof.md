# 引理 11.1 的首项与双射

[OrthogonalBase.lean](../../CombUnipotent/MYD/OrthogonalBase.lean) 中
`DualPart.lemma_11_1_a` 和 `DualPart.lemma_11_1_b` 证明了 JAMS 第 75 页的完整陈述。
输入条件取 BV 对偶 $\mathcal O$ 的首行长。记 $\lambda=\check{\mathcal O}$。
`bd_zero_columns` 和 `bd_one_column` 给出全部情形。

| 型 | $\lambda$ | $r_1(\mathcal O)$ | $\lvert\mathcal O\rvert$ |
|---|---|---|---|
| D | $\varnothing$ | 0 | 0 |
| B | $\varnothing$ | 1 | 1 |
| B | $(2k),\ k>0$ | 1 | $2k+1$ |
| D | $(2k+1,1),\ k\ge0$ | 1 | $2k+2$ |

首行长为 1 时选择集为空，下降图的深度为零。`signedFirstBD` 从实际循环读出
加上行列式扭转的首标记。先消去行列式位，恢复原签名与涂色位，再用命题 3.15(b)
从同一个空下降图恢复涂色。D 型零维的空表对应零行函数，只适用第 (a) 部分。

## 递归基与提升

$B^+$、$B^-$ 的基分别为 $[(1,0)]$ 和 $[(0,-1)]$，$C,D,M$ 的基都是空图。

提升到 $D$ 时取 $C$ 的空图，提升到 $B^\pm$ 时取 $M$ 的空图。
空图的总签名和首列签名都为零。给定 $p,q\ge0$，提升就添上 $(p,q)$。
正交群一侧的扭转只在 $\varepsilon_\tau=1$ 时改变第二个符号，所以结果为
$[(p,(-1)^{\varepsilon_\tau}q)]$。见
[递归基与单步公式](../../blueprint/src/chapters/main_bijection.tex)。
源循环的条件由 `BDParam.column_base` 证明。

## D 型的单列族

设 $k>0$，对偶分拆为 $(2k-1,1)$。首个候选行对的差为 $1$，后续差都为零，
故选择集为空。左图只有高为 $k$ 的一列，右图为空。下降给出空的 $C$ 型涂色。

[AlgorithmTail.lean](../../CombUnipotent/MYD/AlgorithmTail.lean) 中的
`signedColumnD_bijective` 证明以下映射为双射，其中 $e\in\mathbb Z/2\mathbb Z$。

$$
(\tau,e)\longmapsto (-1)^e(p_\tau,(-1)^{\varepsilon_\tau}q_\tau),
\qquad |a|+|b|=2k\quad\text{对像 }(a,b).
$$

两个绝对值恢复签名。若两坐标均非零，两个符号就确定 $e$ 与 $\varepsilon_\tau$。
若有一个坐标为零，由于 $d$ 对签名贡献 $(1,1)$，涂色中没有 $d$，
故 $\varepsilon_\tau=1$，非零坐标确定 $e$。现在签名、$\varepsilon_\tau$
和空的下降图共同恢复涂色，得到单射。计数递推给出 $4k$ 个涂色。
添上 $e$ 后，定义域和目标的基数同为 $8k$，所以映射满射。

## B 型的空对偶分拆

两种标签分别贡献 $(1,0)$ 和 $(0,-1)$，附加符号 $e$ 允许同时取负。
四个像互异且穷尽 $|a|+|b|=1$ 的整点。见 `signedEmptyB_bijective` 和
[带标签蓝图](../../blueprint/src/chapters/algorithm_tail.tex)。

## B 型的所有单列轨道

给定 $|a|+|b|=2k+1$。若 $a=0$，取尾类 $s$。若 $ab>0$，取尾类 $d$。
其余情形取尾类 $\{r,c\}$。`single_signs` 证明符号位可以选取，
`bd_one_B` 给出签名 $(|a|,|b|)$ 的原像。`preimage_one_B` 把两者合并。
两个 B 标签都属于定义域。这一论证也覆盖 $k=0$。

## 全 1 分拆为什么不能用来证明双射

旧文件 [Lemma11_1_b.lean](../../CombUnipotent/MYD/Lemma11_1_b.lean)
证明了 $\lambda=(1^{2m+2})$ 的基数等式。`bvCols_ones_D` 给出 BV 对偶的列高
$(2,1^{2m})$。若 $m>0$，首标记的绝对值之和为 $c_1-c_2=1$，
所需总量为 $2m+2$。`signed_ones_D_outside` 证明所有实际循环项和两种符号位都不满足
目标条件。这是旧形式化的范围错误，论文引理 11.1 的陈述成立。
