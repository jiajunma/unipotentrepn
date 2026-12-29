# 形式化任务与合并顺序

[逐条目录](entries.tsv) 给出原文页码索引、已证范围和所需输入。每个待办编号都归入下表一项。点击 issue 可查按原文编号排列的清单。完成后保留任务号及合入记录，未完成项以 GitHub 状态及目录为准。

P0 先推进主定理直接调用的积分估计、计数与归约。P1 是这些证明依赖的专题，P0 用到时优先补入。P2 用于核对背景定理和图例。HC、Howe 与退化主系列按允许的外部定理列陈述。实际群、参数范围与模型匹配须另查。

[P0 · 9 项](https://github.com/jiajunma/unipotentrepn/issues?q=is%3Aissue%20label%3AP0) ｜ [P1 · 10 项](https://github.com/jiajunma/unipotentrepn/issues?q=is%3Aissue%20label%3AP1) ｜ [P2 · 2 项](https://github.com/jiajunma/unipotentrepn/issues?q=is%3Aissue%20label%3AP2)

## 执行顺序

1. #1 已在 [32ac3f5](https://github.com/jiajunma/unipotentrepn/commit/32ac3f5) 合入并独立复核。#2 已合入 [第一次提升](https://github.com/jiajunma/unipotentrepn/commit/26165ec) 和 [两次积分的共同指数](https://github.com/jiajunma/unipotentrepn/commit/8a324bf)。
2. 组合部分依次核对 #4 的端点、#5 的诱导表示和 #21 的逐图计算。#5 是 #14 的前提。
3. 积分部分沿 #2、#3 处理同一表示上的比较。同步落实 #6、#7 及 #10 中实际调用的外部输入。
4. 计数证明按 #11、#12、#13、#14 推进，完成 #9 后接续 #15。轨道与关联圈按 #8、#16、#17 推进。
5. #18 需要 #15、#17。#19 汇集两篇论文的结果。#20 按被引用的位置逐条陈述，独立背景另列。

优先级表示对主定理的影响。每项的依赖决定先后次序。完成状态以对应 issue 和目录中的逐条证据为准。

|任务|级别|GitHub|目标|依赖|
|---|---|---|---|---|
|AT|P0|[#1](https://github.com/jiajunma/unipotentrepn/issues/1)|A-6.10 从 HC 下界推出平凡源的收敛条件|—|
|AN|P0|[#2](https://github.com/jiajunma/unipotentrepn/issues/2)|把修订后的单、双积分估计接到原文的光滑表示和同一商空间|[#1](https://github.com/jiajunma/unipotentrepn/issues/1)|
|DB|P0|[#3](https://github.com/jiajunma/unipotentrepn/issues/3)|证明倍群比较、第二次提升与弱圈等式|[#2](https://github.com/jiajunma/unipotentrepn/issues/2)|
|CT|P0|[#14](https://github.com/jiajunma/unipotentrepn/issues/14)|从带权壁特化推出六型实际表示计数|[#12](https://github.com/jiajunma/unipotentrepn/issues/12)、[#13](https://github.com/jiajunma/unipotentrepn/issues/13)、[#5](https://github.com/jiajunma/unipotentrepn/issues/5)|
|RE|P0|[#15](https://github.com/jiajunma/unipotentrepn/issues/15)|把好坏奇偶拼合和精细成分证明接到实际归一化诱导|[#14](https://github.com/jiajunma/unipotentrepn/issues/14)、[#9](https://github.com/jiajunma/unipotentrepn/issues/9)|
|CY|P0|[#16](https://github.com/jiajunma/unipotentrepn/issues/16)|闭合正则矩映射、分次模和强关联圈等式|[#8](https://github.com/jiajunma/unipotentrepn/issues/8)、[#3](https://github.com/jiajunma/unipotentrepn/issues/3)|
|WF|P0|[#17](https://github.com/jiajunma/unipotentrepn/issues/17)|把附录的诱导轨道和波前圈接到 9.5、10.5|[#8](https://github.com/jiajunma/unipotentrepn/issues/8)|
|MI|P0|[#18](https://github.com/jiajunma/unipotentrepn/issues/18)|从连通包推至全群并完成混合奇偶归约|[#15](https://github.com/jiajunma/unipotentrepn/issues/15)、[#17](https://github.com/jiajunma/unipotentrepn/issues/17)|
|PA|P0|[#19](https://github.com/jiajunma/unipotentrepn/issues/19)|在同一实群与参数上闭合 JAMS 好奇偶主定理|[#2](https://github.com/jiajunma/unipotentrepn/issues/2)、[#3](https://github.com/jiajunma/unipotentrepn/issues/3)、[#16](https://github.com/jiajunma/unipotentrepn/issues/16)、[#17](https://github.com/jiajunma/unipotentrepn/issues/17)、[#14](https://github.com/jiajunma/unipotentrepn/issues/14)、[#18](https://github.com/jiajunma/unipotentrepn/issues/18)|
|DS|P1|[#4](https://github.com/jiajunma/unipotentrepn/issues/4)|明确 Counting 10.8 的零秩起点和一次下降像|—|
|WL|P1|[#5](https://github.com/jiajunma/unipotentrepn/issues/5)|把 Counting 8.4 的提升重数装配为表示同构|—|
|FL|P1|[#6](https://github.com/jiajunma/unipotentrepn/issues/6)|从标准空间的分裂定义构造互补全迷向分量|—|
|AH|P1|[#7](https://github.com/jiajunma/unipotentrepn/issues/7)|明确 Heisenberg 表示、延拓及真空特征的经典输入|—|
|GE|P1|[#8](https://github.com/jiajunma/unipotentrepn/issues/8)|证明轨道资料、稳定子提升和附录两种诱导轨道的计算|—|
|TY|P1|[#9](https://github.com/jiajunma/unipotentrepn/issues/9)|完成 A 型 Cartan 模、酉群归约和递归酉化|—|
|WD|P1|[#10](https://github.com/jiajunma/unipotentrepn/issues/10)|证明解析偶性、主导权代表与分裂标准空间的识别|—|
|CF|P1|[#11](https://github.com/jiajunma/unipotentrepn/issues/11)|建立 Counting 3.1–3.11 的最高权格与相干族|—|
|CP|P1|[#12](https://github.com/jiajunma/unipotentrepn/issues/12)|从最高权胞腔到原始理想和轨道截取|[#11](https://github.com/jiajunma/unipotentrepn/issues/11)|
|CV|P1|[#13](https://github.com/jiajunma/unipotentrepn/issues/13)|把 Vogan 取值、Casian 单射和弱对偶落实到实群相干模|[#11](https://github.com/jiajunma/unipotentrepn/issues/11)、[#12](https://github.com/jiajunma/unipotentrepn/issues/12)|
|RF|P2|[#20](https://github.com/jiajunma/unipotentrepn/issues/20)|整理一般实形、Arthur 参数与规范商的独立引用|—|
|EE|P2|[#21](https://github.com/jiajunma/unipotentrepn/issues/21)|用 Lean 核对论文图例与递归算法的具体输出|—|
