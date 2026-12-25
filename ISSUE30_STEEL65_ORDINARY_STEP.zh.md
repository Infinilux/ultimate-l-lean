# Issue #30 · Steel 6.5：在真正的普通 Lévy 偏序上进行一次相容延长

接 `ISSUE30_STEEL65_ABSORB_PREFIX.zh.md`。主入口 `SmallFactor.ordinary_step`。固定上一节的同一个 G，u<v<t；L=W_t，κ=u.height，α<κ。给定 L 中普通 Col(ω,<α) 偏序、环境中精确落在此偏序上的 L-泛型 H，以及 H 的一张按 G∩Q_u 读的 W 表。严格推出：

* β=κ+1<v.height。在 L 内为真正的有限部分函数 Col(ω,<β) 构造偏序 Pβ，在环境中构造一份 H′⊆Pβ。它是 L-泛型，并且对**所有环境对象** p，有 p∈H ↔ p∈Pα 且 p∈H′。
* H′ 本身有 W 内按 G∩Q_v 读的表。因此并非另开扩张选择一份无法回收的泛型。
* 对任意 A∈L 和环境中的 x⊆A，若 x 有 W 中按 G∩Q_u 读的表，则 x 也有 W 中按 H′ 读的表。量词顺序是先同一 H′，再所有 x。不仅能装下一个点，也没有分别替换前缀。

核心步骤：

1. `Realized.push` 和 `Realized.product` 在同一个高塔扩张 E 中构造滤子的稠密推前与乘积。检查映射两边的推前严格交换；检查偏序的编码可不同，但条目必须相同。
2. `realized_tail` 用已有 `ordinary_whole_tail_dense` 把上一节取得的 κ^{<ω} 滤子搬到**整个**指定区间 [α,κ+1)，保留同一 E 中的实现。没有使用外部枚举或重选独立泛型。
3. `realized_join` 用普通有限图切分、并图和真乘积，把原前缀和这一尾段拼接，证明两向限制。`TowerView.whole_interval` 把两次扩张同构与上节的满成员单射复合，得到整个低塔扩张进入这个较长的普通 Lévy 扩张。
4. `trace_filter` 对真正的 G∩Q_v 作取交，用原表读回环境中的 H′；`import_tables` 把整个低塔的子集表同时送入这一个新扩张。`levy_bound` 由真实偏序的坐标和图幂集证明对旧偏序的大小前提，不另要求调用者提供。

**尚待**：这是一整步的局部结论，不是迭代结束。还须在换背景 W_t 时保持同一原 W 的前缀判定，按实际原 W 的稠密集与 K 的实数调度整条序列，并核与 6.6 回升所指定泛型的关系。不能由局部延长直接宣称已证全长同实或 Hom*。

复核顺序（前缀 `UltimateL_WoodinIssue30`，接 ActualAbsorption）：ActualFilters、CheckedFront、RealizedTail、RealizedJoin、WholeInterval、ReturnTable、OrdinaryStep。另依赖仓库已有 `UltimateL_WoodinSmallTail`及库 `YesMetaZFC.SetTheory.Ord.Code.Parity`。Lean 4.36.0，`-DwarningAsError=true`，主入口仅标准三公理。
