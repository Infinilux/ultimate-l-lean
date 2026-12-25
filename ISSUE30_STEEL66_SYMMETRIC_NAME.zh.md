# Issue #30 · Steel 6.6 的普通坍缩对称名称与原泛型回升

对应 Steel [Derived Models Associated to Mice](https://math.berkeley.edu/~steel/papers/dm.pdf#page=30) p.30：一旦把所需存在性编译成关于 ℝ*、b、Vλ、α 的固定一阶问题，仅需找到某一份适配泛型。这里证明的是其**齐性与实际泛型转移**，不把编译和小壳 Σ¹₁ 回升也算进去。

## 地面检查参数

任意集合结构 M 满足 ZFC，ω=w，δ 是序数且内部基数在 δ 下严格共尾（`cofinal_of_woodins` 从原 `Unbounded` 证明）。允许真正奇异的 δ，无外部良基、可数或标准 ω 假定。P 是库内普通有限部分函数方式的 Col(ω,<δ)。

* `mapped_point`、`same_coordinate`、`coordinate_size`、`prefix_stable`：**任意内部偏序自同构**把单条目条件送到单条目条件，保持同位置关系。若某个位置 ⟨ξ,n⟩ 送到 ⟨η,m⟩，同一自同构给出 ξ 到 η 的内部单射；反向同理。因此对每个**基数** κ<δ，Pκ 的条件集合双向保留。`restrict_action` 真的给出 Pκ 上的自同构，不是逐点恒等。
* `name_exists`：对所有这些基数截点，内部收集各自规范的全实数名称（关系图不许带非有序对杂项），再取并。`StarName.fixed` 证明这个特定名称不动；这里用的是**全实数集合名称**的对称性。
* `StarName.value`：真值为库中 `ProductLevy.StandardRStar`，即所有有界初段扩张实数之并。反包含用 `raise_born` 把任意旧截点的实数沿实际初段正则嵌入升到较高基数截点；没有偷换成完整扩张的全实数。
* `StarName.top_force`、`StarName.top_truth`：任意固定 FreeClosed 公式，以该名称或地面检查名称为各位置。前者把任意条件的强迫约到空条件，后者给出空条件与实际一阶真值等价。`Symmetric.fixed_truth` 将此结论用于任意两份实际全长泛型 G、H。地面参数按实际 `Gval_d`，各自 ℝ* 按上述字面成员条件；不假设两份 ℝ* 在外面相等。

## 真正有界名称：只作用于尾部

取同一基数截点 κ，A=κ×ω。一般 F 并不逐点固定 Pκ，故不能直接说一切早期名称不动。

* `mix_exists` 内部拼出低坐标来自 p、高坐标来自 q 的有限条件。`tail_action` 产生 T(p)=(p↾A)∪(F(p)↾(dom(F(p))∖A))。对每条高单点，F 和反函数仍将其送到高单点，故 T⁻¹ 就是同样操作于 F⁻¹（`TailGraph.reverse`）。T 逐点固定 Pκ，`fix_old_name` 证明任意 Pκ-名称不动。
* 若 q≤p↾A，先取 F 使 F(p) 与 q 有共同加强 v，再把 q 的低部与 v 的高部合成共同加强。`tail_move` 的自同构因此是上述 T 而非 F。`StarName.tail_force` 给出 p 与 p↾A 的全偏序强迫等价，允许所有 Pκ-名称和 ℝ*；`StarName.tail_truth` 把实际真值约到初段滤子内的强迫见证。
* `bounded_truth`、`common_extension_truth`：两份真泛型在该 Pκ 上**逐条件相同**时，构造公共初段扩张向两端的满成员单射和名称保持，允许来自该扩张的同一对象作参数。此项绝不从各自泛型就推出共同初段。

## 范围与复编

这里是 M⊨ZFC 的真实地面，不能直接把只有 KP 的小壳 W 代进来。仍需在所用有限反射片段内把具体 6.6 见证编译成一阶提问、实现小壳与外部之间所需的 Σ¹₁ 正确性，以及所用 Hom* 片段；原 N 的同一实现另计。

依赖 `WholePrefix`、仓库原模块 `UltimateL_WoodinOrdinaryLevyHomogeneous` 与 `UltimateL_WoodinProductLevyRStar`（均未修改）。新文件统一前缀 `UltimateL_WoodinIssue30`，顺序：

1. CoordinatePoint, OneCoordinate, CoordinateSize, RestrictAction
2. StarName, NameSymmetry, StarValue, OriginalGeneric
3. ConditionSplit, TailInverse, TailAction, TailMove, TailForcing, CommonPrefixTruth

Lean 4.36.0，`-DwarningAsError=true`；入口仅有三项标准公理或其子集。
