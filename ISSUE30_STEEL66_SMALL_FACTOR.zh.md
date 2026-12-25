# Issue #30｜Steel 6.6 的同一小壳滤子、塔商和比较图

**已证的是取小壳后的构造，不是全高 6.6 或 4.4。** 对照 [Steel, *Derived models associated to mice*, pp.29–32](https://math.berkeley.edu/~steel/papers/dm.pdf#page=30) 的 Sublemma 6.6(a)、(b) 及 6.7 后回升前的小壳步骤。下文用 W、K 表示两次坍缩，不与目标中原来的 N=L(A,ℝ) 混用。

## 单入口和假设

`Steel66.small_factor` 适用于任意环境结构 M : Structure.{0}、M ⊨ ZFC。输入 M 中的 ω、Λ 为大于 ω 的极限序数、V=V_Λ、b 为可数平稳塔条件，以及 Woodin 在 Λ 下共尾。只给通常共尾性，没给后继 Woodin 共尾、预先选好的好壳、泛型、塔商、因子嵌入或更高不可达。对固定 ψ : Rt_form_m 4，先选比较需要的有限请求 R；再对每个参数包 pack 和任意额外有限反射清单 extra，构造：

* θ，H=V_θ=H_θ，内部可数初等壳 X⊆Y≺H，pack,Λ,V,b∈X，X 捕获所需的塔反链。
* 两个传递坍缩 W、K 和集合图 π:W→X、σ:K→Y、J:W→K。写 j 为 J 的逐点映射。σ∘j=π。
* M 中一份 G⊆W 和一份代表求值函数图 E，确切值域是 K。G 和 E 都是集合，不是仅由外部选择函数代替的谓词。所有子结论用同一个 j，同一对壳。

## 1. 为什么 Y 正是评价像

`WideLayer` 用共尾数预算 cf(θ)>|V_Λ| 做有限反射；这让小定义域、值落在 H 的函数本身进 H。θ 不要求不可达，也不要求 pack 的秩小于 Λ。`SupportBook` 在较高的 H_χ 取捕获壳 B，X=B∩H，同时确保 γ∈X∩Λ 时 V_γ 和它的可数子集空间都在 X。

每个 γ 取 t_γ=X∩V_γ。由 X 中函数在 t_γ 的值生成一片，`PointEvaluation` 先在 B 求值再切回 H，证明该片可数初等、覆盖 X 和 t_γ 本身。`DirectedSeeds` 由高片取交恢复低片种子，经内部有向并得到同一个可数初等 Y。`FactorImage` 给出精确的双向成员判据。到这里仅是评价像，并未使用“它已经是塔商”。

## 2. 为什么 G 真是一个滤子，而且在需要的高度泛型

`MapOn.steel` 验证，对 W 中的真条件 a，a∈G 当且仅当 π″⋃a ∈ π(a)。这里 π″⋃a 是逐成员像，等于 X∩⋃π(a)，不是直接代入 π(⋃a)。`coded_trace` 在 W 的环境中用分离取出 G；不声称 G∈W。

`Prepared.selects` 证明 X 中小支承上的候选集只要含有这个真实交点就平稳：否则把一个反证闭包函数取回 X，同一交点已对它封闭。`Prepared.refine_atom` 由此在 X 中构造共同细化，把两个代表在该交点的实际等号或成员关系变成细化上处处成立的见证；取常值给出有向性。

`Prepared.restrict` 把同一准备数据限制到较小 Woodin，因此有向性在小塔内成立，不是只在大塔中有公共延伸。`TrueOrder.generic` 把稠密于某条件 p 以下的 D 扩为 D∩Q 加上和 p 不相容的部分，从预稠密捕获和滤子的有向性得库里真正的 `Generic_d`。需要的集合和偏序由一条有限反射句给入 W，不以 W ⊨ ZFC 为前提。

`Prepared.trace_stages` 给出原 b 的原像 ā∈G，并对 W 中每个后继 Woodin δ<Λ̄ 且 ⋃ā∈V_δ 的高度，证明同一个 G 与真 Q₍<δ₎ 之交对 W 泛型。`Unbounded.next`、`MapOn.tail` 保证满足门槛的这些阶段共尾。不宣称 G 对全高塔泛型。

## 3. 为什么评价像是实际塔商，且常值嵌入正是 j

* 代表取自 YesMetaZFC 的 `Ft_rep_m`，定义域允许任意 G 中条件，不限于整层的可数子集空间。通过较大整层上的拉回和缺省值，`Prepared.range_iff` 给出双向精确值域 Y。
* `Prepared.atoms` 对任意两代表证 `Ft_atom_d Eq` 当且仅当实际值相等，`Ft_atom_d mem` 当且仅当实际值有成员关系。正反向分别需要细化和真实交点投影；这不是直接定义一个拉回关系。
* `Presentation.iso` 以库中原子等号为等价关系取真正的 Lean 商，以原子成员关系下降到商上，给出到 K 的单射、满射及双向成员保持。常值代表都映至原来 j 的值。再由 `code_presentation` 用代表的函数图作为唯一索引做出 M 中的集合函数 E，证明它的每条记录恰来自某个真实代表，反向亦然，值域恰为 K。
* `SmallFactor.compare` 利用 J 的函数唯一性识别比较模块里的 j。因此无需另假设“这两个坍缩来自塔因子”。这里只称 K 是 M 内传递集合，任意外部非良基模型情形不据此声称绝对外部良基。

## 还缺什么

没有把这组小壳提升成原地面加给定 H 的整条 6.6。尤其仍须处理 6.5 的匹配 Lévy 泛型、R* 与 K 中实数的逐点相等、(c) 的 Hom* 控制，以及特定 6.6 回升所需的编码和绝对性。`ComesBack` 仍以原有左侧读法、共同环境的满成员映射和逐点旧实配对为输入，未自动实例化项目原 N、实际星树、p 或 Ψ。

## 复编

采用 Lean 4.36.0，`-DwarningAsError=true`。共同前缀 `UltimateL_WoodinIssue30`，顺序：WideLayer、SupportBook、PointEvaluation、DirectedSeeds、FactorImage、TowerQueries、Selected、CommonSupport、ComparePoint、GroundRep、RepresentativeTransport、TowerAtoms、TowerPresentation、CodedTrace、StageQueries、TowerRestricted、TowerChain、BoundedFilter、TraceGeneric、SuccessorTail、TraceStages、EvaluationGraph、SmallFactor。首项还导入已有 `UltimateL_CaptureWide`。末端 `#print axioms Steel66.small_factor` 仅 propext、Classical.choice、Quot.sound。
