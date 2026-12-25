# Issue #30：同一地面比较的最小成功码

**已严格 Lean 验证的是下述有条件的比较定理，不是 Steel 6.6 的小壳存在，不是整个反射。** 本文的 M、W、K、N 是四个结构的局部变量；这里的 N 是作比较的共同环境，不是项目里的原 N=L(A₀,ℝ)。

## 实际接口

见 `UltimateL_WoodinIssue30SmallCross.lean` 的 `issue30_small_cross`、`issue30_small_points`。

* M⊨ZF 是左侧读码地面，W⊨ZF 是有界参数地面，K⊨ZFC，N⊨ZF。d:M→N、u:W→N、v:K→N 满成员，即每个像集的所有成员都恰为原成员的像。j:W→K 初等，不要求它满成员。M 与 K 计算的实数集合在 N 中同像；并不要求 N 没有额外实数。
* M 中有实际的树 S，满足 typed、closed、fence；若给 DC 和原 `Issue30GoodTree` 则由 `issue30_tree_base` 获得。给定同一有限词计算公式 ψ，M 已有原 `Issue30Psi`，即 p 强制 S 在 ξ 位编码 D、通过原 x,f,g,decode 测试并排除所有更早的旧集合。原 x,f,g 是 M 的实数。上游 `issue30_ground_choice` 由稠密读址、真实可命中、好树等输入产生该判断。
* 同一个 W 有 T,b,c,m,n,β，经 u 与 S,p,x,f,g,ξ 逐一同像。W 给出其 ω 与有限词空间。只需 N 中一张函数图 J，在 W 的某个传递集 X 中所有序数 α 上表示 uα↦v(jα)，其中 X 覆盖 ω、T 的节点和 β 的严格前驱。`issue30_large_support` 给 X 的存在；J 必须是 N 内的集合，不能只说外部有个函数。

则存在 δ,F∈K，δ 为序数，dξ=vδ，δ≤jβ，vF=dD。K 满足关于 j(b),j(T),j(c),j(m),j(n),δ,F 的**坍缩读位** Ψ，仍用同一原测试、同一最小性范围及同一条件；不要求 K 中真有位置 δ 的可数图表。F 是通过原测试的实际旧集合，不只是逐个实数的外部真值表。五槽谓词 `issue30VirtualReadSchema ψ` 在 K 对每个 z 都恰读出 v(z)∈d(D)。M 的每个实 y 都有相应 z，判定与 y∈D 一致。`issue30_virtual_psi` 也把 M 的原 Ψ 在原位转成同一坍缩读法。

## 哪些不是额外前提

1. **同偏序和同一尖点实。** 对每棵旧 pointed 树，从一条旧枝、一个程序号和有限干在另一方重新分离该树；两方旧实域同像足够，`issue30_pointed_orders` 同时给条件集、序关系同像。外部可数的共同 N 中，经过任一指定条件选一个 N 泛型再分别拉回；两份真商扩张和一个上方扩张的 check 方块交换。共同滤子强制干在任意内部自然数处有足够长度，故两份读到的泛型实在上方相同。不从两份独立泛型推同一实。
2. **真实序位和原参数。** J 在 N 内允许对其对角做内部自然数归纳；故所有内部有限词在两边相同。由满成员和有限词空间相同，整个 p 的像等于 j(b) 的像。同样固定 x,f,g。真位置 δ 由 `issue30_true_ordinal` 给出；无须假设 jβ=β、δ 在 j 的像中或 j(某降秩) 外部良基。旧图提升在上扩张仍成立；左端 ξ 的一次真实命中足够校验每个较早的同位置标签。
3. **前向分离。** 在 K 中用固定 S 的对应树 j(T)、位置 δ、条件 j(b) 和待测实 z，问是否有更强条件使某标签的某个对应地址读出 1。在每个更强条件下选共同扩张，地址和位值与左侧一致，故分离出的 F 满足 vF=dD。此分离公式不以 D 或外部真值表作自由参数。
4. **反向竞争者。** 若某个重叠扩张在右边有更早的旧竞争集，先从 check 幂集和 check 序数拉回这一集及位置。用真值引理把这一处 position 加强到可重复的条件 q；在 q 下每个左侧更强条件另取重叠扩张，反向分离这一个集合。新分离出的左侧集合在最初的重叠扩张也与它同像，故由原 `GhFixedGoal` 的实数域绝对性，违反原来的全称失败判断。无须假定两份旧幂集相同，也不要求把较早失败逐个合成交。
5. **去外部可数。** 共同上壳同时闭合三种 Skolem 搜索，两个下壳恰是该壳的逆像，故仍满成员。条件、原集合 D、参数、J 和其值域界在同一次截取中，所需陈述均为固定一阶式。可数版本返回 F 后，交换方块和初等性把 F 与同一个 D 的整个等式带回。`issue30_cross_model`、`issue30_small_cross` 无外部可数、外部良基或标准 ω 假设。

## 对照 Steel 6.6 仍缺什么

对照 [Steel, The Derived Model Theorem, Lemma 6.6 与 Sublemma 6.7，pp.30–33](https://math.berkeley.edu/~steel/papers/dm.pdf#page=31)。

* p.32 的小坍缩 π 与小塔因子映射是 W、K、j 的候选，不是由 6.6(b) 直接得到的原模型嵌入。原文取 X≺V_{α+ω}；这不自动给 W⊨ZF、K⊨ZFC。需改用足够的**有限**公理及固定公式反射，或从现有假设另外构造符合模型要求的地面。不能因为 S 在有界阶段就额外假定 S 上方有不可达。本批的三壳去外部可数不解决这项公理范围问题。
* 同页用 6.5 取相配 H₀ 使 R* 同于小超幂实数；实际仍要得到同一个有界参数地面中 p、β、T、x,f,g 的原像，取含指定坍缩条件的 H₀，且由同一 H₀ 评估原 Ė 名和左侧判断。相同旧实域本身不识别通过原测试的种子或其原名。需要同一环境中的满成员图和可表示的 J。
* pp.31–32 的 Σ¹₁ 回升需把增加的固定 Ψ、代表、真序位和指定 H 下的 Ė 评估纳入同一次坍缩核验；外部称某个真值表存在不够。回升后的塔不要求全良基。新增判断未包含在 6.6(a)–(c) 原文中。
* 原 D 的实际星树、程序 ψ 的真实通用性、命中与参数在合格有界阶段的来源，及项目原 N 的逆导出安放仍是独立任务。得到某个 K 中的 F 不直接给 F∈Hom*；仍要把两个小泛型端和任意失配条件的塔端接到同一固定读法，再经 4.2 和跨层树合并。

## 复编清单

统一前缀 `UltimateL_WoodinIssue30`。既有 `PairHulls` 仅把 `issue30_closed_hull`、`issue30_skolem` 由 private 改为公开，引理证明不变，增加对应公理打印。受影响的 34 件依赖链已按序复编，见 `ISSUE30_CROSS_REPLAY_34.log`，截至 `CrossCountable`。

续 `SmallDiagram` 新增：RunImage TreeCopy PointedOrders FilterPath View Overlap Reseparate Paired LiftImage OverlapPair SpanForward RepeatPosition SpanBackward SpanForce CrossCountable CrossLanguage TripleHulls CrossModel FixCondition SmallCross。其中 `TripleHulls` 直接依赖 `PairHulls`；`CrossModel` 依赖 `CrossLanguage` 和 `TripleHulls`。Lean 4.36.0，`-DwarningAsError=true`，各文件有公理打印日志，未引入外加公理。
