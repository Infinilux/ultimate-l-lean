# §§3.8–3.9：标记迹的证明交接

**目标。** 在 `references` 补足 Poveda §§3.8–3.9 所需的严格分离，不重证 `main` 的原文推理。这里走的是比完整 Woodin 注 4.4 选择结论弱的路线：出口是 `Derives ultimateZFC (negative traceSentence)`，不是全体点态捕获、完整的 `WoodinChoice`，也不是 Ultimate-L 猜想本身。

**先读哪段代码？** [最终接线：`gh_separation_of_scs_carrier_martin`](../src/References/Woodin/UltimateL_WoodinGHSCSCarrierSeparation.lean#L122) 已把目标归约为下面两个输入。此接线在 [`affee09`](https://github.com/Infinilux/ultimate-l-lean/commit/affee0946af4ae04aeddaebacd17b1fe9f75a840) 的注册入口及 `CheckExternal.lean` 严格检查通过；这证明的是**若两输入成立则目标成立**，不表示两输入已证。以下状态以这个提交为基线。

## 两个必须交付的接口

两项都使用 [`GhForRelative`](../src/References/Woodin/UltimateL_WoodinGHStrict.lean)：外部给定可数 ZFC 模型、真类多个 Woodin 基数、该模型的全体实数及其中一个普遍贝尔集（UB）`A`，在实际相对模型 `L(A,ℝ)` 中取值。不能只对一个外部良基模型证明，再套用到任意输入。

1. **载体反射。** 给定 `Baire(w,R)`、`x ∈ R` 和实际配对索引 `Kc_index(w,f,g)`，给出 [`GhSCSCarrierReflection Z w R x f g`](../src/References/Woodin/UltimateL_WoodinGHSCSCarrierSeparation.lean#L85)。对参数恰为 `R,x,f,g` 的自由闭合有界矩阵 `p`，若有 `H` 使 `p(H)` 成立，则可选这样的 `H ∈ T`。要求 `T` 传递，实数名满射到 `T`，名字之间的边**双向精确**表示值的 ∈，且边的实数编码 `B` 与它在 `R` 中的补集各有一个普通序数树投影。允许重名；不要求塌缩映射连续、OD 或 Suslin。
2. **Martin 齐次化。** 在同一相对模型中，给定实际 `Baire`、`AD_d`、`Dc_d` 和 `Theta`，证明每个 [`GhTwoSuslin Z w R B`](../src/References/Woodin/UltimateL_WoodinGHSCSCarrierSeparation.lean#L78) 都有 `GhPresented Z w R θ B`。前者是 `B` 和补集各有一个普通投影；后者是小于 Θ 的字母表、相干测度表示及正确的接受集合。不要求最初的两棵树本身齐次，也不能把一棵普通树当作测度表。

这“两项”是顶层接口数，不是剩余小引理数。下面的六项是具体分工，第 1–3 项通向接口 2，第 4–5 项通向接口 1。

| 工作 | 已有结果 | 下一项验收 |
|---|---|---|
| 1. Martin–Steel 比分标度 | [原树的源范数](../src/References/Woodin/UltimateL_WoodinGHMartinSourceLex.lean)、[同一 payoff 秩的比分向量](../src/References/Woodin/UltimateL_WoodinGHMartinCommonScoreVectors.lean)、[从下降对角线恢复源分支](../src/References/Woodin/UltimateL_WoodinGHMartinSourceLimit.lean)。源树极限不是目标比分标度的全部极限性质。 | 对实际赢集的比分给出内部标度及坐标极限，特别是极限点仍在赢集；不要把单个有限前缀或比较秩当成标度。 |
| 2. 在当前节点构造测度 | [投票及塔工具](../src/References/Woodin/UltimateL_WoodinGHMartinBallotTower.lean) 操作给定数据。 | 在第 1 项选出的同一树和正确节点上构造所需测度；证明支撑、测度一及要求的完备性，而不是以测度存在作假设。 |
| 3. 塔相干与可数完备 | [比分塔的穿线引理](../src/References/Woodin/UltimateL_WoodinGHMartinScoredTower.lean) 可重用。 | 证明实际测度对前缀投影相容、分支塔满足内部可数完备要求，并给出接受集恰为原集合的两个方向，最后交付 `GhPresented`。 |
| 4. UB 来源的局部 AD⁺ | [相对决定性基础](../src/References/Woodin/UltimateL_WoodinGHRelativeDeterminacyBase.lean) 及实际 trace 分支可给普通 AD 和所需选择实例；不等于 AD⁺。 | 从实际 UB 种子和真类 Woodin 落地 Woodin 2.4 的内部 AD⁺，或给出足以推出第 5 项的有证据的弱化。 |
| 5. 实际 Σ₁ 反射到 SCS 载体 | [有界反射矩阵与文字列](../src/References/Woodin/UltimateL_WoodinGHMarkedCarrierReflection.lean) 已编译。 | 在第 4 项的相对模型中实例化 Steel–Trang：核对 `V=L(P(ℝ))`、参数进入反射域、真实的商/成员边代码和 `H∈T`。只给等势载体、无任意实参数的无参数版或外部存在的树均不足。 |
| 6. 下游标记图解码 | **条件接线已完成。** [`gh_presented_marked_of_carrier_reflection`](../src/References/Woodin/UltimateL_WoodinGHSCSCarrierSeparation.lean) 从标记起点得到新解；最终定理与实际 [`GhUnpresentedTests`](../src/References/Woodin/UltimateL_WoodinGHUnpresentedTests.lean) 的遗漏结论矛盾。 | 消费前两接口即可；不再单列“证明最终文字列投影树／全点态解码”的任务。 |

## 为什么第 6 项不用再补树

从真正的 `GhFixedGoal` 见证 `E₀` 出发，把成功的集合 `E` 和 **相对于 R 的补集** `N` 同装进一个 `H`。矩阵只对 `H,E,N,R` 的元素作有界量化，且实际 `ghTraceReal decode decode_closed` 有有界翻译；旧见证 `E₀` 不进入反射参数。反射后得到同一载体上的 `E,N`，不能把两个分别取得的无关载体硬拼。它们覆盖全体实数，所以该传递载体已经包含每个文字实数。

把 Martin 定理**先用于载体的成员边编码 B**。然后用已证的 [相对实公式对表示的封闭性](../src/References/Woodin/UltimateL_WoodinGHRelativeProjective.lean) 读取列：`y ∈ E` 当且仅当有一个实名准确表示 `y` 并连向 `E` 的名字。`gh_presented_literal_carrier_column` 允许多名且不要求名字由连续函数选取；列参数和两个配对实数均不必 OD。这样得到的是同一个成功 `E` 的表示，不是某个不同但外延看似类似的编码。

若只取得**单边** Suslin 边代码，[正向数位解码](../src/References/Woodin/UltimateL_WoodinGHPositiveCarrierDigits.lean) 是备用结果：为每个数位对 `(n,k)` 同时选一张名字表并压成一个实数。命中正列／负列的首条边已保证名字代表一个全函数；读出每个正确数位的**正边**足以确认它就是给定实数。两列都是正向关系，不需取一次实投影的补集。该备用结果本身未把这两列做成普通树；主接线不依赖这一额外构造。

## 直接下降路线：保留结果，不重复投入

| 已经验证的办法 | 能说明什么；不能说明什么 |
|---|---|
| [固定码的真实指令锚定](../src/References/Woodin/UltimateL_WoodinGHTruthAnchor.lean)、[`3502cf9`](https://github.com/Infinilux/ultimate-l-lean/commit/3502cf9)、[跨码带符号路径的运输](../src/References/Woodin/UltimateL_WoodinGHMovingTransport.lean) | 固定码能定位实际指令、旧赋值与见证；移动码排除了初始原子歧义，并可沿各自回传箭头保留符号、真路径及相应的赋值。**两个独立的同侧箭头不等于一个跨 x/y 的共同名字**；一次严格降到子指令不等于可无限迭代同一不变量。 |
| [固定子状态的复现](../src/References/Woodin/UltimateL_WoodinGHHoldRivalRecurrence.lean)、[`b8f36d8`](https://github.com/Infinilux/ultimate-l-lean/commit/b8f36d8)、[`1e6f93f`](https://github.com/Infinilux/ultimate-l-lean/commit/1e6f93f) | 能固定指令和整套赋值，不等于能固定所有后续见证。最小分歧仍可在真侧为正存在、对手为假；实际成功见证可在整个对手像之外。元素 `B∈C` 不给逐点固定的包含映射，单有秩比较也不给初等等价。 |
| [有限探针](https://github.com/Infinilux/ultimate-l-lean/commit/f09b13d)、[内部有限槽位](https://github.com/Infinilux/ultimate-l-lean/commit/c63c682)、[文字列反例](https://github.com/Infinilux/ultimate-l-lean/commit/c6e9543) | 不是因为“探针还不够多”。在实际竞争及正见证为 Baire 实数等假设下，任意内部有限探针、任意有限数位前缀，都允许同格中的**真正 Baire 实数**被同一子指令拒绝。因此增加有限探针不能推出这条子指令的可靠性；没有排除使用全局图结构或无限信息的证明。 |
| [局部捕获](https://github.com/Infinilux/ultimate-l-lean/commit/d72083f)、[不相交 UB 失败集](https://github.com/Infinilux/ultimate-l-lean/commit/dd3343c)、[嵌套载体的 OD 位置漂移](../src/References/Woodin/UltimateL_WoodinGHOrdinalNestedDrift.lean) | 将局部贴标改写，仍需一个真正被捕获的点。得到不相交非空 UB 集本身不是矛盾。把参数换成“第 i 个 OD 实数”可产生嵌套漂移，但内部认为 OD 不等于环境中真正 OD。不能丢掉原始 UB 种子和实际标记测试，只凭 OD、可数性或同一高度认定一致。 |
| [实参数低基归约](../src/References/Woodin/UltimateL_WoodinGHRealBasisReduction.lean)、[Steel 有限尝试树](../src/References/Woodin/UltimateL_WoodinGHSteelFiniteAttempt.lean) | 前者把问题归到只用 `x,f,g` 的低基命题，不自行证明低基；后者作用于已经给定且满足覆盖等条件的表示族，不从任意正见证生成这种族。二者都是备选，不是已证接口 1。 |

**值得继续的选择。** 若重开直接路线，要求给出在实际标记测试下可在后续挑战中反复使用的跨侧见证，或严格良基下降且证出每一子状态继续满足同一竞争条件。对包含分支的可数模型、外部有限列、抽象演绎式的试验不能取代内部证明。避免扩大到完整的 Woodin 2.7(1) 或 `WoodinChoice`，除非比两个当前接口更短且确实适用于原目标。

## 文献怎样用

- [Woodin，*In Search of Ultimate-L*，Theorem 2.4，PDF 第 29 页](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=29)：真类 Woodin 和 UB 的 `A` 给出 `L(A,ℝ) ⊨ AD⁺`；文献中的定理陈述不能当作仓库已有的 Lean 证明。外层 `V` 中 UB 不等于已经给出内层两棵普通树。
- [Steel–Trang，*AD⁺, Derived Models, and Σ₁-Reflection*，Theorem 1](https://math.berkeley.edu/~steel/papers/AD%2Breflection.pdf#page=1)：在 ZF+AD+`V=L(P(ℝ))` 下，AD⁺ 与到 SCS 编码传递载体之并的 Σ₁ 反射等价。这是第 5 项的文献来源；要用字面 `R,x,f,g` 实例化，不能将原图或任意实数集当免费参数。
- [Martin–Steel，*The tree of a Moschovakis scale is homogeneous*（论文）](https://doi.org/10.1017/CBO9780511546488.021)：第 1–3 项的构造来源。对照 [Steel，*The Derived Model Theorem*，Theorem 7.5，PDF 第 39 页](https://math.berkeley.edu/~steel/papers/dm.pdf#page=39)：AD+DCℝ 下 Suslin 且 co-Suslin 与小于 Θ 的齐次树表示等价；该处**没有**补完所需方向的详细证明。
- [Goldberg–Hathaway，v3，Fact 6.1 / Remark 6.2 和 §9](https://arxiv.org/html/2505.01393v3#S6)：不要引用“对任意实数集参数 C 都有 Δ²₁(C) 见证”的错误推广；该版本涉及 C 及其补集上的标度。当前接口不依赖这个参数化推广。

**验收。** 在所用提交上类型检查注册入口 `ExternalProofs.lean`、`CheckExternal.lean`，检查关键声明的 `#print axioms`、全类型及其前提。标准 Lean 元公理与额外对象理论公理不同；不要以 `sorry`、新增公理、仅针对标准自然数或外部良基性的假设填空。文档中的编号不是新分支或新的证明假设。
