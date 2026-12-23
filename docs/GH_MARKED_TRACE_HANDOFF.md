# §§3.8–3.9：标记迹的证明交接

**目标。** 在 `references` 补足 Poveda §§3.8–3.9 所需的严格分离，不重证 `main` 的原文推理。这里走的是比完整 Woodin 注 4.4 选择结论弱的路线：出口是 `Derives ultimateZFC (negative traceSentence)`，不是全体点态捕获、完整的 `WoodinChoice`，也不是 Ultimate-L 猜想本身。

**先读哪段代码？** [最终接线：`gh_separation_of_scs_carrier_martin`](../src/References/Woodin/UltimateL_WoodinGHSCSCarrierSeparation.lean#L122) 已把目标归约为下面两个输入。此接线在 [`affee09`](https://github.com/Infinilux/ultimate-l-lean/commit/affee0946af4ae04aeddaebacd17b1fe9f75a840) 的注册入口及 `CheckExternal.lean` 严格检查通过；这证明的是**若两输入成立则目标成立**，不表示两输入已证。此提交是解码接线基线；后续标度及测度行进展另列于下表。

## 两个必须交付的接口

两项都使用 [`GhForRelative`](../src/References/Woodin/UltimateL_WoodinGHStrict.lean)：外部给定可数 ZFC 模型、真类多个 Woodin 基数、该模型的全体实数及其中一个普遍贝尔集（UB）`A`，在实际相对模型 `L(A,ℝ)` 中取值。不能只对一个外部良基模型证明，再套用到任意输入。

1. **载体反射。** 给定 `Baire(w,R)`、`x ∈ R` 和实际配对索引 `Kc_index(w,f,g)`，给出 [`GhSCSCarrierReflection Z w R x f g`](../src/References/Woodin/UltimateL_WoodinGHSCSCarrierSeparation.lean#L85)。对参数恰为 `R,x,f,g` 的自由闭合有界矩阵 `p`，若有 `H` 使 `p(H)` 成立，则可选这样的 `H ∈ T`。要求 `T` 传递，实数名满射到 `T`，名字之间的边**双向精确**表示值的 ∈，且边的实数编码 `B` 与它在 `R` 中的补集各有一个普通序数树投影。允许重名；不要求塌缩映射连续、OD 或 Suslin。
2. **Martin 齐次化。** 在同一相对模型中，给定实际 `Baire`、`AD_d`、`Dc_d` 和 `Theta`，证明每个 [`GhTwoSuslin Z w R B`](../src/References/Woodin/UltimateL_WoodinGHSCSCarrierSeparation.lean#L78) 都有 `GhPresented Z w R θ B`。前者是 `B` 和补集各有一个普通投影；后者是小于 Θ 的字母表、相干测度表示及正确的接受集合。不要求最初的两棵树本身齐次，也不能把一棵普通树当作测度表。

这“两项”是顶层接口数，不是剩余小引理数。**当前只编号尚未交付的四项。** 原第 1 项比分标度已完成：[实际比分标度 `gh_ms_actual_score_scale`](../src/References/Woodin/UltimateL_WoodinGHMartinScoreScale.lean) 在 [`c75022b`](https://github.com/Infinilux/ultimate-l-lean/commit/c75022ba29e967b25a9cbee08e23751387184a23) 给出 Θ 下的比分序数、实际赢集到比分序列的映射、对角及逐坐标极限结论；[历史的单调编号](../src/References/Woodin/UltimateL_WoodinGHMartinMonotoneNumbering.lean) 也已接入。这些不自动给出测度。原第 6 项是已经验证的条件解码接线，见下一节。

| 余下编号（原编号） | 已有结果 | 下一项验收 |
|---|---|---|
| 1（原 2）：实际合并与超滤子 | [点态安全合并 ⇒ 投票行为极大真滤子](../src/References/Woodin/UltimateL_WoodinGHMartinBallotMeasure.lean)；[投票行表](../src/References/Woodin/UltimateL_WoodinGHMartinLiveTower.lean) 可内部构造而不预选各行测度。 | 在所需的**同一实际节点**建立 `GhMSNode` 的计分与安全路由条件，包括真实策略编码的合并、好的比分与坏的截断比较；再消费上面的极大性定理。给定抽象合并的条件结论不算完成。 |
| 2（原 3）：投影与相干可数完备塔 | [`gh_martin_row_complete`](../src/References/Woodin/UltimateL_WoodinGHMartinRowComplete.lean) 从相干性和联合穿线推出每行内部可数完备；[`gh_martin_live_tower`](../src/References/Woodin/UltimateL_WoodinGHMartinLiveTower.lean) 从实际节点、域门及投影前提取得相干塔、联合穿线和逐行可数完备超滤子。 | **投影律仍是输入。** 对每对内部长度 `n⊆m` 的实际 ballot 行，证明 `Rq_project_at_d P n m U V`；验证域门、补树和第 1 项节点都针对同一输入及编码，最后把这座塔接到 `GhPresented` 的双向接受条件。 |
| 3（原 4）：UB 来源的局部 AD⁺ | [相对决定性基础](../src/References/Woodin/UltimateL_WoodinGHRelativeDeterminacyBase.lean) 及实际 trace 分支可给普通 AD 和所需选择实例；不等于 AD⁺。 | 从实际 UB 种子和真类 Woodin 落地 Woodin 2.4 的内部 AD⁺，或提供足以推出第 4 项的有证据的弱化。 |
| 4（原 5）：实际 Σ₁ 反射到 SCS 载体 | [有界反射矩阵与文字列](../src/References/Woodin/UltimateL_WoodinGHMarkedCarrierReflection.lean) 已编译。 | 在第 3 项的相对模型中实例化 Steel–Trang，交付上文接口 1；只给等势载体、无实参数的版本或外部存在的树均不足。 |

**第 4 项的三个核对点。** (a) `V=L(P(ℝ))` 中的幂集是 **L(A,ℝ) 自己的幂集**，不是外层 V 的。应在内层说明从其 P(ℝ) 可恢复 A、ℝ，再用相对可构造层的最小性。(b) 反射的参数之一是集合 ℝ 本身。传递载体里每个实数都有名字（ℝ⊆T），不等于 ℝ 是载体中的元素（ℝ∈T）。一种**待验证**的参数入口是给 HF、每个实数和顶元素 ℝ 分层贴标，并证明等价和成员边的两面均有普通树；不是已经交付的引理。(c) 取得反射见证 H 后，在含 H 的同一实数编码传递载体 T 中，把商映射与同构合成为真实的满射。成员边按 `Kc_index(w,f,g)` 的数位配对编码；不需要也不能假设整个塌缩映射连续。

## 为什么已完成的解码接线不用再补树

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

**第 1 项的界线。** 对偶树已使用同一个字典序字母表：每条指定的坏评估分支在原树与新树之间双向对应，且新树投影正是 A* 的补。[零行定理](../src/References/Woodin/UltimateL_WoodinGHMartinZeroRow.lean) 已证明：在好的中心码处，零阶段的实际投票行就是空词上的主超滤子，任何后续真滤子行向它的投影自动成立。构造整塔只需非空阶段的节点，以及较早阶段非空时的投影。非空阶段的好码比较已接上，坏码的截断比较和非零投影仍须单独核验。

**第 3 项的序数代码。** [投影树编码与内模型逐点求值](../src/References/Woodin/UltimateL_WoodinGHOrdinalSuslinCode.lean) 在 ZF 中从一棵已给定的序数投影树构造同一份有界序数子集代码 C；对每个实数 x，固定的一阶测试在实际 L(C,x) 中算出该点是否属于投影。字典、字母表与词空间来自普通 L，不要求树也在 L。对原始 UB 生成元，这在**外层** ZFC 无条件给出了这种代码。不能由此外层结论推断代码属于 L(A,ℝ)，或内层所有实数集均有代码，也没有推出序数决定性。另见 [完整 DC 的已有证明](../src/References/Woodin/UltimateL_WoodinGHRelativeDC.lean)。

**第 3 项：内模型重建整套序数秩。** [gh_native_norm_ranks](../src/References/Woodin/UltimateL_WoodinGHNativeNormRanks.lean) 从内模型里的一张按行比较的严格关系，构造一张内模型序数秩表，逐行保持并反射外部原始秩的等值与严格序。全程不要求外层旧秩、秩图或可数选择函数属于内层。对真实 trace 路线，这一步用于把外部 UB 半尺度的比较信息变为内层秩；接下来仍须安置联合比较码、运输极限律，并兑现 Steel 的 within-scales 论证。这不是全体相对模型的 AD⁺ 证明。

**第 3 项：从一份比较实数集到内层 Suslin 树。** [gh_native_suslin_of_joined_scale](../src/References/Woodin/UltimateL_WoodinGHNativeSemiscale.lean) 只要求内层有普通外部尺度全部非严格比较的一份联合实数集代码，即可在内层造出一棵真正的序数树，并对每个 x 双向验证投影恰好等于原集合。证明将非严格比较反向取补形成逐行严格序，再重建序数标签并运输极限律。这个方向不要求内外实数相同，也不要求尺度的序数序列属于内层；内层只用对实数的可数选择。实际 trace 应用仍需先证原始尺度有 UB 联合代码，再使用“within scales”的 AD⁺ 推论；不能据此宣布第 3 项已完成。

**第 3 项：联合码和实际同实数 AD 外模型。** [gh_trace_common_ad_scale_cover](../src/References/Woodin/UltimateL_WoodinGHTraceScaleJoin.lean) 从每个外部 UB 集各有一条逐坐标 UB 的普通尺度，构造共同的 AD 内模型 D=L(Γ∞,ℝ)。对于每个目标 L(A,ℝ) 的实数集，D 内都存在逐点准确的 Suslin 树。联合码不再是前提：用原始 trace 恒等式、对实数集的外层可数并与有界绝对性，把外层单独的 UB 比较集拼回 D；D 不必含该外部序列。这里的尺度来源仍是 [Goldberg–Hathaway 定义 2.16、事实 2.17](https://arxiv.org/html/2505.01393v3#S2) 中归于 Steel 的部分。把共同 AD 模型中的表示转为较小 L(A,ℝ) 的 AD⁺，另须 [Larson 教程第 3.4、4、6 节](https://paulblarson.github.io/Tutorial_AD_plus.pdf) 的序数决定性与 ∞-Borel 向下论证。

## 文献怎样用

- [Woodin，*In Search of Ultimate-L*，Theorem 2.4，PDF 第 29 页](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=29)：真类 Woodin 和 UB 的 `A` 给出 `L(A,ℝ) ⊨ AD⁺`；文献中的定理陈述不能当作仓库已有的 Lean 证明。外层 `V` 中 UB 不等于已经给出内层两棵普通树。
- [Steel–Trang，*AD⁺, Derived Models, and Σ₁-Reflection*，Theorem 1](https://math.berkeley.edu/~steel/papers/AD%2Breflection.pdf#page=1)：在 ZF+AD+`V=L(P(ℝ))` 下，AD⁺ 与到 SCS 编码传递载体之并的 Σ₁ 反射等价。这是当前第 4 项的文献来源；要用字面 `R,x,f,g` 实例化，不能将原图或任意实数集当免费参数。
- [Martin–Steel，*The tree of a Moschovakis scale is homogeneous*（论文）](https://doi.org/10.1017/CBO9780511546488.021)：比分标度及当前第 1–2 项的构造来源。对照 [Steel，*The Derived Model Theorem*，Theorem 7.5，PDF 第 39 页](https://math.berkeley.edu/~steel/papers/dm.pdf#page=39)：AD+DCℝ 下 Suslin 且 co-Suslin 与小于 Θ 的齐次树表示等价；该处**没有**补完所需方向的详细证明。
- [Goldberg–Hathaway，v3，Fact 6.1 / Remark 6.2 和 §9](https://arxiv.org/html/2505.01393v3#S6)：不要引用“对任意实数集参数 C 都有 Δ²₁(C) 见证”的错误推广；该版本涉及 C 及其补集上的标度。当前接口不依赖这个参数化推广。

**验收。** 在所用提交上类型检查注册入口 `ExternalProofs.lean`、`CheckExternal.lean`，检查关键声明的 `#print axioms`、全类型及其前提。标准 Lean 元公理与额外对象理论公理不同；不要以 `sorry`、新增公理、仅针对标准自然数或外部良基性的假设填空。文档中的编号不是新分支或新的证明假设。
