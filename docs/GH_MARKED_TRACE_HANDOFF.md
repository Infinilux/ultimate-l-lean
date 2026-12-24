# §§3.8–3.9：标记迹的证明交接

**按原编号查进度**可先读[第 2 至第 5 项的证明与剩余接口](GH_MARTIN_SCS_PROGRESS.md)。第 2、3 项已接通。第 5 项有一个更窄的充分条件，可在同一可数序数的所有 HOD 真名中选择一个，给出该名字自己的 SCS 成功图。此条件仍待证明。

**目标。** 在 `references` 补足 Poveda §§3.8–3.9 所需的严格分离，不重证 `main` 的原文推理。这里走的是比完整 Woodin 注 4.4 选择结论弱的路线：出口是 `Derives ultimateZFC (negative traceSentence)`，不是全体点态捕获、完整的 `WoodinChoice`，也不是 Ultimate-L 猜想本身。

**先读哪段代码？** [固定测试的较短接线](../src/References/Woodin/UltimateL_WoodinGHSteelTrangRealHull.lean)（`c025210`）只需要在实际 trace 情形为同一测试找到一个 Suslin 且 co-Suslin（下称 SCS）的成功实数集，再用 Martin 齐次化。较强的[有界载体反射接线](../src/References/Woodin/UltimateL_WoodinGHSCSCarrierSeparation.lean#L139)（`affee09`）同样可用。在 [`c5b1bc4` 的最终 Martin 接线](../src/References/Woodin/UltimateL_WoodinGHMartinTwoSuslin.lean) 后，较强出口只剩载体反射一个输入；走固定测试时同样无需再证明齐次化。这仍不是最终无条件证明。

## 两个顶层接口：Martin 已完成，反射仍缺

原来的两个较强接口都使用 [`GhForRelative`](../src/References/Woodin/UltimateL_WoodinGHStrict.lean)：从可数 ZFC 模型、真类多个 Woodin 基数、其全体实数和一个普遍贝尔集（UB）`A`，进入实际 `L(A,ℝ)`。固定测试的较短接线只要求其见证部分对 [`GhTraced`](../src/References/Woodin/UltimateL_WoodinGHTraceHeight.lean) 成立，即可额外使用实际反例的 trace 假设。均不能把输入限成外部良基模型。

1. **载体反射。** 给定 `Baire(w,R)`、`x ∈ R` 和实际配对索引 `Kc_index(w,f,g)`，给出 [`GhSCSCarrierReflection Z w R x f g`](../src/References/Woodin/UltimateL_WoodinGHSCSCarrierSeparation.lean#L102)。对参数恰为 `R,x,f,g` 的自由闭合有界矩阵 `p`，若有 `H` 使 `p(H)` 成立，则可选这样的 `H ∈ T`。要求 `T` 传递，实数名满射到 `T`，名字之间的边**双向精确**表示值的 ∈，且边的实数编码 `B` 与它在 `R` 中的补集各有一个普通序数树投影。允许重名；不要求塌缩映射连续、OD 或 Suslin。
2. **Martin 齐次化（已证）。** [最终实现](../src/References/Woodin/UltimateL_WoodinGHMartinTwoSuslin.lean)中的 `gh_martin_relative_scs` 已消去这项外部前提；其 `gh_separation_of_scs_carrier` **只剩载体反射一个输入**。接口的内容是在同一相对模型中，给定实际 `Baire`、`AD_d`、`Dc_d` 和 `Theta`，证明每个 [`GhTwoSuslin Z w R B`](../src/References/Woodin/UltimateL_WoodinGHSCSCarrierSeparation.lean#L95) 都有 `GhPresented Z w R θ B`。前者是 `B` 和补集各有一个普通投影；后者是小于 Θ 的字母表、相干测度表示及正确的接受集合。不要求最初的两棵树本身齐次，也不能把一棵普通树当作测度表。

这“两项”是顶层接口数，不是剩余小引理数。**下表保留原来四项的编号；已完成者不再派重活。** 原第 1 项比分标度已完成：[实际比分标度 `gh_ms_actual_score_scale`](../src/References/Woodin/UltimateL_WoodinGHMartinScoreScale.lean) 在 [`c75022b`](https://github.com/Infinilux/ultimate-l-lean/commit/c75022ba29e967b25a9cbee08e23751387184a23) 给出 Θ 下的比分序数、实际赢集到比分序列的映射、对角及逐坐标极限结论；[历史的单调编号](../src/References/Woodin/UltimateL_WoodinGHMartinMonotoneNumbering.lean) 也已接入。这些不自动给出测度。原第 6 项是已经验证的条件解码接线，见下一节。

| 余下编号（原编号） | 已有结果 | 下一项验收 |
|---|---|---|
| 1（原 2）：实际合并与超滤子 | **已证。** [同一实际节点的投票行](../src/References/Woodin/UltimateL_WoodinGHMartinActualBallots.lean)（`99d0aae`）已给出实际好码比较、坏码安全合并以及极大真滤子；零行也已单独处理。| 不重做节点构造。整塔及投影按第 2 项验收。 |
| 2（原 3）：投影与相干可数完备塔 | **已证并接入。** [实际正长度投影](../src/References/Woodin/UltimateL_WoodinGHMartinPositiveProjection.lean)（`8d871cb`）及空行、多行相干性、逐行与联合可数完备性进入[最终 Martin 定理](../src/References/Woodin/UltimateL_WoodinGHMartinTwoSuslin.lean)（`c5b1bc4`）：`gh_martin_two_suslin` 由两棵普通树给出 `GhPresented`。 | 不再单派投影或齐次化。此结果没有把第 4 项中的原始任意见证变成 SCS 见证。 |
| 3（原 4）：UB 来源的局部 AD⁺ | 实际 trace 给出 AD，相对模型有 DC；[同实数半标度传递](../src/References/Woodin/UltimateL_WoodinGHNativeSemiscale.lean)（`0503159`）及[共同 AD 模型中的合码与真树](../src/References/Woodin/UltimateL_WoodinGHTraceScaleJoin.lean)（`0366d88`）已接入。 | **未完成。** 逐坐标 UB 标度来源以及从共同模型到目标 `L(A,ℝ)` 的 ∞-Borel、序数决定性传递，不能从外层有树直接推出。 |
| 4（原 5）：固定测试见证降为 SCS | [参数载体](../src/References/Woodin/UltimateL_WoodinGHSteelTrangParameterCarrier.lean)（`f52104e`）含 **ℝ 本身**；[内层幂集](../src/References/Woodin/UltimateL_WoodinGHSteelTrangInnerPowerset.lean)（`8ab86a8`）给出本地 `V=L(P(ℝ))`；[固定参数的实数满射壳](../src/References/Woodin/UltimateL_WoodinGHSteelTrangRealHull.lean)（`c025210`）不要求 Θ 正则。 | **未完成。** 要在同一 `L(A,ℝ)` 给出通过原测试的某个 `E′`，并给其正反两棵普通树。实数满射壳本身没有降低边的复杂度。 |

**第 4 项已经核实什么？** 载体包含集合 ℝ，而不仅是包含每个实数；其名字相等和 ∈ 的两种关系都有真实编码。相对模型的 `P(ℝ)` 是它自己的幂集。另一方面，从任一真的有界存在句得到的是保持原参数的实数大小传递壳；没有得到这个新壳的边是 SCS。不能把参数壳的 SCS 性质移给它。额外假设“所有实数集均为 SCS”时 `c025210` 确有形式证明，但该假设**不属于实际的单种子模型**，见下。

## 第 4 项：只需最大 Suslin 基数这一支

此处区分**文献里的定理**与**库内已检查的 Lean 结果**。设 `N=L(A,ℝ)`，其中 `A⊆ℝ` 为一个实际种子；它不同于以整个点类为种子的较大模型 `L(Γ,ℝ)`。

1. **不能指望 N 的所有实数集均 Suslin。** [Larson，*An Introduction to AD⁺*，Solovay 定理 1.3](https://paulblarson.github.io/Tutorial_AD_plus.pdf#page=3) 给出具体障碍：在 AD 下，关系“`y` 不是从 `A,x` 和序数可定义的实数”截面全都非空，却不可能由一个函数一致化；否则取该函数自己的实定义参数便矛盾。故 `N` 不满足 ADℝ。若每个实数关系都是 Suslin，则可由其树上的标度一致化，也与此相抵触。该排除引用文献，并非这里的新 Lean 定理。
2. **保留哪一支。** [Steel–Trang，Theorem 1 证明，PDF 第 4–5 页](https://math.berkeley.edu/~steel/papers/AD%2Breflection.pdf#page=4) 在 AD⁺ 下明确用“无最大 Suslin 基数 ⇒ ADℝ”。故一旦第 3 项补齐局部 AD⁺，这里仅需最大 Suslin 基数情形，无须处理文中后段的 ADℝ 分支。其常规前置在本库已有 [`gh_real_collection`](../src/References/Woodin/UltimateL_WoodinGHRealCollection.lean)、[`gh_theta_regular`](../src/References/Woodin/UltimateL_WoodinGHThetaRegular.lean) 和上面的实数壳；不必重复形式化 Θ 正则或 DC。
3. **派生模型路线真正还缺什么。** 先要有适用于这个 `N` 的表示，在某一共同的实数域 `ℝ*` 上把它认作新派生模型，并认出 `Hom*` 恰是 `N` 的 SCS 点类。在此表示下写 `O=L(Hom*,ℝ*)` 为旧派生模型。令 `Φ(E;x,f,g)` 为仓库里的 `GhFixedGoal`（参数只取这三个实数，不准带原图）。足够的**单向比较**是：若 `N ⊨ ∃E⊆ℝ* Φ(E;x,f,g)`，则 `O ⊨ ∃E′⊆ℝ* Φ(E′;x,f,g)`。这不要求保留同一个集合，也不要求全部 Σ₁ 初等性；并未证明。同域使**已有的同一见证**的实数语言真值绝对，却不给旧模型新的集合见证。其后 [Steel，*The Derived Model Theorem*，引理 6.3–6.4](https://math.berkeley.edu/~steel/papers/dm.pdf#page=28) 是从**旧模型中已经有见证**降到 `Hom*` 的文献依据；它不是上述新→旧步骤的证明，也不能拿外层树顶替内层树。
4. **阅读范围。** [Münster 2010 课程 III 的书目](https://ivv5hpp.uni-muenster.de/u/rds/core_model_induction_and_hod_mice.html) 将最大 Suslin 情形的表示归于 Steel [St4] §2。Steel–Trang 在此还指向 Zhu, *The Derived Model Theorem II*, Lemma 7；本次未能从课程所列 NUS 旧址取得引理正文，因此不把上述单句比较冒称为其逐字结论。[Schlutzenberg，2017 教程的反射证明](https://ivv5hpp.uni-muenster.de/u/rds/MM_2017_schlutzenberg.pdf)有详细旧模型论证，可用来检查后半段，而非替代新模型比较。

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

**第 1 项的界线。** [零行定理](../src/References/Woodin/UltimateL_WoodinGHMartinZeroRow.lean) 处理空词；[实际投票行](../src/References/Woodin/UltimateL_WoodinGHMartinActualBallots.lean) 已覆盖原先缺少的非空节点。这里的“第 1 项已完成”不表示第 4 项的反射已完成。

**第 3 项的序数代码。** [投影树编码与内模型逐点求值](../src/References/Woodin/UltimateL_WoodinGHOrdinalSuslinCode.lean) 在 ZF 中从一棵已给定的序数投影树构造同一份有界序数子集代码 C；对每个实数 x，固定的一阶测试在实际 L(C,x) 中算出该点是否属于投影。字典、字母表与词空间来自普通 L，不要求树也在 L。对原始 UB 生成元，这在**外层** ZFC 无条件给出了这种代码。不能由此外层结论推断代码属于 L(A,ℝ)，或内层所有实数集均有代码，也没有推出序数决定性。另见 [完整 DC 的已有证明](../src/References/Woodin/UltimateL_WoodinGHRelativeDC.lean)。

**第 3 项：内模型重建整套序数秩。** [gh_native_norm_ranks](../src/References/Woodin/UltimateL_WoodinGHNativeNormRanks.lean) 从内模型里的一张按行比较的严格关系，构造一张内模型序数秩表，逐行保持并反射外部原始秩的等值与严格序。全程不要求外层旧秩、秩图或可数选择函数属于内层。对真实 trace 路线，这一步用于把外部 UB 半尺度的比较信息变为内层秩；接下来仍须安置联合比较码、运输极限律，并兑现 Steel 的 within-scales 论证。这不是全体相对模型的 AD⁺ 证明。

**第 3 项：从一份比较实数集到内层 Suslin 树。** [gh_native_suslin_of_joined_scale](../src/References/Woodin/UltimateL_WoodinGHNativeSemiscale.lean) 只要求内层有普通外部尺度全部非严格比较的一份联合实数集代码，即可在内层造出一棵真正的序数树，并对每个 x 双向验证投影恰好等于原集合。证明将非严格比较反向取补形成逐行严格序，再重建序数标签并运输极限律。这个方向不要求内外实数相同，也不要求尺度的序数序列属于内层；内层只用对实数的可数选择。实际 trace 应用仍需先证原始尺度有 UB 联合代码，再使用“within scales”的 AD⁺ 推论；不能据此宣布第 3 项已完成。

**第 3 项：联合码和实际同实数 AD 外模型。** [gh_trace_common_ad_scale_cover](../src/References/Woodin/UltimateL_WoodinGHTraceScaleJoin.lean) 从每个外部 UB 集各有一条逐坐标 UB 的普通尺度，构造共同的 AD 内模型 D=L(Γ∞,ℝ)。对于每个目标 L(A,ℝ) 的实数集，D 内都存在逐点准确的 Suslin 树。联合码不再是前提：用原始 trace 恒等式、对实数集的外层可数并与有界绝对性，把外层单独的 UB 比较集拼回 D；D 不必含该外部序列。这里的尺度来源仍是 [Goldberg–Hathaway 定义 2.16、事实 2.17](https://arxiv.org/html/2505.01393v3#S2) 中归于 Steel 的部分。把共同 AD 模型中的表示转为较小 L(A,ℝ) 的 AD⁺，另须 [Larson 教程第 3.4、4、6 节](https://paulblarson.github.io/Tutorial_AD_plus.pdf) 的序数决定性与 ∞-Borel 向下论证。

**第 3 项：真正的双参数 ∞-Borel 读码。** [gh_pure_ordinal_tree_code](../src/References/Woodin/UltimateL_WoodinGHPureTreeCode.lean) 对 ZF 中任意序数树构造一个序数子集 C，使一条固定公式只用 C、x 就能在 L(C,x) 中判读投影。用两个内部有限序列的规范序数码表示节点，以不同标签区分节点与字母表，不再给出额外的构造字典。实际拓扑 UB 生成元在外部 ZFC 中无条件有此码；有逐坐标 UB 尺度的实际 trace 支付集在 D 中有此码。尚未证明任意这样的码都能压到 Θ 的内界以下或下降到较小 L(A,ℝ)。参见 [Larson §3.4、§6.2](https://paulblarson.github.io/Tutorial_AD_plus.pdf)。

**第 3 项：局部 ∞-Borel 码的共同大小界。** [gh_local_prewellorder_code_carrier](../src/References/Woodin/UltimateL_WoodinGHPresentedLengthBound.lean) 在两个同实数模型间，给出同一个小模型序数 μ<Θ，使外模型中所有可由闭图归约至 B 或其补集的全域预良序长度都≤μ；外模型的整个 P(μ) 也在小模型内。常规非严格关系与严格关系都覆盖。证明重建小模型秩，逐值校准对外部满射，再把归约码与求秩的实数打包为一个实数，用对角论证给出统一界，不需从各个满射中同时作选择。这是 [Larson §6.2 定理 6.7](https://paulblarson.github.io/Tutorial_AD_plus.pdf#page=14) 的大小部分。仍未把现有 ∞-Borel 码剪枝为该界以内的码。

**第 3 项：良基无穷布尔图的剪枝与大分支。** [gh_infinitary_boolean_prune](../src/References/Woodin/UltimateL_WoodinGHInfinitaryBooleanPrune.lean) 用一个实际子关系同时删去所有节点中不增加任何真值的子项，在每个实数、每个节点保持原语义；每条保留边有非空、两两不交的首次成功截面。保留子项的任意内部序数枚举产生实际满射。若其长度严格超过刚证的内界，[gh_large_pruned_continuous_pullback](../src/References/Woodin/UltimateL_WoodinGHInfinitaryWadgePull.lean) 用 AD 构造原支付集到该实数预良序的真正连续归约，而非从任意闭关系擅自抽选择函数。剪枝本身还不意味着所有图变小：须把首个大分支之前的小子图拼成有界码，处理无大分支时的全图，并把起始 Suslin 表示接入同一布尔语法。

## 文献怎样用

- [Woodin，*In Search of Ultimate-L*，Theorem 2.4，PDF 第 29 页](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=29)：真类 Woodin 和 UB 的 `A` 给出 `L(A,ℝ) ⊨ AD⁺`；文献中的定理陈述不能当作仓库已有的 Lean 证明。外层 `V` 中 UB 不等于已经给出内层两棵普通树。
- [Steel–Trang，*AD⁺, Derived Models, and Σ₁-Reflection*，Theorem 1](https://math.berkeley.edu/~steel/papers/AD%2Breflection.pdf#page=1)：在 ZF+AD+`V=L(P(ℝ))` 下，AD⁺ 与到 SCS 编码传递载体之并的 Σ₁ 反射等价。这是当前第 4 项的文献来源；要用字面 `R,x,f,g` 实例化，不能将原图或任意实数集当免费参数。
- [Martin–Steel，*The tree of a Moschovakis scale is homogeneous*（论文）](https://doi.org/10.1017/CBO9780511546488.021)：比分标度及当前第 1–2 项的构造来源。对照 [Steel，*The Derived Model Theorem*，Theorem 7.5，PDF 第 39 页](https://math.berkeley.edu/~steel/papers/dm.pdf#page=39)：AD+DCℝ 下 Suslin 且 co-Suslin 与小于 Θ 的齐次树表示等价；该处**没有**补完所需方向的详细证明。
- [Goldberg–Hathaway，v3，Fact 6.1 / Remark 6.2 和 §9](https://arxiv.org/html/2505.01393v3#S6)：不要引用“对任意实数集参数 C 都有 Δ²₁(C) 见证”的错误推广；该版本涉及 C 及其补集上的标度。当前接口不依赖这个参数化推广。

**验收。** 在所用提交上类型检查注册入口 `ExternalProofs.lean`、`CheckExternal.lean`，检查关键声明的 `#print axioms`、全类型及其前提。标准 Lean 元公理与额外对象理论公理不同；不要以 `sorry`、新增公理、仅针对标准自然数或外部良基性的假设填空。文档中的编号不是新分支或新的证明假设。
