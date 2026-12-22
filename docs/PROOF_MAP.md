# 论文推理与外部依赖

[首页](../README.md) · [交接](HANDOFF.md) · [目录](MODULES.md)

这里按一条结果在证明中承担的任务分类。章节编号对应 [Poveda 手稿](https://alejandropovedaruzafa.com/wp-content/uploads/2026/12/Arxiv.pdf#page=15)，外部文献见[出处对照](collab-source-map.md)。一个模块可能同时含有论文命题和辅助引理，目录名不表示每行证明都出自同一作者。

## 一、Poveda 论文里的推导

| 位置 | 项目中的入口 | 读证明时需核对的条件 |
| --- | --- | --- |
| §2.1 | [theorem_2_1](../src/Paper/Section2/UltimateL_TowerMaximality.lean) | 从给定塔、泛型和超紧性得到极大性，去掉了旧版的外部良基假设。 |
| §2.6、§2.8 | [lemma_2_6_all 与 lemma_2_8_all](../src/Paper/Section2/UltimateL_CaptureComplete.lean) | 保留塔数据和局部条件。 |
| §3.2 | [theorem32_exact](../src/Paper/Section3/UltimateL_TreeComplement.lean) | 对 ZFC 模型中的实数子集，连接拓扑定义与强迫互补树。 |
| §3.3 | [lemma33_forced_at](../src/Paper/Section3/UltimateL_TopologicalPreservation.lean) | 局部化到单个强迫条件。 |
| §3.4、注 3.5 | [remark35_wf 与 theorem34_wf](../src/Paper/Section3/UltimateL_WellFoundedSealing.lean) | 正向包含可单独使用。两塔等式的反向需要下表的 Steel 输入。 |
| §3.7 | [GroundedMatchInputs.theorem37](../src/Integration/UltimateL_OriginalFinalInference.lean) | 适用于任意 ZFC 基模型；极大性已证，仍需实际匹配的数据、可数塔的 Steel 反向包含和 Woodin 4.9(2)。 |
| §3.8、§3.9 | [GroundedMatchInputs.cor38_and_cor39](../src/Integration/UltimateL_OriginalFinalInference.lean) | 在上一行条件上加入 Woodin 注 4.4 的选择公理结论；得到 §3.8 和任意模型中不存在候选内模型。关于一致理论不能证明统一可定义候选的结论保留其一致性前提。不另设 `TraceTests` 或点态捕获。 |

**两个范围要分开。** [TraceTests](../src/Paper/Section3/UltimateL_WoodinSealing.lean) 覆盖任意外部可数模型。外部良基模型上的比较结果只覆盖其中一部分。

§3.7 的两个辅助入口为[共尾指标下的迹比较](../src/Support/Forcing/UltimateL_RelativeTrace.lean)和[有界有限前缀下的匹配](../src/Support/Forcing/UltimateL_CollapseCriterion.lean)。两条结果均有适用条件。

## 二、论文调用的外部结果

| 来源 | 论文用到什么 | Lean 中的进度 |
| --- | --- | --- |
| [Steel 推论 4.6](https://math.berkeley.edu/~steel/papers/dm.pdf#page=23) | §3.4 的反向，即扩张中的普遍贝尔集属于原集合族的塔像。项目在 [SteelInclusion](../src/Paper/Section3/UltimateL_CountableSealing.lean) 单列这个目标。 | [full_steel](../src/References/Steel/UltimateL_SteelFullProof.lean) 已覆盖给定完整塔呈示及超紧性等假设的情形。[可数塔](../src/References/Steel/UltimateL_SteelCriterion.lean) 仍需完成。 |
| [Woodin 定理 4.9(2)](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=35) | §3.7 所用的弱封闭结论。 | [theorem37_checked](../src/Paper/Section3/UltimateL_PovedaWeakSealingCitation.lean) 将 `Derives ZFC WeakCollapse.weakSentence` 与塔和匹配条件分开。 |
| [Woodin 注 4.4](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=33) | §3.8 用到的实数幂集与普遍贝尔集族不相等。 | [cor38_and_cor39_checked](../src/Paper/Section3/UltimateL_PovedaCitation.lean) 从 `WoodinChoice` 和 `TraceTests` 得到条件推论。 |
| [Woodin 2019 年讲义，第 29 页，定理 2.7(1)](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=29) | 项目另选的上游证明路线。在 V = Ultimate-L 下，每个实数 x 都有某个可随 x 变化的普遍贝尔参数 A，使 x 属于 HODᴸ⁽ᴬ˒ℝ⁾。 | [目标句](../src/Support/Descriptive/UltimateL_Intro_PointwiseSentence.lean) 与点态捕获等价。[当前路线](../src/References/Woodin/UltimateL_WoodinBridge.lean) 需要 `CodedDescent`。 |

## 三、项目为 Lean 补写的证明

[测度比较](../src/References/Steel/UltimateL_SteelComparison.lean)、[轨道递归](../src/Support/MeasureSystems/UltimateL_SteelInternalOrbit.lean)、[测度池](../src/Support/MeasureSystems/UltimateL_SteelOrbitPoolBuild.lean) 和 [BaseHit 证明](BASE_HIT.md) 服务于可数塔反向。[`Measure.groundSound`](../src/Support/MeasuredTrees/UltimateL_TdGroundSound.lean) 消去了基模型这一侧的前提，扩张侧仍需 `ExtensionRepresentation`。这里记录本仓库采用的证明方法，不将具体编码或中间引理归为 Poveda 或 Steel 原文中的步骤。

[下游组装](../src/Integration/UltimateL_DownstreamMaster.lean) 展示这些输入足以推出什么。构造出一条条件推导后，仍须逐一给出其前提的证明。
