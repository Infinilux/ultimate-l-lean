# 论文推理与外部依赖 · 最终发布路径

## 已验证的同工程最终接线

[§3.7 实际推导](../src/Integration/UltimateL_Woodin49.lean) → [Woodin 原模型迹分离](../src/References/Woodin/ZhuFinal/ColumnZhuUltimateTraceSeparation.lean) → [Poveda 推论 3.8/3.9](../src/Integration/UltimateL_PovedaFinal.lean)。最终聚合 `poveda38_final` 不假设待证的反射/尺度回调；`poveda39_final` 保留 `Consistent conjectureTheory`。四个最终入口已经由独立严格构建与第二核实际重放验证，只有标准 Lean 公理。详情见[验证记录](../verification/FINAL_RELEASE.md)。

下列历史路线、条件引理和辅助构造保留下来作为研究交接；旧的剩余前提描述不表示本发布入口仍有这些假设。

## 历史路线与外部依赖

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
| §3.7 | [theorem37_wf](../src/Paper/Section3/UltimateL_WellFoundedTrace.lean) | 外部良基版依赖 `WFComparison`，含可数塔反向、匹配和弱封闭。 |
| §3.8、§3.9 | [cor38_of_pointwise 与 cor39_of_pointwise](../src/Paper/Section3/UltimateL_Intro_TraceCapture.lean) | 需要 `NativeInputs` 和点态捕获。§3.9 还需要相应的一致性前提。 |

**两个范围要分开。** [TraceTests](../src/Paper/Section3/UltimateL_WoodinSealing.lean) 覆盖任意外部可数模型。外部良基模型上的比较结果只覆盖其中一部分。

§3.7 的两个辅助入口为[共尾指标下的迹比较](../src/Support/Forcing/UltimateL_RelativeTrace.lean)和[有界有限前缀下的匹配](../src/Support/Forcing/UltimateL_CollapseCriterion.lean)。两条结果均有适用条件。

## 二、论文调用的外部结果

| 来源 | 论文用到什么 | Lean 中的进度 |
| --- | --- | --- |
| [Steel 推论 4.6](https://math.berkeley.edu/~steel/papers/dm.pdf#page=23) | §3.4 的反向，即扩张中的普遍贝尔集属于原集合族的塔像。项目在 [SteelInclusion](../src/Paper/Section3/UltimateL_CountableSealing.lean) 单列这个目标。 | [full_steel](../src/References/Steel/UltimateL_SteelFullProof.lean) 已覆盖给定完整塔呈示及超紧性等假设的情形。[可数塔](../src/References/Steel/UltimateL_SteelCriterion.lean) 仍需完成。 |
| [Woodin 定理 4.9(2)](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=35) | §3.7 所用的弱封闭结论。 | [theorem37_checked](../src/Paper/Section3/UltimateL_PovedaWeakSealingCitation.lean) 将 `Derives ZFC WeakCollapse.weakSentence` 与塔和匹配条件分开。 |
| [Woodin 注 4.4](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=33) | §3.8 用到的实数幂集与普遍贝尔集族不相等。 | [cor38_and_cor39_checked](../src/Paper/Section3/UltimateL_PovedaCitation.lean) 从 `WoodinChoice` 和 `TraceTests` 得到条件推论。 [等价归约](../src/References/Woodin/UltimateL_WoodinChoiceGamma.lean) 已把此处的选择公理结论化为实际模型 L(ℝ,Γ) 内从 Γ 到序数的单个注入，尚未从 V = Ultimate-L 构造该注入。 |
| [Woodin 2019 年讲义，第 29 页，定理 2.7(1)](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=29) | 项目另选的上游证明路线。在 V = Ultimate-L 下，每个实数 x 都有某个可随 x 变化的普遍贝尔参数 A，使 x 属于 HODᴸ⁽ᴬ˒ℝ⁾。 | [目标句](../src/Support/Descriptive/UltimateL_Intro_PointwiseSentence.lean) 与点态捕获等价。[当前路线](../src/References/Woodin/UltimateL_WoodinBridge.lean) 需要 `CodedDescent`。 |

## 三、项目为 Lean 补写的证明

[测度比较](../src/References/Steel/UltimateL_SteelComparison.lean)、[轨道递归](../src/Support/MeasureSystems/UltimateL_SteelInternalOrbit.lean)、[测度池](../src/Support/MeasureSystems/UltimateL_SteelOrbitPoolBuild.lean) 和 [BaseHit 归约](../src/Support/MeasuredTrees/UltimateL_TdBaseHit.lean) 服务于可数塔反向。这里记录本仓库采用的证明方法，不将具体编码或中间引理归为 Poveda 或 Steel 原文中的步骤。

### Woodin 点态捕获的证明进度

- [局部 UB](../src/References/Woodin/UltimateL_WoodinLocalAbsolute.lean) 与满足 ZF 的秩段内部的 UB 等价。[带标记的编码](../src/References/Woodin/UltimateL_WoodinTaggedCode.lean) 的两个分量都继承局部 UB。
- [部分实数编码](../src/References/Woodin/UltimateL_WoodinPartialLevel.lean) 覆盖整个 Jensen 层时，层的索引严格小于 Θ。这里的编码关系必须是模型内部的集合。
- [AD 向下传递](../src/References/Woodin/UltimateL_WoodinADTransfer.lean) 保留获胜策略。[层的序数定义](../src/References/Woodin/UltimateL_WoodinADLayer.lean) 使用层高和内模型的 Θ，允许参数本身不具有序数定义。
- [capture_at_ad_height](../src/References/Woodin/UltimateL_WoodinADCapture.lean) 要求 L(A,ℝ) 满足 AD，其中的 V_β 满足 ZF，且 x 在对应的相对 Jensen 层上有序数定义。结论是 x 被 A 捕获。这个证明只处理满足上述条件的高度。
- [反例约束](../src/References/Woodin/UltimateL_WoodinADObstruction.lean) 以 WoodinAD 为前提。仍需从大基数前提建立相应的决定性结果，并为反射得到的实数构造合适的参数和层，或证明更一般的层也能完成捕获。

[下游组装](../src/Integration/UltimateL_DownstreamMaster.lean) 展示这些输入足以推出什么。构造出一条条件推导后，仍须逐一给出其前提的证明。
