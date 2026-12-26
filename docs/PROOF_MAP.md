# 论文推理与外部依赖

[首页](../README.md) · [分支索引](BRANCHES.md) · [交接](HANDOFF.md) · [目录](MODULES.md)

这里按一条结果在证明中承担的任务分类。章节编号对应 [Poveda 手稿](https://alejandropovedaruzafa.com/wp-content/uploads/2026/12/Arxiv.pdf#page=15)，外部文献见[出处对照](collab-source-map.md)。一个模块可能同时含有论文命题和辅助引理，目录名不表示每行证明都出自同一作者。

## 原论文推理路径

| 位置 | 项目中的入口 | 读证明时需核对的条件 |
| --- | --- | --- |
| §2.1 | [theorem_2_1](../src/Paper/Section2/UltimateL_TowerMaximality.lean) · [theorem_2_1_piTwo](../src/Paper/Section2/UltimateL_PiTwoTower.lean) | 给定塔、泛型及超紧性。前者处理矩阵形式，后者由 [normal_form](../src/Paper/Section2/UltimateL_PiTwoNormal.lean) 消去正规化前提，覆盖带一个集合参数的 Π₂ 公式。 |
| §2.6、§2.8 | [lemma_2_6_all 与 lemma_2_8_all](../src/Paper/Section2/UltimateL_CaptureComplete.lean) | 保留塔数据和局部条件。 |
| §3.2 | [theorem32_exact](../src/Paper/Section3/UltimateL_TreeComplement.lean) | 对 ZFC 模型中的实数子集，连接拓扑定义与强迫互补树。 |
| §3.3 | [lemma33_forced_at](../src/Paper/Section3/UltimateL_TopologicalPreservation.lean) | 局部化到单个强迫条件。 |
| §3.4、注 3.5 | [theorem34_both_sc](../src/Integration/UltimateL_WeakTowerSteel.lean) | 超紧基数及真类 Woodin 基数假设下得到两种塔的强迫结论。 |
| §3.7 | [poveda37_derivation](../src/Integration/UltimateL_Woodin49.lean) | `Derives (withWoodins supercompactSentence) traceSentence`。`poveda37` 适用于满足相应大基数条件的任意 ZFC 模型。 |
| §3.8 | [native_cor38](../src/Paper/Section3/UltimateL_Intro_Main.lean) | `WeakCollapse.trace_tests.inputs` 提供 `NativeInputs`，另需 `CountableSeparation`。 |
| §3.9 | [refute_candidate 与 native_no_definable_candidate](../src/Paper/Section3/UltimateL_Intro_Main.lean) | 从 `Cor38` 可排除候选模型。不可证性推论另需 `Consistent conjectureTheory`。 |

**两个范围要分开。** [TraceTests](../src/Paper/Section3/UltimateL_WoodinSealing.lean) 覆盖任意外部可数模型。外部良基模型上的比较结果只覆盖其中一部分。

[匹配的构造](COFINAL_GROUNDED.md)通过小商吸收和塔内初段力迫给出 `countable_matching`，可直接用于任意模型版的 `TraceTests`。

## 引用部分推理路径

| 来源 | 论文用到什么 | Lean 中的进度 |
| --- | --- | --- |
| [Steel 推论 4.6](https://math.berkeley.edu/~steel/papers/dm.pdf#page=23) | §3.4 的反向，即扩张中的普遍贝尔集属于原集合族的塔像。项目在 [SteelInclusion](../src/Paper/Section3/UltimateL_CountableSealing.lean) 单列这个目标。 | [full_steel](../src/References/Steel/UltimateL_SteelFullProof.lean) 已覆盖给定完整塔呈示及超紧性等假设的情形。[countableTowerSteel](../src/Integration/UltimateL_WeakTowerSteel.lean) 给出可数塔的反向包含。 |
| [Woodin 定理 4.9(2)](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=35) | §3.7 所用的弱封闭结论。 | [woodin49](../src/Integration/UltimateL_Woodin49.lean) 已证 `Derives ZFC WeakCollapse.weakSentence`。 |
| [Woodin 注 4.4](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=33) | §3.8 用到的实数幂集与普遍贝尔集族不相等。 | [cor38_and_cor39_checked](../src/Paper/Section3/UltimateL_PovedaCitation.lean) 从 `WoodinChoice` 和 `TraceTests` 得到条件推论。[更弱的充分条件](../src/Support/Descriptive/UltimateL_Intro_Separation.lean)是 `WoodinFree`。 |
| [Woodin 2019 年讲义，第 29 页，定理 2.7(1)](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=29) | 项目另选的上游证明路线。在 V = Ultimate-L 下，每个实数 x 都有某个可随 x 变化的普遍贝尔参数 A，使 x 属于 HODᴸ⁽ᴬ˒ℝ⁾。 | [目标句](../src/Support/Descriptive/UltimateL_Intro_PointwiseSentence.lean) 与点态捕获等价。[pointwise_of_coded_descent](../src/References/Woodin/UltimateL_WoodinBridge.lean) 使用 `CodedDescent`。[下游组装](../src/Integration/UltimateL_DownstreamMaster.lean) 只要求 `CodedDescentAtGap`。 |

## 其他

以下是项目为 Lean 形式化补写的辅助证明。

[测度比较](../src/References/Steel/UltimateL_SteelComparison.lean)、[轨道递归](../src/Support/MeasureSystems/UltimateL_SteelInternalOrbit.lean)、[测度池](../src/Support/MeasureSystems/UltimateL_SteelOrbitPoolBuild.lean) 和 [BaseHit 证明](BASE_HIT.md) 服务于可数塔反向。[`Measure.groundSound`](../src/Support/MeasuredTrees/UltimateL_TdGroundSound.lean) 消去了基模型这一侧的前提，`steel_of_systems` 的扩张侧输入为 `ExtensionRepresentation`。独立的 `countableTowerSteel` 通过弱齐次表示和塔内投影得到结论。这里记录本仓库采用的证明方法，不将具体编码或中间引理归为 Poveda 或 Steel 原文中的步骤。

[交接表](HANDOFF.md)按新定理的结论列出了可用的推导，以及各条路线仍需核对的前提。
