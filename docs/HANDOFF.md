# §3.8–3.9 证明交接

[首页](../README.md) · [证明路线](PROOF_MAP.md) · [提交 PR](../CONTRIBUTING.md) · [接口检查](../CheckExternal.lean)

## 从主线结论反查前提

先看 [UltimateL.Intro](../src/Paper/Section3/UltimateL_Intro_Main.lean) 的两个定理。它们共用 `NativeInputs.{0}` 和 `CountableSeparation`。

- §3.8 的 `native_cor38` 给出 `Derives ultimateZFC (negative supercompactSentence)`。
- §3.9 的 `native_no_definable_candidate` 再用 `Consistent conjectureTheory`，得到 `¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ`。

[WeakCollapse.trace_tests](../src/Integration/UltimateL_Woodin49.lean) 经 [TraceTests.inputs](../src/Paper/Section3/UltimateL_WoodinSealing.lean) 已提供第一项。**直接路线剩下的输入是 `CountableSeparation`**。它要求对每个外部可数、满足相应 Ultimate 条件的 ZFC 模型，在给定实数空间和 `TopGamma` 时推出 `¬ Trace`。这里不能加上外部良基性。

## 新证明能接到哪一步

下表按 PR 实际导出的结论选择入口。各行给出可选路线，无需同时证明所有条件。

| 新证明提供什么 | 在哪里使用 | 复核要点 |
| --- | --- | --- |
| `CountableSeparation` | [§3.8 和 §3.9](../src/Paper/Section3/UltimateL_Intro_Main.lean) | 与 `WeakCollapse.trace_tests.inputs` 一起传给上述两个定理。 |
| `Derives ultimateZFC (negative traceSentence)` | [references 的标记迹路线](https://github.com/Infinilux/ultimate-l-lean/blob/references/docs/GH_MARKED_TRACE_HANDOFF.md) | 检查导出定理是否仍需局部下降、反射或见证等参数。用 Lean 展示如何从否定迹句推出主线的分离结论或最终推论。 |
| `WoodinFree` 或 `WoodinChoice` | [选择、自由超滤与分离](../src/Support/Descriptive/UltimateL_Intro_Separation.lean) | `WoodinChoice.free` 将选择公理化为自由超滤的存在性。若已证明 `WoodinFree`，可直接用 `WoodinFree.separation` 得到分离。 |
| `CodedDescentAtGap` 或 `UniformCodedBuilder` | [点态捕获及下游组装](../src/Integration/UltimateL_DownstreamMaster.lean) | `MinimalObligations.all_main_results` 使用前者。`CodedBuilderObligations.toMinimal` 把后者转为前者。完整的 [CodedDescent](../src/References/Woodin/UltimateL_WoodinBridge.lean) 也是充分条件。 |

## 已接入的工作

- [可数塔与坍缩匹配](COFINAL_GROUNDED.md)给出 `countableTowerSteel` 和 `countable_matching`。[towerAndMatching](../src/Integration/UltimateL_MatchingUB.lean) 把它们与极大性合在一起。
- [Woodin 4.9(2) 和 §3.7](../src/Integration/UltimateL_Woodin49.lean) 分别给出 `woodin49` 和 `poveda37_derivation`。后者的类型为 `Derives (withWoodins supercompactSentence) traceSentence`。
- [BaseHit 证明](BASE_HIT.md)经 [exists_base_hit](../src/Support/MeasuredTrees/UltimateL_TdHitProjection.lean)、[measured_tree](../src/Support/MeasuredTrees/UltimateL_TdMeasuredRepresentation.lean) 得到 [groundSound](../src/Support/MeasuredTrees/UltimateL_TdGroundSound.lean)。[steel_of_systems](../src/References/Steel/UltimateL_SteelCriterion.lean) 仍使用 `ExtensionRepresentation`。主线的可数塔证明走独立路线，已绕开这个输入。

## 从 references 接入 main

先核对[分支差异](https://github.com/Infinilux/ultimate-l-lean/compare/main...references)和新定理的依赖。两个分支各有独立进展，尤其要保留 `main` 上的 §2.1、§3.7 和下游组装。合并共享文件时逐项核对模块、导入和接口测试，避免整份覆盖。具体操作见[贡献指南](../CONTRIBUTING.md)。

[历史交接](history/HANDOFF.md)和 [v10 日志](../verification)记录旧版本。复核新证明时请使用对应提交的构建结果。
