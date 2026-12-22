# 当前交接

[证明路线](PROOF_MAP.md) · [提交 PR](../CONTRIBUTING.md) · [早期记录](history)

## 分支

原文推理在 [main](https://github.com/Infinilux/ultimate-l-lean/tree/main) 上维护，引用定理在 [references](https://github.com/Infinilux/ultimate-l-lean/tree/references) 上补证。协作者的 PR 仍以 `main` 为目标。参考[原文出处](collab-source-map.md)和[两条分支的差异](https://github.com/Infinilux/ultimate-l-lean/compare/main...references)。

## BaseHit 与 GroundSound

[证明路线](BASE_HIT.md)从 [TdBaseHit](../src/Support/MeasuredTrees/UltimateL_TdBaseHit.lean) 的 `InternalRealTower.sections_iff_buildTdTower_base_preimage` 接入。

- [`RQNodeData.exists_base_hit`](../src/Support/MeasuredTrees/UltimateL_TdHitProjection.lean) 统一构造树，并证明每个内部长度上的精确命中原像属于原测度。
- [`RQNodeData.measured_tree`](../src/Support/MeasuredTrees/UltimateL_TdMeasuredRepresentation.lean) 把截面、相干性和下降拉回组装成测度表示，同时给出普通投影与测度投影的等价判别。
- [`Measure.groundSound`](../src/Support/MeasuredTrees/UltimateL_TdGroundSound.lean) 给出 `GroundSound`。[CheckExternal](../CheckExternal.lean) 展开检查了所用的定理和公理，并在 `steel_of_systems` 中只保留扩张侧的 `ExtensionRepresentation`。

## 第 3.7 节已解除，剩余缺口

[可数塔 Steel 反向包含](../src/Integration/UltimateL_WeakTowerSteel.lean)与[匹配坍缩](../src/Integration/UltimateL_MatchingUB.lean)已接入 `towerAndMatching`。`countable_matching` 包括外部非良基的可数基模型。详见[证明路线](COFINAL_GROUNDED.md)。

1. [Woodin 4.9(2) 与第 3.7 节](../src/Integration/UltimateL_Woodin49.lean) 已由 `woodin49`（`Derives ZFC WeakCollapse.weakSentence`）和 `poveda37_derivation`（`Derives (withWoodins supercompactSentence) traceSentence`）证明，`WeakCollapse.trace_tests` 随之无条件成立。第 3.8、3.9 节还需 Woodin 注 4.4 的 `WoodinChoice`，或更弱的 `WoodinFree`（`cor38_of_free`、`cor39_of_free`）；不可证性推论另保留一致性前提。
2. 另一条路线中，[Woodin 点态捕获](../src/References/Woodin/UltimateL_WoodinBridge.lean) 的最终目标为 `Derives ultimateZFC pointwiseSentence`。当前路线需要 `CodedDescent`，不能附加外部良基性。
3. `steel_of_systems` 路线还保留扩张侧的 `ExtensionRepresentation` 输入；可数塔的独立证明不依赖它。

代码整理（已做）：[下游组装](../src/Integration/UltimateL_DownstreamMaster.lean) 的 `MinimalObligations` 已瘦身到只剩 `extensionRep` 与 `codedDescentAtGap`（`CodedBuilderObligations` 只剩 `extensionRep` 与 `codedBuilder`）；`groundMeasured`、`matchingUB`、`traceTests`、`wfWeak` 分别由 `groundMeasured_proved`（经 `Measure.groundSound`）、`matchingUB_proved`（`Sealing.matchingUB`）、`traceTests_proved`（`WeakCollapse.trace_tests`）、`wfWeak_proved`（`trace_tests.weak`）无条件解除。

[旧日志](../verification) 记录的是导入版本。当下的验证以对应提交的 CI 为准。
