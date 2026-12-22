# 当前交接

[证明路线](PROOF_MAP.md) · [提交 PR](../CONTRIBUTING.md) · [早期记录](history)

## 分支

从 `main` 开分支并向 `main` 提 PR。[后续证明分支](https://github.com/Infinilux/ultimate-l-lean/compare/main...codex/ground-sound-downstream) 包含尚未并入主线的工作。旧的 `countable-steel-v10` 保留导入历史。

## BaseHit 协作入口

从 [TdBaseHit](../src/Support/MeasuredTrees/UltimateL_TdBaseHit.lean) 的 `InternalRealTower.sections_iff_buildTdTower_base_preimage` 开始。相关构造见 [TdSections](../src/Support/MeasuredTrees/UltimateL_TdSections.lean) 和 [TdTowerBuild](../src/Support/MeasuredTrees/UltimateL_TdTowerBuild.lean)。

- 已有 `base_tag_preimage_exists` 构造原像集合。等价引理把截面条件转为这个集合属于相应测度。
- 仍需对实际构造的树证明每个内部自然数对应的原像有测度一。任意给定的树可能没有节点，证明必须用到所选树与测度的联系。
- 请保留原有定义，给出核心定理的完整类型和 `#print axioms` 结果。若定理仍接收测度一命中作为参数，请标为条件归约。

## 本分支的接入点

- [TdMeasuredPresentation](../src/Support/MeasuredTrees/UltimateL_TdMeasuredPresentation.lean) 中的 `SupportedBaseHit` 写明所用树、测度表和轨道递归。给出这一命题的证明后，`groundSound_of_supported_base_hit` 可以接出 `GroundSound`。
- [SteelOldSupport](../src/Support/Normalization/UltimateL_SteelOldSupport.lean) 已证明 `normalized_iff_represents`。扩张中可使用任意支撑和编号。[SteelExtensionReduction](../src/Support/Normalization/UltimateL_SteelExtensionReduction.lean) 的 `recover_of_represents` 从所有完备度的表示恢复同一个塔内集合。
- 同一文件的 `extensionRepresentation_iff_tree_cardinals` 把剩余目标等价地化成扩张里的问题。给定满足 `TreeBaire` 的实数集和任意内部基数 κ，构造 `Represents`。此等价没有给出所求测度。

## 另两条独立任务

1. [扩张侧测度表示](../src/References/Steel/UltimateL_SteelCriterion.lean) 需要从普遍贝尔性得到所需完备度的相干测度系统。补完 BaseHit 后，此问题仍需解决。
2. [Woodin 点态捕获](../src/References/Woodin/UltimateL_WoodinBridge.lean) 的最终目标为 `Derives ultimateZFC pointwiseSentence`。当前路线需要 `CodedDescent`，不能附加外部良基性。

[下游组装](../src/Integration/UltimateL_DownstreamMaster.lean) 另外列出了比较和主结论需要的输入。[旧日志](../verification) 记录的是导入版本。当下的验证以对应提交的 CI 为准。
