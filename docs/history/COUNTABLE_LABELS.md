> 可数标签路线的历史快照。当前证明范围见[交接](../HANDOFF.md)。

# 点态捕获与反向包含的核验进度

本分支保留 [HANDOFF.md](HANDOFF.md) 的原目标和原定义。两个目标仍未全部证明。

## Woodin 2.7(1)

[Woodin 2019 第 29 页](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=29) 要求逐个捕获实数。可对照 [Goldberg–Hathaway §9](https://arxiv.org/pdf/2505.01393#page=32) 中从外层 OD 到内层编码的步骤。

- [WoodinCut](../../src/References/Woodin/UltimateL_WoodinCut.lean) 中的 `constructible_in_hod` 证明任意 ZF 模型的可构造集合都属于每个相应的相对 HOD。`capture_constructible` 统一选取整个实数空间作为 UB 参数。
- [WoodinDescent](../../src/References/Woodin/UltimateL_WoodinDescent.lean) 的 `woodin_iff_no_obstruction` 在任意一阶模型的语义下把点态目标化为排除一个相对 HOD 秩初段中的反例。没有给反射模式增加实数参数。
- [WoodinRankCode](../../src/References/Woodin/UltimateL_WoodinRankCode.lean) 的 `od_iff_boundedCode` 和 [WoodinUniform](../../src/References/Woodin/UltimateL_WoodinUniform.lean) 的 `uniform_rank` 使外层 OD 可以用固定公式在一个有界秩中读取。统一界是某个极限序数，尚未证明可取到 Θ 以下。
- `gap_witness` 要求反例在截段内部不可构造，在外层具有统一界以下的 OD 码，同时逃过截段内部所有 UB 参数对应的有界检验。尚缺把外层编码传回截段内部的证明，不能直接沿用外层种子。没有导出无条件的 `Derives ultimateZFC pointwiseSentence`。

## 两种定态塔

[SteelAssembly](../../src/References/Steel/UltimateL_SteelAssembly.lean) 的 `steel_of_selection` 只假定 [SteelBoth](../../src/References/Steel/UltimateL_SteelBoth.lean) 的 `CountableTowerTreeSelection`。完整塔字段由 [SteelFullProof](../../src/References/Steel/UltimateL_SteelFullProof.lean) 的 `full_steel` 给出，不要求外部良基性或树选择。可数塔字段仍是条件结论。

[SteelOneTest](../../src/References/Steel/UltimateL_SteelOneTest.lean) 的 `countable_presentation_unique` 证明每个可数塔窗口的表示唯一，无须外部良基性。`wfSteel_iff_one_local_test` 则证明 `WFSteel ↔ OneLocalTest`：在外部良基的情形，每个窗口只需选一个表示和一个实数空间，验证商模型内的 `LocalTrees`。这条等价不要求外层树对落在像内，也不证明局部检验本身。

- [SteelCountable](../../src/References/Steel/UltimateL_SteelCountable.lean) 从一棵正树的投影分离出原像，再用每个偏序自己的树对证明树判据。[SteelFull](../../src/References/Steel/UltimateL_SteelFull.lean) 对有界坍缩证明任意实数子集有唯一原像。
- [SteelPull](../../src/References/Steel/UltimateL_SteelPull.lean) 的 `force_cover_down` 对外部良基的来源和外部可数的目标下传强迫覆盖。[SteelRange](../../src/References/Steel/UltimateL_SteelRange.lean) 进一步下传旧实数上的投影。
- [SteelCountableProof](../../src/References/Steel/UltimateL_SteelCountableProof.lean) 的 `countable_outer_trees` 用外层 FMW 构造互补树，尚不保证它们在坍缩像内。`realCover_subset_omega` 由特征函数恢复自然数子集；[SteelCoded](../../src/References/Steel/UltimateL_SteelCoded.lean) 的 `realCover_subset_countable` 将它推广到商模型内可数的载体。
- [SteelPullback](../../src/References/Steel/UltimateL_SteelPullback.lean) 的 `countable_real_cover` 和 `countable_pullback_subset` 在实际的可数塔窗口中消去了额外的实数覆盖与数字假设。`countable_tree_pair_preimages` 证明：若外层标签集是商模型中某个至多可数集合的像，则两棵树均有原像。证明先对齐笛卡尔积和有限序列空间，再拉回它们的子集，无须外部良基性。
- **尚缺**：一般 FMW 见证的标签集未必在商模型内可数。外部可数性和序数覆盖都不能提供这个条件。要补全可数塔反向包含，仍需处理一般标签的树选择，或直接证明 `OneLocalTest`。尚无无条件的 `WFSteel`，一般模型版的可数塔反向包含也未证明。

## 复验

```sh
lake update
lake --no-cache --wfail build UltimateL ExternalProofs
lake env lean -DwarningAsError=true CheckExternal.lean
```

`--no-cache` 避免在无对应平台发布包时因下载警告触发 `--wfail`，不会关闭 Lean 检查。[CheckExternal.lean](../../CheckExternal.lean) 含 26 项公理检查、核心类型和接入示例。检查类型时要保留显式参数。公理列表不反映尚未提供的命题前提。
