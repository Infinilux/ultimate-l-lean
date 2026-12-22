# 点态捕获与反向包含的核验进度

本分支保留 [HANDOFF.md](HANDOFF.md) 的原目标和原定义。两个目标仍未全部证明。

## Woodin 2.7(1)

[Woodin 2019 第 29 页](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=29) 要求逐个捕获实数。可对照 [Goldberg–Hathaway §9](https://arxiv.org/pdf/2505.01393#page=32) 中从外层 OD 到内层编码的步骤。

- [WoodinCut](UltimateL_WoodinCut.lean) 中的 `constructible_in_hod` 证明任意 ZF 模型的可构造集合都属于每个相应的相对 HOD。`capture_constructible` 统一选取整个实数空间作为 UB 参数。
- [WoodinDescent](UltimateL_WoodinDescent.lean) 的 `woodin_iff_no_obstruction` 在任意一阶模型的语义下把点态目标化为排除一个相对 HOD 秩初段中的反例。没有给反射模式增加实数参数。
- [WoodinRankCode](UltimateL_WoodinRankCode.lean) 的 `od_iff_boundedCode` 和 [WoodinUniform](UltimateL_WoodinUniform.lean) 的 `uniform_rank` 使外层 OD 可以用固定公式在一个有界秩中读取。统一界是某个极限序数，尚未证明可取到 Θ 以下。
- `gap_witness` 要求反例在截段内部不可构造，在外层具有统一界以下的 OD 码，同时逃过截段内部所有 UB 参数对应的有界检验。尚缺把外层编码传回截段内部的证明，不能直接沿用外层种子。没有导出无条件的 `Derives ultimateZFC pointwiseSentence`。

## 两种定态塔

[SteelBoth](UltimateL_SteelBoth.lean) 的 `steel_of_selection` 接入 `WFSteel` 的两个字段，假定 `TowerTreeSelection`。完整塔使用 `TowerCopy.exists_map` 得到无界商映射，并逐点比较所有有界代表。可数塔使用给定的坍缩。`tower_ordinals` 保证两塔均覆盖所有序数。

- [SteelCountable](UltimateL_SteelCountable.lean) 从一棵正树的投影分离出原像，再用每个偏序自己的树对证明树判据。[SteelFull](UltimateL_SteelFull.lean) 对有界坍缩证明任意实数子集有唯一原像。
- [SteelPull](UltimateL_SteelPull.lean) 的 `force_cover_down` 对外部良基的来源和外部可数的目标下传强迫覆盖。[SteelRange](UltimateL_SteelRange.lean) 进一步下传旧实数上的投影。
- 缺口是为每个相关偏序选取同在坍缩像中的两棵树。外层 FMW 提供树对，但没有直接给出这两棵树的原像。已证序数覆盖不能代替树的覆盖。尚无无条件的 `WFSteel`，一般模型版也未证明。

## 复验

```sh
lake update
lake --wfail build
lake env lean -DwarningAsError=true CheckExternal.lean
```

[CheckExternal.lean](CheckExternal.lean) 含 15 项公理检查、核心类型和两个有条件的接入示例。检查类型时要保留显式参数。公理列表不反映尚未提供的命题前提。
