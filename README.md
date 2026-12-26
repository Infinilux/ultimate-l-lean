# 固定标记图的极小性与 Wadge 秩

[论文主线](https://github.com/Infinilux/ultimate-l-lean/tree/main) · [引用证明](https://github.com/Infinilux/ultimate-l-lean/tree/references) · [固定模型与迹分离](https://github.com/Infinilux/ultimate-l-lean/tree/dot/woodin44-final-20261226) · [分支索引](https://github.com/Infinilux/ultimate-l-lean/blob/main/docs/BRANCHES.md)

本分支保存 [PR #29](https://github.com/Infinilux/ultimate-l-lean/pull/29) 的证明版本 [78336529](https://github.com/Infinilux/ultimate-l-lean/commit/7833652926c3d6c7606ec59422e25b9cefa877d6)，已合入 [references](https://github.com/Infinilux/ultimate-l-lean/commit/f024b76b996d03443343c77faa58b19bf8cb6ba0)。它分析一个假定的 `GhIndexedGap`。固定原模型、`x, f, g` 和 `decode` 后，比较最小成功图的秩与模型所遗漏的 Wadge 秩。

## 三个容易混淆的序数

| 符号 | 含义 | 在哪里核对 |
| --- | --- | --- |
| β | 解码所在的 Jensen 层 `U = J_β(S)` 的高度 | [gh_fixed_min_native_cof_omega](src/References/Woodin/UltimateL_WoodinGHLocalFixedHighCof.lean) |
| ζ | `FirstOmitted U P rank ζ` 指定的首遗漏 Wadge 秩 | [RouteAUltimate](src/References/Woodin/RouteAUltimate.lean) |
| δ | 首次存在 `¬ GhPresented` 的实数集的 Wadge 秩 | [RouteBFixedCut](src/References/Woodin/RouteBFixedCut.lean) |

## 如何读三个定理

- **共尾性**　`marked_minimum_first_omitted_has_cofinality_omega` 在 ζ 为极限序数的前提下，给出对象模型内 ζ 的共尾性为 ω。这里要保留原标记图、极小性、就绪条件和排序数据。
- **严格不等式**　`fixed_gap_first_unpresented_strict_below_first_omitted` 找到秩为 δ 的不可呈示集合，同时证明 δ 以下的集合都有呈示，且 δ < ζ。
- **精确秩**　[RouteCExact](src/References/Woodin/RouteCExact.lean) 的 `marked_minimum_exact_first_omitted_selfdual` 证明最小成功图 `E` 的秩恰为 ζ，且 `E` 可 Wadge 归约到其补集。

这些定理刻画假定反例的结构。要从原迹条件得到一个可呈示的真实成功见证，见 [PR #31](https://github.com/Infinilux/ultimate-l-lean/pull/31) 的[固定模型证明](https://github.com/Infinilux/ultimate-l-lean/blob/8fd2924f2082186de7945f2a4ed1fdd39cd7f863/src/References/Woodin/ZhuFinal/ColumnZhuActualTraceEndpoint.lean)。

## 在本分支复验

本分支的 [旧版目录检查脚本](scripts/check_layout.py) 仅识别 `UltimateL_` 开头的导入名，会漏计 `Route` 和 `UBScale` 模块。可在 [ExternalProofs.lean](ExternalProofs.lean) 中核对实际导入。

在仓库根目录使用 Python 3.11+、[Lean 4.36.0](lean-toolchain) 和[锁定的 YesMetaZFC](lake-manifest.json)。

```sh
lake update
lake --wfail build
lake --wfail build ExternalProofs
lake env lean -DwarningAsError=true CheckExternal.lean
```

两个构建目标分别对应 [UltimateL.lean](UltimateL.lean) 和 [ExternalProofs.lean](ExternalProofs.lean)。在 [CheckExternal.lean](CheckExternal.lean) 中同时看定理类型和 `#print axioms`，定理参数中的假设只在类型里显示。
