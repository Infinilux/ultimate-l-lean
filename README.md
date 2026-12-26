# 普遍 Baire 集的序数标度与共同迹模型

[论文主线](https://github.com/Infinilux/ultimate-l-lean/tree/main) · [引用证明](https://github.com/Infinilux/ultimate-l-lean/tree/references) · [固定模型与迹分离](https://github.com/Infinilux/ultimate-l-lean/tree/dot/woodin44-final-20261226) · [分支索引](https://github.com/Infinilux/ultimate-l-lean/blob/main/docs/BRANCHES.md)

本分支保存 [PR #28](https://github.com/Infinilux/ultimate-l-lean/pull/28) 的证明版本 [8ff2470d](https://github.com/Infinilux/ultimate-l-lean/commit/8ff2470dc5e35a6b4d1a73e7b73a07b4b3208ed2)，已合入 [references](https://github.com/Infinilux/ultimate-l-lean/commit/27ee9618aea6ac4c569c81011f67c8e7fc9c1554)。核心问题是如何把每个普遍 Baire 集的标度用于同一个迹模型里的所有投影树。

## 从单个集合到共同模型

1. [UBScaleSourceFinal](src/References/Woodin/UBScaleSourceFinal.lean) 中的 `ub_source_scale_l` 在外部可数的 ZFC 模型和真类多个 Woodin 基数假设下，从 `AllTreeTests` 构造给定集合的序数标度。`ActualUBOrdinalScale` 记录标度值、比较关系和极限条件。
2. [UBScaleGhTraceComplete](src/References/Woodin/UBScaleGhTraceComplete.lean) 中的 `gh_individually_ub_scale_l` 通过 [gh_source_certificate](src/References/Woodin/UBScaleGhAdapter.lean) 将普遍 Baire 假设转成树测试，并给出 `GhIndividuallyUBScale`。这一步尚未使用迹假设。
3. 同一文件中的 `gh_trace_common_ad_scale_cover_l` 再使用 `TopGamma`、`Trace` 和两个 `Seed`。记小模型为 `L = L(A, ℝ)`，共同迹模型为 `D = L(Γ, ℝ)`。结论给出 `D ⊨ AD`、保留底层对象和实数空间的 `FullMap L D`，以及对每个 `B ⊆ ℝ`、`B ∈ L` 在 `D` 中精确投影到其像的树。

树所在的模型决定了这一步的用途。要在 **L 内部** 得到局部 AD⁺ 和固定测试的双树，分别见 [∞-Borel 归档](https://github.com/Infinilux/ultimate-l-lean/tree/woodin44-item3-infinity-borel) 和[固定模型定理](https://github.com/Infinilux/ultimate-l-lean/blob/8fd2924f2082186de7945f2a4ed1fdd39cd7f863/src/References/Woodin/ZhuFinal/ColumnZhuActualTraceEndpoint.lean)。

## 在本分支复验

本分支的 [旧版目录检查脚本](scripts/check_layout.py) 仅识别 `UltimateL_` 开头的导入名，会漏计 `UBScale` 模块。可在 [ExternalProofs.lean](ExternalProofs.lean) 中核对实际导入。

在仓库根目录使用 Python 3.11+、[Lean 4.36.0](lean-toolchain) 和[锁定的 YesMetaZFC](lake-manifest.json)。

```sh
lake update
lake --wfail build
lake --wfail build ExternalProofs
lake env lean -DwarningAsError=true CheckExternal.lean
```

两个构建目标分别对应 [UltimateL.lean](UltimateL.lean) 和 [ExternalProofs.lean](ExternalProofs.lean)。在 [CheckExternal.lean](CheckExternal.lean) 中同时看定理类型和 `#print axioms`，定理参数中的假设只在类型里显示。
