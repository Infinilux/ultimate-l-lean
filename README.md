# Woodin 注 4.4 · 局部 AD⁺ 与 ∞-Borel 归档

[论文主线](https://github.com/Infinilux/ultimate-l-lean/tree/main) · [引用证明](https://github.com/Infinilux/ultimate-l-lean/tree/references) · [固定模型与迹分离](https://github.com/Infinilux/ultimate-l-lean/tree/dot/woodin44-final-20261226) · [分支索引](https://github.com/Infinilux/ultimate-l-lean/blob/main/docs/BRANCHES.md)

本分支的 17 个 ZIP 保存分阶段源码和验证记录。历史文件名中的 **Item3** 指指定主种子模型 `L(A, ℝ)` 内的局部 AD⁺。阅读最终结果只需先看下面两个包。

| 文件 | 包内入口 | 用途 |
| --- | --- | --- |
| [累计源码](Woodin44-Item3-Closed-Verified.zip) | `src/References/Woodin/UltimateL_WoodinGHTracedScaleSource.lean` · `verification/GH_ITEM3_CHECKED.log` | 包含前序 ∞-Borel 增量，给出最终定理和公理检查。 |
| [完整回归记录](Woodin44-Item3-Full-Regression.zip) | `docs/GH_ITEM3_CLOSED.md` · `verification/GH_ITEM3_REGRESSION.log` · `verification/GH_ITEM3_SOURCE_SHA256.txt` | 记录该阶段 2,304 个目标的回归结果及对应源码校验值。 |

## 在归档里查什么

在 `UltimateL.Intro.RankMarker` 命名空间内，`gh_traced_scale_source` 与 `gh_traced_rank_source` 分别提供标度和秩。`gh_traced_infinity_borel_checked` 给出指定模型内实数集的 ∞-Borel 码。最终入口是

```lean
import UltimateL_WoodinGHTracedScaleSource
open UltimateL.Intro.RankMarker

#check gh_traced_local_ad_plus_checked
#print axioms gh_traced_local_ad_plus_checked
```

定理保留 `GhTraced` 的模型范围，包括外部可数的 ZFC 模型、真类多个 Woodin 基数、迹假设和指定的普遍 Baire 种子。固定测试的 Suslin 与余 Suslin 见证属于后续步骤，见[实际迹模型中的双树证明](https://github.com/Infinilux/ultimate-l-lean/blob/8fd2924f2082186de7945f2a4ed1fdd39cd7f863/src/References/Woodin/ZhuFinal/ColumnZhuActualTraceEndpoint.lean)。

## 如何复查历史版本

累计包以 [references 的 10537607](https://github.com/Infinilux/ultimate-l-lean/tree/105376078689f1f79e5c621f188310945aeedf72) 为基线。复现时请在该提交的独立工作目录展开累计源码，按照包内说明使用 [Lean 4.36.0](lean-toolchain) 和[锁定的 YesMetaZFC](lake-manifest.json)。分支根目录的 [ExternalProofs.lean](ExternalProofs.lean) 只会导入已展开和登记的模块，单独运行它不会检查 ZIP 内的证明。
