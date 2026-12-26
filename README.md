# 固定标记见证与两棵 Suslin 树

[论文主线](https://github.com/Infinilux/ultimate-l-lean/tree/main) · [引用证明](https://github.com/Infinilux/ultimate-l-lean/tree/references) · [固定模型与迹分离](https://github.com/Infinilux/ultimate-l-lean/tree/dot/woodin44-final-20261226) · [分支索引](https://github.com/Infinilux/ultimate-l-lean/blob/main/docs/BRANCHES.md)

本分支保存 [Issue #30](https://github.com/Infinilux/ultimate-l-lean/issues/30) 的专题推导。证明版本 [dd00d002](https://github.com/Infinilux/ultimate-l-lean/commit/dd00d002c1ea9b03832fd4d010e20bd2ce4a34da) 关注指定 Lévy 泛型下的实数空间 ℝ*，以及怎样把给定测试的正负两棵树送回目标模型。先读[模型、参数和复验顺序](Woodin44-Issue30-ActualStarBirth.zh.md)。

## 沿同一组参数读证明

| 入口 | 结论 |
| --- | --- |
| [actual_pair_of_five](UltimateL_WoodinIssue30ActualGroundPair.lean) | 在给定地面和指定参数的条件下得到一对互补树。 |
| [actual_star_pair](UltimateL_WoodinIssue30ActualStarPair.lean) | 逐点识别两棵树在 ℝ* 上的投影。负侧对应 ℝ* 中不属于 `E` 的实数。 |
| [signed_birth_of_five](UltimateL_WoodinIssue30FiveBirth.lean) | 在同一个有界阶段得到正、负投影并集，保留 `x, f, g` 上原测试的成功。 |
| [returns_of_five](UltimateL_WoodinIssue30ReturnFive.lean) | 在给定相容映射、实数空间相合及目标模型所需的 DC 等条件下，把成功见证送回 `N`。 |
| [strict_return_of_five](UltimateL_WoodinIssue30StrictReturn.lean) | 给定 `N` 自己的 Θ 后，两棵树可以共用同一个 α < Θᴺ 和同一个有限词空间。 |

这些定理位于 `UltimateL.Intro.WeakCollapse.Steel66`。应用时要核对地面中的 Woodin 共尾条件、公式和参数的安放，以及返回 `N` 的映射为何相容。直接从原迹条件出发的定理见 [PR #31](https://github.com/Infinilux/ultimate-l-lean/pull/31) 的[ColumnZhuActualTraceEndpoint](https://github.com/Infinilux/ultimate-l-lean/blob/8fd2924f2082186de7945f2a4ed1fdd39cd7f863/src/References/Woodin/ZhuFinal/ColumnZhuActualTraceEndpoint.lean)。

## 两种复验范围

- **根目录专题文件**　先按[推导记录](Woodin44-Issue30-ActualStarBirth.zh.md)列出的顺序查看各个 `.lean` 和同名 `.log`，例如 [StrictReturn 日志](UltimateL_WoodinIssue30StrictReturn.log)。这些独立文件没有全部纳入根目录的 [Lake 配置](lakefile.toml)，[目录检查脚本](scripts/check_layout.py) 会将根目录中的独立模块标为目录外源码。
- **下游条件验收**　[验收说明](scripts/issue30/README.md) 记录 1,545 个依赖模块的检查。[组合定理](scripts/issue30/Issue30CombinedAudit.lean) 仍把 `GhTraced` 下的 `GhMarkedSCSBasis` 作为数学输入，§3.9 还保留背景理论的一致性。

按验收说明备好两个指定提交、[Lean 4.36.0](lean-toolchain) 和[锁定的依赖](lake-manifest.json)后，可在根目录运行下面的命令，复查第二项的固定源码范围。

```sh
python3 scripts/check_issue30.py
```
