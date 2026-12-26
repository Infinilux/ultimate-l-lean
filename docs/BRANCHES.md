# 分支索引

[首页](../README.md) · [证明路线](PROOF_MAP.md) · [全部分支](https://github.com/Infinilux/ultimate-l-lean/branches) · [待审 PR](https://github.com/Infinilux/ultimate-l-lean/pulls)

按分支承担的证明任务归类。分支名链接到最新内容，提交号固定到 2026-12-26 核对的版本。

## 原论文推理路径

沿 Poveda 原文，从[第 2 节的定态塔](../src/Paper/Section2)读到[第 3 节的比较与推论](../src/Paper/Section3)。重点是论文如何使用引用结果，以及各结论保留了哪些前提。

| 分支 | 证明内容或材料 | 状态 | 核对版本 |
| --- | --- | --- | --- |
| [`main`](https://github.com/Infinilux/ultimate-l-lean/tree/main) | Poveda §2–§3 的推导和已接入的引用结果。§3.8–3.9 见[主线接口](../src/Paper/Section3/UltimateL_Intro_Main.lean)。 | 默认分支 | [`dc9a2bae`](https://github.com/Infinilux/ultimate-l-lean/commit/dc9a2baeab36e220311a2cb6bdbc105d365dc023) |

## 引用部分推理路径

从论文调用的外部结果向上追溯。§3.4 对应 Steel 推论 4.6，§3.7 对应 Woodin 定理 4.9(2)，§3.8–3.9 涉及 Woodin 注 4.4。参见[文献出处](collab-source-map.md)和[接入条件](HANDOFF.md)。

| 分支 | 证明内容或材料 | 状态 | 核对版本 |
| --- | --- | --- | --- |
| [`references`](https://github.com/Infinilux/ultimate-l-lean/tree/references) | 汇集 Steel 和 Woodin 的引用证明。查看[与主线的差异](https://github.com/Infinilux/ultimate-l-lean/compare/main...references)。 | 引用证明汇总分支 | [`79c084f9`](https://github.com/Infinilux/ultimate-l-lean/commit/79c084f9df3ff5845f623b4f91df620f3caba0c9) |
| [`dot/woodin44-final-20261226`](https://github.com/Infinilux/ultimate-l-lean/tree/dot/woodin44-final-20261226) | Woodin 注 4.4 的固定模型 SCS 反射与迹分离。新增 2,100 个源码模块，已更新 Lake 和外部证明入口。 | [PR #31](https://github.com/Infinilux/ultimate-l-lean/pull/31) 草稿，目标为 `references` | [`554353e6`](https://github.com/Infinilux/ultimate-l-lean/commit/554353e64d1ea86f73d159143422b5c32f4e4676) |
| [`woodin44-item4-marked-scs`](https://github.com/Infinilux/ultimate-l-lean/tree/woodin44-item4-marked-scs) | 固定标记见证及双树的序数界。见 [Issue #30](https://github.com/Infinilux/ultimate-l-lean/issues/30) 和[条件接口验收记录](https://github.com/Infinilux/ultimate-l-lean/blob/dd00d002c1ea9b03832fd4d010e20bd2ce4a34da/scripts/issue30/README.md)。 | 有独立改动 | [`dd00d002`](https://github.com/Infinilux/ultimate-l-lean/commit/dd00d002c1ea9b03832fd4d010e20bd2ce4a34da) |
| [`dot/4.4-verified-2026-12-23-batch8`](https://github.com/Infinilux/ultimate-l-lean/tree/dot/4.4-verified-2026-12-23-batch8) | 解码器、带名极小元和一元迹公式。25 个新增模块在本次核对的 `references` 中没有同名文件。 | 待比对 | [`c2a6be54`](https://github.com/Infinilux/ultimate-l-lean/commit/c2a6be5480926d2f06dadea35715a428bbd95d9a) |
| [`dot/4.4-verified-2026-12-23`](https://github.com/Infinilux/ultimate-l-lean/tree/dot/4.4-verified-2026-12-23) | Martin–Steel 与固定真值极小元。16 个新增模块中 15 个与 `references` 一致，`GHMartinStemTransport` 仍有差异。 | 待比对 | [`ed99cf7f`](https://github.com/Infinilux/ultimate-l-lean/commit/ed99cf7fb88300efdffb280c2030b21f36ef2de2) |
| [`dot/woodin44-ub-scale-trace-20261224`](https://github.com/Infinilux/ultimate-l-lean/tree/dot/woodin44-ub-scale-trace-20261224) | UB 序数标度与 GH 迹覆盖。 | [PR #28](https://github.com/Infinilux/ultimate-l-lean/pull/28) 已合入 `references` | [`8ff2470d`](https://github.com/Infinilux/ultimate-l-lean/commit/8ff2470dc5e35a6b4d1a73e7b73a07b4b3208ed2) |
| [`dot/woodin44-fixed-minimum-20261224`](https://github.com/Infinilux/ultimate-l-lean/tree/dot/woodin44-fixed-minimum-20261224) | 固定标记极小元、共尾性与 Wadge 切口。 | [PR #29](https://github.com/Infinilux/ultimate-l-lean/pull/29) 已合入 `references` | [`78336529`](https://github.com/Infinilux/ultimate-l-lean/commit/7833652926c3d6c7606ec59422e25b9cefa877d6) |

## 其他

这里收录项目自行探索的备选方法和只存放验证材料的分支。相关文件可用于复核证明或比较不同构造。

| 分支 | 证明内容或材料 | 状态 | 核对版本 |
| --- | --- | --- | --- |
| [`proof/seed-without-measures`](https://github.com/Infinilux/ultimate-l-lean/tree/proof/seed-without-measures) | 探索通过种子截面和受限 Γ 测试处理下降问题。`GHFiniteStrict` 和 `GHTraceStrict` 各有独立改动。 | 备选路线，保留比对 | [`15fe1baa`](https://github.com/Infinilux/ultimate-l-lean/commit/15fe1baaa342b2b397a6718112b8eab46a6ddd09) |
| [`woodin44-item3-infinity-borel`](https://github.com/Infinilux/ultimate-l-lean/tree/woodin44-item3-infinity-borel) | 第 3 项 ∞-Borel 的分阶段验证材料。相对分叉点只新增 17 份 ZIP。 | 验证归档 | [`c37695d5`](https://github.com/Infinilux/ultimate-l-lean/commit/c37695d52afbbad509c3b977e89c345a4a150566) |
