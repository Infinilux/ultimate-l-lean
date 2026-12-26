# 分支索引

[首页](../README.md) · [所有分支](https://github.com/Infinilux/ultimate-l-lean/branches) · [待审 PR](https://github.com/Infinilux/ultimate-l-lean/pulls) · [证明路线](PROOF_MAP.md) · [贡献指南](../CONTRIBUTING.md)

读论文主线从 [`main`](https://github.com/Infinilux/ultimate-l-lean/tree/main) 开始。核对 Woodin 注 4.4 的最新交付，先看 [PR #31](https://github.com/Infinilux/ultimate-l-lean/pull/31) 与 [Issue #30](https://github.com/Infinilux/ultimate-l-lean/issues/30)。该 PR 的目标是 [`references`](https://github.com/Infinilux/ultimate-l-lean/tree/references)，合入后仍要单独核对主线的 §3.8–3.9。

以下为 2026-12-26 的快照。分支名指向最新版本，短提交号固定到本次检查的版本。各工作分支的合并状态相对 `references` 判断。

## 长期分支

| 分支 | 核对版本 | 用途 |
| --- | --- | --- |
| [`main`](https://github.com/Infinilux/ultimate-l-lean/tree/main) | [`fad6f374`](https://github.com/Infinilux/ultimate-l-lean/commit/fad6f374fa4e690fbd13ee3c0ec9c57aeda54f1e) | 默认分支。维护 Poveda 论文推导、已接入的引用证明和最终接口。 |
| [`references`](https://github.com/Infinilux/ultimate-l-lean/tree/references) | [`79c084f9`](https://github.com/Infinilux/ultimate-l-lean/commit/79c084f9df3ff5845f623b4f91df620f3caba0c9) | 维护 Steel、Woodin 等引用结果的证明。与主线各有独立提交，接入时保留双方的模块、登记和检查。 |

[对比两条长期分支](https://github.com/Infinilux/ultimate-l-lean/compare/main...references) · [§3.8–3.9 接入条件](HANDOFF.md)

## 当前交付与研究

| 分支 | 核对版本 | 工作范围 |
| --- | --- | --- |
| [`dot/woodin44-final-20261226`](https://github.com/Infinilux/ultimate-l-lean/tree/dot/woodin44-final-20261226) | [`a5b5d22b`](https://github.com/Infinilux/ultimate-l-lean/commit/a5b5d22bf838d1ea46abd7ae8ec0b783eb6515ed) | [PR #31](https://github.com/Infinilux/ultimate-l-lean/pull/31) 的源分支。草稿提供固定模型 SCS 反射和迹分离源码，尚待登记模块、验证下游推论和完成集成构建。保留原分支以便协作者继续提交。 |
| [`woodin44-item4-marked-scs`](https://github.com/Infinilux/ultimate-l-lean/tree/woodin44-item4-marked-scs) | [`dd00d002`](https://github.com/Infinilux/ultimate-l-lean/commit/dd00d002c1ea9b03832fd4d010e20bd2ce4a34da) | [第 4 项与 Issue #30](https://github.com/Infinilux/ultimate-l-lean/blob/dd00d002c1ea9b03832fd4d010e20bd2ce4a34da/scripts/issue30/README.md)。含独立源码及条件接口的验收记录。单独保留，核对重叠部分后再选取需要的模块。 |

## 待比对的独立工作

| 分支 | 核对版本 | 保留原因 |
| --- | --- | --- |
| [`dot/4.4-verified-2026-12-23-batch8`](https://github.com/Infinilux/ultimate-l-lean/tree/dot/4.4-verified-2026-12-23-batch8) | [`c2a6be54`](https://github.com/Infinilux/ultimate-l-lean/commit/c2a6be5480926d2f06dadea35715a428bbd95d9a) | 解码器、带名极小元和一元迹公式。新增的 25 个源码模块在本次核对的 `references` 和 #31 归档中均未找到同名文件。 |
| [`dot/4.4-verified-2026-12-23`](https://github.com/Infinilux/ultimate-l-lean/tree/dot/4.4-verified-2026-12-23) | [`ed99cf7f`](https://github.com/Infinilux/ultimate-l-lean/commit/ed99cf7fb88300efdffb280c2030b21f36ef2de2) | Martin–Steel 与固定真值极小元。16 个新增模块中，15 个与 `references` 同路径同内容，`UltimateL_WoodinGHMartinStemTransport.lean` 仍有差异。 |
| [`proof/seed-without-measures`](https://github.com/Infinilux/ultimate-l-lean/tree/proof/seed-without-measures) | [`15fe1baa`](https://github.com/Infinilux/ultimate-l-lean/commit/15fe1baaa342b2b397a6718112b8eab46a6ddd09) | 种子截面与受限 Γ 测试的探索。`GHFiniteStrict` 和 `GHTraceStrict` 中有独立改动，保留供后续比对。 |

## 验证归档

[`woodin44-item3-infinity-borel`](https://github.com/Infinilux/ultimate-l-lean/tree/woodin44-item3-infinity-borel) · [`c37695d5`](https://github.com/Infinilux/ultimate-l-lean/commit/c37695d52afbbad509c3b977e89c345a4a150566)。相对分叉点仅新增 17 份 ZIP，记录第 3 项 ∞-Borel 的分阶段验证。需要复查原始材料时从此处取用。

## 已合入 references

| 原分支 | 核对版本 | 合并记录 |
| --- | --- | --- |
| [`dot/woodin44-ub-scale-trace-20261224`](https://github.com/Infinilux/ultimate-l-lean/tree/dot/woodin44-ub-scale-trace-20261224) | [`8ff2470d`](https://github.com/Infinilux/ultimate-l-lean/commit/8ff2470dc5e35a6b4d1a73e7b73a07b4b3208ed2) | [PR #28](https://github.com/Infinilux/ultimate-l-lean/pull/28) · UB 序数标度与 GH 迹覆盖。 |
| [`dot/woodin44-fixed-minimum-20261224`](https://github.com/Infinilux/ultimate-l-lean/tree/dot/woodin44-fixed-minimum-20261224) | [`78336529`](https://github.com/Infinilux/ultimate-l-lean/commit/7833652926c3d6c7606ec59422e25b9cefa877d6) | [PR #29](https://github.com/Infinilux/ultimate-l-lean/pull/29) · 固定标记极小元、共尾性与 Wadge 切口。 |

两条分支的表列提交均已包含在 `references` 的历史中。云端 CI 通过后清理时，先复核分支头是否有新提交、是否仍被其他 PR 使用，并再次确认提交包含关系。仅凭文件名、归档校验值或 PR 已关闭，无法判断整条分支是否已合并。
