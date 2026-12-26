# Ultimate-L 的 Lean 4 形式化

> **Verified integrated release (2026-12-26):** [Poveda §§3.7–3.9 in one Lean 4 project](https://github.com/Infinilux/ultimate-l-lean/tree/06e6783e9a88055f7b6e9bf021636a9c04424922). The final Corollaries 3.8 and 3.9 are checked, with the original consistency premise retained for 3.9. [Independent verification and reproduction instructions](https://github.com/Infinilux/ultimate-l-lean/blob/06e6783e9a88055f7b6e9bf021636a9c04424922/verification/FINAL_RELEASE.md).
>
> **已验证的完整发布版：** [同一 Lean 工程中的 §3.7–3.9](https://github.com/Infinilux/ultimate-l-lean/tree/06e6783e9a88055f7b6e9bf021636a9c04424922)；四项严格云端检查及独立复验通过。PR #31 已合并到 `references`。以下保留本分支原有阅读路线；涉及分支间输入的旧说明不代表发布版仍有缺口。

本项目用 Lean 4 形式化 Alejandro Poveda 的 [*The Failure of the Ultimate-L Conjecture*](https://alejandropovedaruzafa.com/wp-content/uploads/2026/12/Arxiv.pdf)。

**本页对应 `main`，按 Poveda 的论文顺序组织。** [§3.7](src/Integration/UltimateL_Woodin49.lean) 已给出迹句的形式推导。§3.8 所需的反方向推导见 [PR #31](https://github.com/Infinilux/ultimate-l-lean/pull/31)，目标分支为 `references`。下表区分两个分支各自的结论。

[证明路线](docs/PROOF_MAP.md) · [源码目录](docs/MODULES.md) · [证明交接](docs/HANDOFF.md) · [提交 PR](CONTRIBUTING.md) · [构建记录](https://github.com/Infinilux/ultimate-l-lean/actions/workflows/lean-ci.yml?query=branch%3Amain)

## 从 §3.7 读到 §3.9

| 位置 | 在哪里看 | Lean 给出的结论 |
| --- | --- | --- |
| §3.7 | [主线的 Woodin 4.9(2)](src/Integration/UltimateL_Woodin49.lean) | `poveda37_derivation` 从 ZFC、真类多个 Woodin 基数及超紧基数的存在推出 `traceSentence`。 |
| 注 4.4 的应用 | [PR #31 的迹分离证明](https://github.com/Infinilux/ultimate-l-lean/blob/8fd2924f2082186de7945f2a4ed1fdd39cd7f863/src/References/Woodin/ZhuFinal/ColumnZhuUltimateTraceSeparation.lean) | `zhu_ultimate_trace_separation` 从 `ultimateZFC` 推出同一句子的否定。 |
| §3.8 | [PR #31 的两个推论](https://github.com/Infinilux/ultimate-l-lean/blob/8fd2924f2082186de7945f2a4ed1fdd39cd7f863/src/References/Woodin/ZhuFinal/ColumnZhuPovedaBridge.lean) | `zhu_cor38_of_trace_derivation` 接收 §3.7 的推导，结论 `Cor38` 表示 ZFC 加 V = Ultimate-L 推出不存在超紧基数。 |
| §3.9 | [候选定义](src/Support/Descriptive/UltimateL_Intro_Finite.lean) · [背景理论](src/Support/Descriptive/UltimateL_Intro_Extendible.lean) | `zhu_cor39_of_trace_derivation` 另需 `Consistent conjectureTheory`，即理论「ZFC + 存在可扩张基数」的一致性。在此条件下，不存在一个带集合参数的统一定义，使该理论能证明候选类要求的每个有限实例。 |

在 `main` 的 [9ab75be7](https://github.com/Infinilux/ultimate-l-lean/commit/9ab75be72d6e5b988acbfce3e8ef1f971c1f3c44) 版本中，[直接证明](src/Paper/Section3/UltimateL_Intro_Main.lean) 仍显式接收 `NativeInputs` 和 `CountableSeparation`。上表给出跨分支的阅读顺序。合并进度见 [PR #31](https://github.com/Infinilux/ultimate-l-lean/pull/31)。

## 分支导航

| 阅读目的 | 分支 |
| --- | --- |
| 沿原论文检查定理及前提 | [main](https://github.com/Infinilux/ultimate-l-lean/tree/main) |
| 追溯 Steel 与 Woodin 的引用结果 | [references](https://github.com/Infinilux/ultimate-l-lean/tree/references) · [dot/woodin44-final-20261226](https://github.com/Infinilux/ultimate-l-lean/tree/dot/woodin44-final-20261226) |
| 核对 UB 标度和 Wadge 极小元 | [dot/woodin44-ub-scale-trace-20261224](https://github.com/Infinilux/ultimate-l-lean/tree/dot/woodin44-ub-scale-trace-20261224) · [dot/woodin44-fixed-minimum-20261224](https://github.com/Infinilux/ultimate-l-lean/tree/dot/woodin44-fixed-minimum-20261224) |
| 阅读 Martin–Steel 策略、带名极小元与解码器 | [dot/4.4-verified-2026-12-23](https://github.com/Infinilux/ultimate-l-lean/tree/dot/4.4-verified-2026-12-23) · [dot/4.4-verified-2026-12-23-batch8](https://github.com/Infinilux/ultimate-l-lean/tree/dot/4.4-verified-2026-12-23-batch8) |
| 查找局部 AD⁺ 归档与固定标记双树 | [woodin44-item3-infinity-borel](https://github.com/Infinilux/ultimate-l-lean/tree/woodin44-item3-infinity-borel) · [woodin44-item4-marked-scs](https://github.com/Infinilux/ultimate-l-lean/tree/woodin44-item4-marked-scs) |
| 比较种子截面的备选证明 | [proof/seed-without-measures](https://github.com/Infinilux/ultimate-l-lean/tree/proof/seed-without-measures) |

[分支索引](docs/BRANCHES.md) 记录各阶段的提交和合并关系。专题分支的 README 另列出本地源码、归档和日志的位置。

## 主线源码索引

| 位置 | Lean 入口 | 证明范围 |
| --- | --- | --- |
| §2.1 | [矩阵形式](src/Paper/Section2/UltimateL_TowerMaximality.lean) · [一元 Π₂ 公式](src/Paper/Section2/UltimateL_PiTwoTower.lean) | `theorem_2_1_piTwo` 在给定塔、泛型及超紧性下处理两种塔，正规化已在内部完成。 |
| §3.4、注 3.5 | [完整塔](src/References/Steel/UltimateL_SteelFullProof.lean) · [可数塔与两塔结论](src/Integration/UltimateL_WeakTowerSteel.lean) | `theorem34_both_sc` 在超紧基数和真类 Woodin 基数假设下给出两种塔的强迫结论。 |
| §3.7 | [坍缩匹配](src/Integration/UltimateL_MatchingUB.lean) · [Woodin 4.9(2) 与迹句](src/Integration/UltimateL_Woodin49.lean) | `countable_matching` 允许外部非良基的可数模型。最终推导见 `poveda37_derivation`。 |
| §3.8–3.9 | [分离与推论](src/Paper/Section3/UltimateL_Intro_Main.lean) · [引用 Woodin 注 4.4](src/Paper/Section3/UltimateL_PovedaCitation.lean) | `native_cor38` 和 `native_no_definable_candidate` 使用 `CountableSeparation`。不同证明路线见[交接表](docs/HANDOFF.md)。 |

## 构建与复验

在仓库根目录使用 Python 3.11+、[Lean 4.36.0](lean-toolchain) 和[锁定的 YesMetaZFC 版本](lake-manifest.json)。第一条命令可单独检查模块登记、入口导入和文档链接。

```sh
python3 scripts/check_layout.py
lake update
lake --wfail build
lake --wfail build ExternalProofs
lake env lean -DwarningAsError=true CheckExternal.lean
```

[默认入口](UltimateL.lean)和[外部证明入口](ExternalProofs.lean)分别列出直接导入的模块。复核[关键定理](CheckExternal.lean)时，同时查看定理的完整类型和 `#print axioms`。后者不会列出作为参数传入的假设。

[构建流程](.github/workflows/lean-ci.yml) · [文献出处](docs/collab-source-map.md) · [历史记录](docs/history) · [v10 导入日志](verification)
