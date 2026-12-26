# Ultimate-L in Lean 4 / Ultimate-L 的 Lean 4 形式化

Lean 4 formalization of Alejandro Poveda’s [*The Failure of the Ultimate-L Conjecture* (arXiv:2612.36019)](https://arxiv.org/abs/2612.36019). The mathematical theorem is Poveda’s. The AI-assisted Lean formalization is maintained and contributed to by [Infinilux](https://github.com/Infinilux) and [EgoFakeFantasy](https://github.com/EgoFakeFantasy). Contributor contact: [EgoFakeFantasy](https://github.com/EgoFakeFantasy) ([ORCID](https://orcid.org/0009-0008-9573-5099)). See [CITATION.cff](CITATION.cff), [LICENSE](LICENSE) and [NOTICE](NOTICE).

**Contributor attribution / 贡献者署名说明.** The human project collaborators are Infinilux and EgoFakeFantasy. OpenAI Dot/Codex tools assisted with implementation and verification. Some historical automation commits used an incorrectly configured author email (`dot@users.noreply.github.com`), which GitHub associates with an unrelated account; its appearance in the automated contributors list does not identify a human collaborator on this project. We retain the original commit history and verification references for reproducibility. All upstream credits and licenses remain unchanged. 本项目的人类协作者为 Infinilux 和 EgoFakeFantasy；AI 辅助的历史提交曾使用错误的作者邮箱，GitHub 自动归属到无关账号，并非该账号参与本项目。为保证可复现性，保留原提交历史与验证记录。

**Verified release: Poveda §§3.7–3.9.** This branch combines the paper-side derivation and the fixed-model Woodin trace-separation result in a single Lean environment.

本发布分支在同一个 Lean 工程中接通 Poveda 的 §3.7 和推论 3.8、3.9。原主种子模型、固定测试参数和读取方式均保留；§3.9 明确保留原论文的一致性前提。本结果不是无条件宣称 Ultimate-L 公理矛盾，也不声称完整形式化 Woodin 讲义的所有结论。

| Result | Lean entry point |
| --- | --- |
| §2.1 Π₂-tower maximality | [`theorem_2_1_piTwo`](src/Paper/Section2/UltimateL_PiTwoTower.lean) |
| §3.7 trace derivation | [`poveda37_derivation`](src/Integration/UltimateL_Woodin49.lean) |
| Fixed-model SCS witness | [`zhu_actual_fixed_scs_reflection`](src/References/Woodin/ZhuFinal/ColumnZhuActualFixedEndpoint.lean) |
| Woodin trace separation | [`zhu_ultimate_trace_separation`](src/References/Woodin/ZhuFinal/ColumnZhuUltimateTraceSeparation.lean) |
| Corollary 3.8 | [`poveda38_final`](src/Integration/UltimateL_PovedaFinal.lean) |
| Corollary 3.9 | [`poveda39_final`](src/Integration/UltimateL_PovedaFinal.lean) |

The final types are:

```lean
poveda37_derivation : Derives (withWoodins supercompactSentence) traceSentence
zhu_ultimate_trace_separation : Derives ultimateZFC (negative traceSentence)
poveda38_final : Cor38
poveda39_final (con : Consistent conjectureTheory) :
  ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ
```

**Independent cloud verification (2026-12-26):** all four strict checks passed; the build of `ExternalProofs` completed 18,678 jobs with zero warnings and errors. All 4,794 printed axiom-dependency entries were subsets of `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurred in the check output. An independent reviewer also replayed the final source and checked all four final declaration types. See [verification details](https://github.com/Infinilux/ultimate-l-lean/blob/06e6783e9a88055f7b6e9bf021636a9c04424922/verification/FINAL_RELEASE.md) for the exact previously replayed commit and [proof map](docs/PROOF_MAP.md).

The original independent verification is pinned at [06e6783](https://github.com/Infinilux/ultimate-l-lean/tree/06e6783e9a88055f7b6e9bf021636a9c04424922). The pre-integration paper-side main history remains available at [a191ccd](https://github.com/Infinilux/ultimate-l-lean/tree/a191ccdbadf6bf6634fc0827e5a9469e717b42cc). The [references branch](https://github.com/Infinilux/ultimate-l-lean/tree/references) retains cited results. New integration revisions must be verified separately; the pinned release log is not an automatic assertion about the new head.

For a full project-origin declaration audit after both Lake build targets have completed, run `python3 scripts/check_all_axioms.py`. The audit selects every registered module by exact module origin and recursively checks all declaration axiom dependencies, including definitions and instances; it fails on missing imports or nonstandard axioms. This is a separate reproducible audit, not a GitHub Actions status claim.

## Historical references guide

The following section preserves the collaborators' earlier branch-specific reading guide. Its statements about pre-release or draft status refer to the historical revisions linked there, not to the verified release endpoints above.

**阅读范围**　[references](https://github.com/Infinilux/ultimate-l-lean/tree/references) 汇集 Steel 与 Woodin 的引用证明。[main](https://github.com/Infinilux/ultimate-l-lean/tree/main) 给出 Poveda 原文的推导。[PR #31](https://github.com/Infinilux/ultimate-l-lean/pull/31) 将固定标记见证用于迹分离，目标为 `references`。下文分别标出各段证明所在的版本。

[证明路线](docs/PROOF_MAP.md) · [标记图交接记录](docs/GH_MARKED_TRACE_HANDOFF.md) · [源码目录](docs/MODULES.md) · [文献出处](docs/collab-source-map.md) · [分支索引](https://github.com/Infinilux/ultimate-l-lean/blob/main/docs/BRANCHES.md)

引用证明的基线为 [79c084f9](https://github.com/Infinilux/ultimate-l-lean/commit/79c084f9df3ff5845f623b4f91df620f3caba0c9)。Woodin 注 4.4 在 §3.8 中的作用是给出迹分离。

## 从哪里读

**本分支的固定模型证明与 §3.8–3.9 推论**　证明版本 [8fd2924f](https://github.com/Infinilux/ultimate-l-lean/commit/8fd2924f2082186de7945f2a4ed1fdd39cd7f863)。最短阅读路径从[迹分离](src/References/Woodin/ZhuFinal/ColumnZhuUltimateTraceSeparation.lean)开始，再沿引用回到[固定测试](src/References/Woodin/ZhuFinal/ColumnZhuActualTraceEndpoint.lean)。

```lean
import ColumnZhuPovedaBridge
open UltimateL.RouteCol UltimateL.Intro

#check zhu_ultimate_trace_separation
#print axioms zhu_ultimate_trace_separation
#check zhu_cor38_of_trace_derivation
#check zhu_cor39_of_trace_derivation
```

| 本分支源码 | 核对重点 |
| --- | --- |
| [PrincipalActualADPlus](src/References/Woodin/ZhuFinal/PrincipalActualADPlus.lean) | `gh_trace_local_ad_plus` 将实际迹假设用于指定的主种子模型。 |
| [ColumnZhuActualFixedEndpoint](src/References/Woodin/ZhuFinal/ColumnZhuActualFixedEndpoint.lean) | `zhu_actual_fixed_scs_reflection` 列出外层模型、树和读法的要求。允许把 `E₀` 换成成功见证 `B`。 |
| [ColumnZhuActualTraceEndpoint](src/References/Woodin/ZhuFinal/ColumnZhuActualTraceEndpoint.lean) | `zhu_actual_trace_fixed_both` 从原迹条件得到这些输入。`zhu_actual_trace_fixed_graph` 固定 `N, x, f, g, decode`，给出 `B` 和 `ℝ ∖ B` 的投影树，两套标签的序数界均小于原模型的 Θ。 |
| [ColumnZhuUltimateTraceSeparation](src/References/Woodin/ZhuFinal/ColumnZhuUltimateTraceSeparation.lean) | `zhu_no_unpresented_tests_actual` 排除未呈示测试。`zhu_ultimate_trace_separation` 的完整类型为 `Derives ultimateZFC (negative traceSentence)`。 |
| [ColumnZhuPovedaBridge](src/References/Woodin/ZhuFinal/ColumnZhuPovedaBridge.lean) | §3.8 接收 §3.7 的迹句推导并推出 `Cor38`。§3.9 在此基础上使用背景理论的一致性。 |

[源码归档与校验值](proof-handoff/woodin44-final/README.md) 对应 3,715 个项目模块。归档与本分支有 31 个同名模块内容不同，另有新增的推论文件。复核当前版本请用 [CheckExternal.lean](CheckExternal.lean) 末尾的九组检查。这里给出的是论文所用的迹分离结论，完整的选择公理断言超出这一结论的范围。

## 共用的引用证明

| 要看什么 | 源码入口 | 证明范围 |
| --- | --- | --- |
| 固定原测试 | [GhFixedGoal](src/References/Woodin/UltimateL_WoodinGHFamilyAlternatives.lean) · [GhUnpresentedTests](src/References/Woodin/UltimateL_WoodinGHUnpresentedTests.lean) | 在原模型中固定 `x, f, g` 和 `decode`。若能排除所有未呈示的测试，便得到 `Derives ultimateZFC (negative traceSentence)`。 |
| 普遍 Baire 集的标度 | [UBScaleSourceFinal](src/References/Woodin/UBScaleSourceFinal.lean) · [UBScaleGhTraceComplete](src/References/Woodin/UBScaleGhTraceComplete.lean) | 在外部可数的 ZFC 模型及真类多个 Woodin 基数等条件下构造标度。在迹假设下，小模型的实数集在同一个较大 AD 模型中有 Suslin 表示。见 [PR #28](https://github.com/Infinilux/ultimate-l-lean/pull/28)。 |
| 固定测试的 Wadge 秩 | [共尾性](src/References/Woodin/RouteAUltimate.lean) · [严格切口](src/References/Woodin/RouteBFixedCut.lean) · [自对偶性](src/References/Woodin/RouteCExact.lean) | 在相应极小性、解码和排序条件下，若首遗漏秩是极限序数，则其共尾性为 ω，首不可呈示秩严格更低，极小成功图的秩恰为首遗漏秩。见 [PR #29](https://github.com/Infinilux/ultimate-l-lean/pull/29)。 |
| 从双树得到呈示 | [Martin–Steel](src/References/Woodin/UltimateL_WoodinGHMartinTwoSuslin.lean) | `gh_martin_two_suslin` 在 AD、DC 和给定 Θ 下，把集合及其补集的两棵普通 Suslin 树转成 `GhPresented` 和 `GhRawHom`。 |
| Steel 的有限尾段 | [对称模型](src/References/Woodin/UltimateL_WoodinGHSteelTailSymmetric.lean) · [尾段选择](src/References/Woodin/UltimateL_WoodinGHSteelCofinalTail.lean) | 记录对称模型顶部参数在删去首段时的行为。`gh_steel_choose_finite_tail` 的假设中包括 `Acc M.mem w`。 |

**见证落在哪个模型里很重要。** 标度覆盖先在较大的迹模型中给出树。要调用原测试的 Martin–Steel 结论，还需要在原来的 `N = L(A, ℝ)` 内给出满足同一测试的集合和它的补集的树。[PR #31 的固定模型定理](https://github.com/Infinilux/ultimate-l-lean/blob/8fd2924f2082186de7945f2a4ed1fdd39cd7f863/src/References/Woodin/ZhuFinal/ColumnZhuActualTraceEndpoint.lean)给出这一步，随后由[迹分离定理](https://github.com/Infinilux/ultimate-l-lean/blob/8fd2924f2082186de7945f2a4ed1fdd39cd7f863/src/References/Woodin/ZhuFinal/ColumnZhuUltimateTraceSeparation.lean)排除 `GhUnpresentedTests`。

## 论文中的其他引用

- §3.4 的 [Steel 完整塔证明](src/References/Steel/UltimateL_SteelFullProof.lean) 与[可数塔判据](src/References/Steel/UltimateL_SteelCriterion.lean) 使用不同的塔。两塔在论文主线的组合见[theorem34_both_sc](https://github.com/Infinilux/ultimate-l-lean/blob/9ab75be72d6e5b988acbfce3e8ef1f971c1f3c44/src/Integration/UltimateL_WeakTowerSteel.lean)。
- §3.7 的正方向见[poveda37_derivation](https://github.com/Infinilux/ultimate-l-lean/blob/9ab75be72d6e5b988acbfce3e8ef1f971c1f3c44/src/Integration/UltimateL_Woodin49.lean)。[§3.8–3.9 的推导](https://github.com/Infinilux/ultimate-l-lean/blob/8fd2924f2082186de7945f2a4ed1fdd39cd7f863/src/References/Woodin/ZhuFinal/ColumnZhuPovedaBridge.lean)显式接收这条定理的类型，§3.9 还保留 `Consistent conjectureTheory`。

## 在本分支复验

在仓库根目录使用 Python 3.11+、[Lean 4.36.0](lean-toolchain) 和[锁定的 YesMetaZFC](lake-manifest.json)。

```sh
python3 scripts/check_layout.py
lake update
lake --wfail build
lake --wfail build ExternalProofs
lake env lean -DwarningAsError=true CheckExternal.lean
```

第一条命令检查模块登记和本地链接。两个构建目标分别对应 [UltimateL.lean](UltimateL.lean) 和 [ExternalProofs.lean](ExternalProofs.lean)。在 [CheckExternal.lean](CheckExternal.lean) 中同时看定理类型和 `#print axioms`，定理参数中的假设只在类型里显示。

[协作说明](CONTRIBUTING.md) · [历史记录](docs/history) · [构建流程](.github/workflows/lean-ci.yml)
