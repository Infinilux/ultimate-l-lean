# Ultimate-L 的 Lean 4 形式化

本项目用 Lean 4 形式化 Alejandro Poveda 的 [*The Failure of the Ultimate-L Conjecture*](https://alejandropovedaruzafa.com/wp-content/uploads/2026/12/Arxiv.pdf)。

`main` 已给出 Woodin 4.9(2) 和 Poveda §3.7 的形式推导。**§3.8–3.9 仍有未证前提。** 直接路线还需证明可数模型上的分离结论。§3.9 的不可证性推论另保留一致性前提。

[证明路线](docs/PROOF_MAP.md) · [源码目录](docs/MODULES.md) · [证明交接](docs/HANDOFF.md) · [提交 PR](CONTRIBUTING.md) · [构建记录](https://github.com/Infinilux/ultimate-l-lean/actions/workflows/lean-ci.yml?query=branch%3Amain)

## 分支导航

| 分类 | 入口 | 阅读重点 |
| --- | --- | --- |
| [原论文推理路径](docs/BRANCHES.md#原论文推理路径) | [main](https://github.com/Infinilux/ultimate-l-lean/tree/main) | Poveda 原文从定态塔到 §3.8–3.9 的推导 |
| [引用部分推理路径](docs/BRANCHES.md#引用部分推理路径) | [references](https://github.com/Infinilux/ultimate-l-lean/tree/references) | Steel 和 Woodin 的引用证明，包括 [Woodin 注 4.4](https://github.com/Infinilux/ultimate-l-lean/blob/references/docs/GH_MARKED_TRACE_HANDOFF.md) |
| [其他](docs/BRANCHES.md#其他) | [备选构造](https://github.com/Infinilux/ultimate-l-lean/tree/proof/seed-without-measures) · [验证归档](https://github.com/Infinilux/ultimate-l-lean/tree/woodin44-item3-infinity-borel) | 种子截面路线与 ∞-Borel 分阶段验证材料 |

## 按论文读源码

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
