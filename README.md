# Ultimate-L 的 Lean 4 形式化

本项目形式化 Alejandro Poveda 的 *The Failure of the Ultimate-L Conjecture*。**主结论仍有未证前提**：§3.8、§3.9 需 Woodin 注 4.4（`WoodinChoice`，或更弱的 `WoodinFree`），Woodin 点态捕获路线需 `CodedDescent`。§3.7 与 Woodin 4.9(2) 已取得对象推导（`woodin49`、`poveda37_derivation`）。 [证明路线](docs/PROOF_MAP.md) 逐项区分论文中的推导、引用的结果与本项目为 Lean 补写的证明。

## 两条工作分支

- [main](https://github.com/Infinilux/ultimate-l-lean/tree/main) 维护 Poveda 原文的推理，引用结果以显式前提接入。参见 [§3.7](src/Paper/Section3/UltimateL_PovedaWeakSealingCitation.lean) 和 [§3.8–3.9](src/Paper/Section3/UltimateL_PovedaCitation.lean)。
- [references](https://github.com/Infinilux/ultimate-l-lean/tree/references) 补证 Steel、Woodin 等引用结果。[查看待接入的改动](https://github.com/Infinilux/ultimate-l-lean/compare/main...references)。

两条分支共享基础库和已接入的证明。协作者继续向 `main` 提交 PR。

## 从哪里读

| 要看什么 | 源码入口 | 证明范围 |
| --- | --- | --- |
| Poveda 的论文主线 | [第 2 节](src/Paper/Section2) · [第 3 节](src/Paper/Section3) | 定态塔、正向包含、比较及条件推论 |
| Steel 反向包含 | [完整塔](src/References/Steel/UltimateL_SteelFullProof.lean) · [可数塔](src/Integration/UltimateL_WeakTowerSteel.lean) | 两塔的反向包含已证，可数塔使用弱齐次表示和塔内投影 |
| 第 3.7 节的坍缩匹配 | [MatchingUB](src/Integration/UltimateL_MatchingUB.lean) · [证明路线](docs/COFINAL_GROUNDED.md) | `countable_matching` 覆盖任意外部可数基模型。[Woodin 4.9(2) 与第 3.7 节](src/Integration/UltimateL_Woodin49.lean) 均已取得对象推导 |
| Woodin 点态捕获 | [定理 2.7(1)](src/References/Woodin/UltimateL_WoodinBridge.lean) | 已接通条件推导，仍需证明下降条件 |
| 项目补证 | [测度系统](src/Support/MeasureSystems) · [测度树](src/Support/MeasuredTrees) | 有限轨道、测度池、截面及下降见证 |
| 各部分如何连接 | [下游组装](src/Integration/UltimateL_DownstreamMaster.lean) · [接口检查](CheckExternal.lean) | 显式列出保留的前提和模型范围 |

**正在协作** · [BaseHit 证明](docs/BASE_HIT.md) · [任务交接](docs/HANDOFF.md) · [提交 PR](CONTRIBUTING.md) · [目录索引](docs/MODULES.md)

## 构建与复验

使用 [Lean 4.36.0](lean-toolchain) 和 [YesMetaZFC 固定版本](https://github.com/lanxinge/YesMetaZFC/tree/fdf328e5e071457225cbe981b98f7091b7e341b5)。在项目根目录执行

```sh
lake update
lake --wfail build
lake --wfail build ExternalProofs
lake env lean -DwarningAsError=true CheckExternal.lean
```

[默认入口](UltimateL.lean) 和[外部证明入口](ExternalProofs.lean) 保留原模块名。定理类型中的显式前提不会出现在 `#print axioms` 的输出中，复核时请同时查看二者。

[历史记录](docs/history) · [v10 导入提交](https://github.com/Infinilux/ultimate-l-lean/commit/38f98151262541df5eb6a050cfecc90652de3d4d) · [构建流程](.github/workflows/lean-ci.yml)
