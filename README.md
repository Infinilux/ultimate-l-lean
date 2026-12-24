# Ultimate-L 的 Lean 4 形式化

本项目形式化 Alejandro Poveda 的 *The Failure of the Ultimate-L Conjecture*。**主结论仍有未证前提。** [证明路线](docs/PROOF_MAP.md) 逐项区分论文中的推导、引用的结果与本项目为 Lean 补写的证明。

## 两条工作分支

- [main](https://github.com/Infinilux/ultimate-l-lean/tree/main) 维护 Poveda 原文的推理，引用结果以显式前提接入。参见 [§3.7](src/Paper/Section3/UltimateL_PovedaWeakSealingCitation.lean) 和 [§3.8–3.9](src/Paper/Section3/UltimateL_PovedaCitation.lean)。
- [references](https://github.com/Infinilux/ultimate-l-lean/tree/references) 补证 Steel、Woodin 等引用结果。[查看待接入的改动](https://github.com/Infinilux/ultimate-l-lean/compare/main...references)。

两条分支共享基础库和已接入的证明。协作者继续向 `main` 提交 PR。

## 从哪里读

| 要看什么 | 源码入口 | 证明范围 |
| --- | --- | --- |
| Poveda 的论文主线 | [第 2 节](src/Paper/Section2) · [第 3 节](src/Paper/Section3) | 定态塔、正向包含、比较及条件推论 |
| Steel 反向包含 | [完整塔](src/References/Steel/UltimateL_SteelFullProof.lean) · [可数塔](src/References/Steel/UltimateL_SteelCriterion.lean) | 完整塔有独立证明，可数塔仍有缺口 |
| Woodin 点态捕获 | [定理 2.7(1)](src/References/Woodin/UltimateL_WoodinBridge.lean) | 已接通条件推导，仍需证明下降条件 |
| UB 标度与 GH 共同迹模型 | [UB 标度](src/References/Woodin/UBScaleSourceFinal.lean) · [GH 接口](src/References/Woodin/UBScaleGhTraceComplete.lean) | 全 UB 比较集、实际序数值及完整标度极限公理；原 GH 来源前提已由原生证明给出 |
| 项目补证 | [测度系统](src/Support/MeasureSystems) · [测度树](src/Support/MeasuredTrees) | 有限轨道、测度池、截面及下降见证 |
| 各部分如何连接 | [下游组装](src/Integration/UltimateL_DownstreamMaster.lean) · [接口检查](CheckExternal.lean) | 显式列出保留的前提和模型范围 |

**正在协作** · [BaseHit 接口](src/Support/MeasuredTrees/UltimateL_TdBaseHit.lean) · [任务交接](docs/HANDOFF.md) · [提交 PR](CONTRIBUTING.md) · [目录索引](docs/MODULES.md)

## UB 标度补证的范围

在外部可数的对象 ZFC 模型及真类 Woodin 基数前提下，UB 标度端点给出实际投影树、序数值赋范、全 UB 比较集序列和完整标度极限公理。GH 端点沿用原有 TopGamma、Trace 与 Seed 等前提，消去原先的标度来源假设，得到同一 AD 迹模型内对小主种子模型实数集的精确 Suslin 表示。两端点不证明小主种子模型内的 AD+；无穷 Borel 代码与序数决定性的下降，以及 Remark 4.4 的最终标记见证，仍未解决。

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

## Woodin 注 4.4：固定测试的 Wadge 切口

[Route A](src/References/Woodin/RouteAUltimate.lean) 在原标记极小图与 Ready 条件下排除首遗漏 Wadge 秩的不可数共尾情形，直接证明该秩在对象模型内的共尾性为 ω。 [Route B 切口](src/References/Woodin/RouteBFixedCut.lean) 证明实际反例的首不可呈示秩严格低于首遗漏秩；[精确自对偶端点](src/References/Woodin/RouteCExact.lean) 证明最小成功图的秩恰为首遗漏秩并且自对偶。所有端点保留原 N、x、f、g 与 decode；未解决高秩双可数共尾分支，不宣称 Remark 4.4 或最终分离已完成。
