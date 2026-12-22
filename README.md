# Ultimate-L 的 Lean 4 形式化

本项目用 Lean 4 形式化 Alejandro Poveda 的《The Failure of the Ultimate-L Conjecture》。**论文主结论仍有未证前提。** 请从 `main` 创建工作分支，并向 `main` 提交 PR。

[参与协作](CONTRIBUTING.md) · [交接说明](HANDOFF.md) · [Lean 总入口](UltimateL.lean) · [接口和公理检查](CheckExternal.lean) · [全部模块](docs/MODULES.md)

## 从哪里开始

| 方向 | 代码入口 | 当前证明范围 |
| --- | --- | --- |
| 可数塔反向包含 | [SteelCriterion](src/References/Steel/UltimateL_SteelCriterion.lean) | `steel_of_systems` 需要 `GroundSound` 和 `ExtensionRepresentation`，两项均待证明。 |
| 基模型中的测度与互补树 | [SteelGroundSound](src/References/Steel/UltimateL_SteelGroundSound.lean) · [SteelMeasuredBridge](src/Support/MeasureSystems/UltimateL_SteelMeasuredBridge.lean) | 追踪从测度表示到 `TreeBaire` 的构造，见[测度与树的进度](GROUND_SOUND_PROGRESS.md)。 |
| 强迫扩张中的表示 | [SteelExtRep](src/References/Steel/UltimateL_SteelExtRep.lean) · [SteelCriterion](src/References/Steel/UltimateL_SteelCriterion.lean) | 核对每个旧指标集所需的表示。参见[可数塔比较](COUNTABLE_STEEL.md)。 |
| 完整塔反向包含 | [SteelFullProof](src/References/Steel/UltimateL_SteelFullProof.lean) | `full_steel` 在超紧性、完整塔表示和 `TopGamma` 等原假设下成立，无需外部良基。可数塔有单独的证明目标。 |
| Woodin 2.7(1) 点态捕获 | [WoodinBridge](src/References/Woodin/UltimateL_WoodinBridge.lean) · [WoodinDescentEndToEnd](src/References/Woodin/UltimateL_WoodinDescentEndToEnd.lean) | `pointwise_of_coded_descent` 依赖 `CodedDescent`。最终目标为 `Derives ultimateZFC pointwiseSentence`。 |
| 下游定理 | [DownstreamMaster](src/Integration/UltimateL_DownstreamMaster.lean) | `MinimalObligations` 列出这条路线的前提。阅读时区分外部良基模型与任意一阶模型。 |

## 构建与复验

项目使用 [Lean 4.36.0](lean-toolchain) 和 [YesMetaZFC 固定版本](https://github.com/lanxinge/YesMetaZFC/tree/fdf328e5e071457225cbe981b98f7091b7e341b5)。在仓库根目录执行

```sh
lake update
lake --wfail build
lake --wfail build ExternalProofs
lake env lean -DwarningAsError=true CheckExternal.lean
```

[Lake 配置](lakefile.toml) 将项目分成两个库。检查一条定理时，请同时阅读它的类型和 `#print axioms` 输出。类型中要求的证明参数不会出现在公理清单里。

## 版本与核验记录

- [原始导入提交](https://github.com/Infinilux/ultimate-l-lean/commit/38f98151262541df5eb6a050cfecc90652de3d4d) 保留 v10 的全部源文件和附带日志。
- [导入说明](docs/IMPORT_NOTES.md)、[早期改动](V7_CHANGES.md) 和 [外部证明进度](EXTERNAL_PROGRESS.md) 记录不同阶段的结果。
- [历史日志](verification/) 只反映当时运行的版本。当前分支的检查请看对应 PR 的 [Lean CI](.github/workflows/lean-ci.yml) 或本地复验结果。
