# 源码目录

[首页](../README.md) · [证明路线](PROOF_MAP.md) · [提交 PR](../CONTRIBUTING.md)

点击目录可浏览其中的全部模块。文件名与 Lean 模块名保持一致。要找旧版根目录中的某个文件，可在 GitHub 按 `t`，输入原文件名，例如 `UltimateL_TdBaseHit.lean`。

| 目录 | 用途 |
| --- | --- |
| [Paper/Section2](../src/Paper/Section2) | 定态塔、极大性、一元 Π₂ 公式的正规化与反链捕获 |
| [Paper/Section3](../src/Paper/Section3) | 普遍贝尔性、封闭、比较与主推论 |
| [References/Steel](../src/References/Steel) | 完整塔、可数塔反向包含及候选路线 |
| [References/Woodin](../src/References/Woodin) | 点态捕获、相对 HOD 与编码下降 |
| [Integration](../src/Integration) | 可数塔证明、Woodin 4.9(2)、§3.7 对象推导和[下游组装](../src/Integration/UltimateL_DownstreamMaster.lean) |
| [Support/MeasuredTrees](../src/Support/MeasuredTrees) | BaseHit、截面、相干性、完备性 |
| [Support/MeasureSystems](../src/Support/MeasureSystems) | RQ 测度池、投影、轨道递归与互补树 |
| [Support/Capture](../src/Support/Capture) | 反链捕获所需的模型、编码与反射 |
| [Support/Descriptive](../src/Support/Descriptive) | 实数空间、相对可定义性、博弈、点态目标句 |
| [Support/Forcing](../src/Support/Forcing) | 强迫、泛型、坍缩及辅助构造 |
| [Support/Normalization](../src/Support/Normalization) | Steel 测度表示的支撑规范化、重标记与搬运 |
| [Support/Preliminaries](../src/Support/Preliminaries) | 模型论与集合论预备构造 |
| [Support/Towers](../src/Support/Towers) | 塔及其商、投影、种子和大基数辅助构造 |

[Lake 配置](../lakefile.toml) 中的 `srcDir` 和 `globs` 给出每个模块的精确位置。每个源码模块在[默认入口](../UltimateL.lean)和[外部证明入口](../ExternalProofs.lean)中合计直接导入一次。模块之间可以有传递依赖。文献归属见[证明路线](PROOF_MAP.md)。
