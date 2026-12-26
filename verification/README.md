# 验证记录

下列四个文件来自 [v10 导入提交](https://github.com/Infinilux/ultimate-l-lean/commit/38f98151262541df5eb6a050cfecc90652de3d4d)，仅反映当时的构建。

| 记录 | 内容 |
| --- | --- |
| [environment.txt](environment.txt) | Lean 和 YesMetaZFC 版本 |
| [default.log](default.log) | 默认目标的构建输出 |
| [external.log](external.log) | 外部证明目标的构建输出 |
| [CheckExternal.log](CheckExternal.log) | 当时的接口与公理检查输出 |

复核当前版本时，请在 [Lean CI](https://github.com/Infinilux/ultimate-l-lean/actions/workflows/lean-ci.yml) 中匹配提交 SHA，查看 `build` 任务的实际步骤。单独的 `source-archive` 任务只打包源码。也可在该提交上运行[本地复验命令](../README.md)。
