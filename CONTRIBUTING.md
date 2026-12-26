# 提交证明与复核 PR

[当前交接](docs/HANDOFF.md) · [源码目录](docs/MODULES.md) · [证明路线](docs/PROOF_MAP.md) · [待审 PR](https://github.com/Infinilux/ultimate-l-lean/pulls)

## 选好基线

向论文主线交付的 PR 以 `main` 为目标。若工作依赖尚未接入的引用证明，先核对 [references](https://github.com/Infinilux/ultimate-l-lean/tree/references) 上的依赖和约定的目标分支。在 PR 中写明依赖的提交或前置 PR。

首次协作可在接受邀请后运行以下命令。分支名按实际任务替换。

```sh
git clone https://github.com/Infinilux/ultimate-l-lean.git
cd ultimate-l-lean
git switch -c proof/my-lemma origin/main
```

已有仓库时在干净的工作区运行 `git fetch origin`，再执行最后一行。若已经在自己的分支上开发，先保存当前改动，再合入最新目标分支。

## 新增或移动模块

| 文件 | 如何处理 |
| --- | --- |
| [src/](src) | 选择对应[源码目录](docs/MODULES.md)。模块名沿用文件名，去掉 `.lean`，导入时不带目录前缀。 |
| [lakefile.toml](lakefile.toml) | 将模块名登记在所属 `srcDir` 对应的 `globs` 中，避免同名或重复登记。 |
| [UltimateL.lean](UltimateL.lean) 或 [ExternalProofs.lean](ExternalProofs.lean) | 每个源码模块在两个入口中合计直接导入一次。即使已被另一个模块间接导入，也要登记。 |
| [CheckExternal.lean](CheckExternal.lean) | 新增关键结论时核对完整类型和公理依赖。如果消去了一项前提，可用固定目标类型的 `example` 展示新证明怎样接入下游。 |

多人同时修改这些文件时，按模块合并各自新增的行，保留已有测试。旧路径上的改动可用 `git status` 核对迁移结果。请勿用整份旧入口或旧版 Lake 配置覆盖目标分支。

## 复验

先用 Python 3.11+ 运行 `python3 scripts/check_layout.py`。这一步只检查路径、模块登记、直接导入和本地文档链接。

涉及 Lean 改动时，再按 [README](README.md) 依次运行两个构建目标和接口检查。依赖已构建时，可先单独检查文件。以下命令以 §2.1 的 Π₂ 定理为例。

```sh
lake env lean -DwarningAsError=true src/Paper/Section2/UltimateL_PiTwoTower.lean
```

核对 `#check` 与 `#print axioms` 的输出。若关键定理仍接收未证明的参数，请注明剩余条件和适用模型。保留原命题和模型范围，避免引入新公理、`sorry` 或 `admit`。

## 发起 PR

按实际文件暂存并提交改动后，在工作分支核对差异并推送。

```sh
git fetch origin
git diff --check origin/main...HEAD
git diff --stat origin/main...HEAD
git push -u origin HEAD
```

在[比较页](https://github.com/Infinilux/ultimate-l-lean/compare)核对 **base** 和 **compare**。如果目标是 `references`，上面的比较命令也要改用 `origin/references`。当前 [Lean CI](.github/workflows/lean-ci.yml) 只自动检查目标为 `main` 的 PR，并在两个长期分支收到推送时运行。

在 [PR 模板](.github/pull_request_template.md) 中记录已核验的提交、实际运行的命令和未运行的检查。解决冲突后请重新核对合并结果，尤其是共享入口和最终定理的假设。
