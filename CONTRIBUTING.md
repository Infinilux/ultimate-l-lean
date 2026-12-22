# 向 main 提交证明

长期分支只有 `main`（原文推理）和 `references`（引用结果的证明）。合并前请区分论文实际使用的结论与本项目选取的证明路线。

接受 GitHub 协作者邀请后，可直接在本仓库建分支。以下示例从可数塔的基模型部分开始。

```sh
git clone --branch main https://github.com/Infinilux/ultimate-l-lean.git
cd ultimate-l-lean
git switch -c proof/ground-sound
```

如果已有本地仓库，执行 `git fetch origin` 后从 `origin/main` 新建自己的分支即可。其他任务可以另选分支名。

## 开始前

1. 从 [README 的任务表](README.md) 找到对应定理，在 [CheckExternal.lean](CheckExternal.lean) 核对其类型、模型范围和未证假设。
2. 新增模块时，先选[源码目录](docs/MODULES.md)，将原样的模块名加入 [lakefile.toml](lakefile.toml) 中对应 `srcDir` 的 `globs`，并在 [UltimateL.lean](UltimateL.lean) 或 [ExternalProofs.lean](ExternalProofs.lean) 中导入。导入名不带目录前缀。
3. 按 [README](README.md) 运行检查。局部验证可先运行 `lake env lean -DwarningAsError=true src/References/Steel/UltimateL_SteelCriterion.lean`，前提是已构建它的依赖。

新增、移动或重命名文件后可用 Python 3.11 及以上运行 `python scripts/check_layout.py`，检查模块注册、入口导入和文档中的本地链接。

## 已在旧路径开发

请先提交自己的改动，再在工作分支合并 `origin/main`。Git 通常会把对旧文件的修改带到新位置。请用 `git status` 确认路径，新增模块要自行按上面的规则放入目录。BaseHit 的新位置为 [src/Support/MeasuredTrees](src/Support/MeasuredTrees)。

## 提交 PR

```sh
git add src/References/Steel/UltimateL_SteelCriterion.lean
git commit -m "Prove the ground model lemma"
git push -u origin HEAD
```

示例中的文件名和提交信息请换成实际改动。在 [GitHub 比较页](https://github.com/Infinilux/ultimate-l-lean/compare/main...proof/ground-sound?expand=1) 选择自己的分支作为 **compare**，确认 **base** 是 **main**。

PR 描述中写出导出定理、消去和保留的前提、运行过的命令与结果。如果只完成局部归约，请说明尚缺的引理。不要通过新增公理、占位证明或改弱目标来关闭证明任务。
