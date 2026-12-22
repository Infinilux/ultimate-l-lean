# 向 v10 分支提交证明

接受 GitHub 协作者邀请后，可直接在本仓库建分支。以下示例从可数塔的基模型部分开始。

```sh
git clone --branch countable-steel-v10 https://github.com/Infinilux/ultimate-l-lean.git
cd ultimate-l-lean
git switch -c proof/ground-sound
```

如果已有本地仓库，执行 `git fetch origin` 后从 `origin/countable-steel-v10` 新建自己的分支即可。其他任务可以另选分支名。

## 开始前

1. 从 [README 的任务表](README.md) 找到对应定理，在 [CheckExternal.lean](CheckExternal.lean) 核对其类型、模型范围和未证假设。
2. 新增模块时，在 [lakefile.toml](lakefile.toml) 中选一个对应的库注册，并在相应的 Lean 入口导入。保持已有模块名，以免影响下游导入。
3. 按 [README](README.md) 运行检查。局部验证可先运行 `lake env lean -DwarningAsError=true UltimateL_SteelCriterion.lean`，前提是已构建它的依赖。

## 提交 PR

```sh
git add UltimateL_SteelCriterion.lean
git commit -m "Prove the ground model lemma"
git push -u origin HEAD
```

示例中的文件名和提交信息请换成实际改动。在 [GitHub 比较页](https://github.com/Infinilux/ultimate-l-lean/compare/countable-steel-v10...proof/ground-sound?expand=1) 选择自己的分支作为 **compare**，确认 **base** 是 **countable-steel-v10**。仓库默认分支仍为 `main`。

PR 描述中写出导出定理、消去和保留的前提、运行过的命令与结果。如果只完成局部归约，请说明尚缺的引理。不要通过新增公理、占位证明或改弱目标来关闭证明任务。
