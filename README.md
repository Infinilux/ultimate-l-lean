# Martin–Steel 策略与固定真值路径

[论文主线](https://github.com/Infinilux/ultimate-l-lean/tree/main) · [引用证明](https://github.com/Infinilux/ultimate-l-lean/tree/references) · [固定模型与迹分离](https://github.com/Infinilux/ultimate-l-lean/tree/dot/woodin44-final-20261226) · [分支索引](https://github.com/Infinilux/ultimate-l-lean/blob/main/docs/BRANCHES.md)

本分支保存 2026 年 12 月 23 日的证明版本 [ed99cf7f](https://github.com/Infinilux/ultimate-l-lean/commit/ed99cf7fb88300efdffb280c2030b21f36ef2de2)。两组结果分别处理测度塔上的可数相容性，以及带符号真值分歧在固定赋值空间里的下降。

## 从获胜策略得到一条分支

[gh_martin_winning_strategies_thread](src/References/Woodin/UltimateL_WoodinGHMartinStrategyThread.lean) 从按层选定的获胜策略出发，构造一条函数 `b`。每个指定层的集合都含有 `b` 的一个相应长度的初段。接着读 [gh_martin_ballot_tower_complete](src/References/Woodin/UltimateL_WoodinGHMartinBallotTower.lean)，查看树、时钟、可数选择和比较数据如何进入塔完备性的证明。

若要直接使用从 Suslin 与余 Suslin 树到同质呈示的推论，见 `references` 中的[gh_martin_two_suslin](https://github.com/Infinilux/ultimate-l-lean/blob/79c084f9df3ff5845f623b4f91df620f3caba0c9/src/References/Woodin/UltimateL_WoodinGHMartinTwoSuslin.lean)。

## 从真实分歧得到极小状态

- [GHFixedTruthMinimum](src/References/Woodin/UltimateL_WoodinGHFixedTruthMinimum.lean) 定义 `GhFixedTruthState` 和 `GhFixedTruthMinimum`。限制的是路径离开指定赋值空间之前的部分，两个原真值表保持不变。
- [GHFixedMinimumTransfer](src/References/Woodin/UltimateL_WoodinGHFixedMinimumTransfer.lean) 的 `gh_fixed_minimum_transfer` 分别使用两侧旧赋值上的 `GhTruthRows`，把同一个极小状态传至新的表。
- [GHMovingPinnedTest](src/References/Woodin/UltimateL_WoodinGHMovingPinnedTest.lean) 给出移动编码中固定测试的读法。共同输入和带名极小元的后续分析见 [dot/4.4-verified-2026-12-23-batch8](https://github.com/Infinilux/ultimate-l-lean/tree/dot/4.4-verified-2026-12-23-batch8)。

比较版本时可先查 [GHMartinStemTransport](src/References/Woodin/UltimateL_WoodinGHMartinStemTransport.lean)。这个文件与[引用分支的版本](https://github.com/Infinilux/ultimate-l-lean/blob/79c084f9df3ff5845f623b4f91df620f3caba0c9/src/References/Woodin/UltimateL_WoodinGHMartinStemTransport.lean)有差异。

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
