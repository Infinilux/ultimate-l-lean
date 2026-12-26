# 通过种子截面检验迹分离

[论文主线](https://github.com/Infinilux/ultimate-l-lean/tree/main) · [引用证明](https://github.com/Infinilux/ultimate-l-lean/tree/references) · [固定模型与迹分离](https://github.com/Infinilux/ultimate-l-lean/tree/dot/woodin44-final-20261226) · [分支索引](https://github.com/Infinilux/ultimate-l-lean/blob/main/docs/BRANCHES.md)

本分支是 Woodin 注 4.4 的一条备选路线，证明版本为 [15fe1baa](https://github.com/Infinilux/ultimate-l-lean/commit/15fe1baaa342b2b397a6718112b8eab46a6ddd09)。它把一个局部问题缩小到双重编码的像上。在指定的截面上，能否找到一个普遍 Baire 集，与原标记集合逐点给出相同答案？

## 已有的归约

[GHFiniteStrict](src/References/Woodin/UltimateL_WoodinGHFiniteStrict.lean) 从有限基条件出发构造 HOD 中的标记图。`gh_finite_hod_graph` 只用到三项额外条件中的 `GhFiniteBasis`。后文通过 `include systems` 引入 `GhCodeSystems`。

[GHTraceStrict](src/References/Woodin/UltimateL_WoodinGHTraceStrict.lean) 给出三个相互关联的结论。

| 定理 | 作用 |
| --- | --- |
| `gh_gamma_test_ub` | 在 `TopGamma` 和 `Trace` 等假设下，把限定于 Γ 的实数测试表示成普遍 Baire 集。 |
| `gh_section_ub_of_match` | 若普遍 Baire 集 `C` 在 `y ↦ ((y, f), b)` 的编码像上与 `E` 一致，就能推出相应种子截面 `B` 具有普遍 Baire 性。 |
| `gh_separation_of_no_escape` | 在 `GhFiniteBasis` 和 `¬ GhEscapingSection` 下推出 `Derives ultimateZFC (negative traceSentence)`。 |

## 哪一步仍需证明

第二条定理中的 `agree` 是逐点一致的前提。第一条定理给出的集合还要满足这个前提，才能应用第二条。文件末尾的 `gh_trace_separation` 和 `gh_trace_strict` 仍接收 `GhFiniteBasis` 与 `GhCodeSystems`。沿固定标记双树路线得到的分离见 [PR #31](https://github.com/Infinilux/ultimate-l-lean/pull/31)。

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
