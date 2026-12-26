# 解码器、带名极小元与一元迹公式

[论文主线](https://github.com/Infinilux/ultimate-l-lean/tree/main) · [引用证明](https://github.com/Infinilux/ultimate-l-lean/tree/references) · [固定模型与迹分离](https://github.com/Infinilux/ultimate-l-lean/tree/dot/woodin44-final-20261226) · [分支索引](https://github.com/Infinilux/ultimate-l-lean/blob/main/docs/BRANCHES.md)

这个分支保存 2026 年 12 月 23 日第八批证明 [c2a6be54](https://github.com/Infinilux/ultimate-l-lean/commit/c2a6be5480926d2f06dadea35715a428bbd95d9a)。重点是当两侧编码移动时，哪些参数能保持不变，以及一元公式的见证怎样接入分离推导。

## 源码阅读顺序

| 问题 | Lean 入口 | 读法 |
| --- | --- | --- |
| 解码了哪条指令 | [GHFullLengthDecoder](src/References/Woodin/UltimateL_WoodinGHFullLengthDecoder.lean) · [GHOriginalHCSentence](src/References/Woodin/UltimateL_WoodinGHOriginalHCSentence.lean) | 从 `gh_full_length_decoder` 追到原句的 HC 表达。 |
| 两侧是否真的共享输入 | [GHNamedMinimum](src/References/Woodin/UltimateL_WoodinGHNamedMinimum.lean) · [GHMovingSynchronizedMinimum](src/References/Woodin/UltimateL_WoodinGHMovingSynchronizedMinimum.lean) | `gh_moving_synchronized_minimum` 区分共同输入和两个成功输入都不在对方模型中的情形。后一种情形不能互换见证。 |
| 怎样降回小模型 | [GHLocalScSDescent](src/References/Woodin/UltimateL_WoodinGHLocalScSDescent.lean) | `gh_local_scs_witness_for_matrix` 使用两棵树的字母表均低于小模型 Θ 等条件，保留矩阵真值。 |
| 如何只用一个实数参数 | [GHUnaryTraceMatrix](src/References/Woodin/UltimateL_WoodinGHUnaryTraceMatrix.lean) · [GHUnaryRootBasis](src/References/Woodin/UltimateL_WoodinGHUnaryRootBasis.lean) | 在 `gh_unary_matrix_iff` 中核对编码，再看 `gh_trace_presentation_of_unary_original_basis`。 |

## 仍作为输入的命题

一元路线使用 `GhUnaryOriginalBasis`、`GhTracedUnarySigmaScale` 和 `GhTracedSmallMartin` 得到 `GhTracePresentation`。[GHTraceConclusion](src/References/Woodin/UltimateL_WoodinGHTraceConclusion.lean) 中两个推论还接收 `NativeInputs`，其中 §3.9 另需 `Consistent conjectureTheory`。直接沿固定模型证明读到迹分离，请看 [PR #31](https://github.com/Infinilux/ultimate-l-lean/pull/31)。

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
