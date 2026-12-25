# Issue #30：固定反射到原推论 3.8–3.9 的接点

本次只核下游。不证明 Woodin 反射实例、Zhu 引理 7、逆导出模型，或 §3.7 强迫输入，不改原定理范围。

## 已经严格编译的接口

`UltimateL_WoodinIssue30Downstream.lean`：

- `countableSeparation_of_negTrace`：从对象理论的 `Derives ultimateZFC (negative traceSentence)`，得到正文所用的 `CountableSeparation`。在任一所涉模型中用语义健全性；若有相应的实数、UB 集合和 trace，就用 `satisfies_trace` 把三者组成正的 trace 句，与已推出的否定矛盾。这个步骤甚至不使用外部可数性，当然也不要求外部良基或标准自然数。
- `cor38_and_cor39_of_negTrace`：在上述负 trace 和 `TraceTests.{0}` 下获得推论 3.8 的对象语言推导，并在**保留** `Consistent conjectureTheory` 的情况下获得推论 3.9 的不可定义结论。调用的就是原来的 `native_cor38`、`native_no_definable_candidate`，不改结论。

用仓库工作分支快照、Lean 4.36.0、YesMetaZFC 锁定提交及 `-DwarningAsError=true` 编译。两个定理的 `#print axioms` 只有 `propext`、`Classical.choice`、`Quot.sound`。日志随源码提交；这是该文件对已有依赖的严格检查，不声称对整个分支重跑了冷编译。

## 上游应交哪一个精确接口

有两种等价的交付方式（指这条下游路线所需，无意声称所有原命题逻辑等价）：

1. **直接交负 trace 推导**，应用新定理。
2. **交原固定实例** `pr : Derives ZFAD ghSTFixedInstance`。工作分支已有
   `gh_trace_marked_of_st_instance pr`，给相同 trace 下的 `GhMarkedSCSBasis`；
   `gh_separation_of_st_fixed_instance pr` 已把它转成所需的负 trace 推导。
   所以完整的调用是
   `cor38_and_cor39_of_negTrace tests (gh_separation_of_st_fixed_instance pr)`。
   若将来直接构造一致的 `GhTraced` 固定 basis，也可用
   `gh_separation_of_marked_scs_martin basis gh_martin_relative_scs`，再接同一接口。
   一个单独选定的传递模型中为真的例子，不能冒充上述统一输入或对象理论推导。

## 不要误接到更强的既有接口

- `WoodinChoice` 要求整个 `L(ℝ,Γ∞)` 满足 AC；
  `WoodinFree` 要求其中相应的自由着色。现有 `WoodinChoice.free`、
  `WoodinFree.separation` 推向所需的分离。固定 basis 不给 AC 或自由着色，
  也无需把它们变成此路线的额外前提。
- `UltimateL_WoodinBridge.lean` 中的 `CodedDescent` 要求对任意相应 rank cut 内的
  非构造实数给 `CodedWitness`：它要在较大模型里提供 UB、满射、真实 Jensen 层及在
  较小 cut 中可读的 OD 证明。固定 basis 给的是**满足特定固定测试**的双树见证，不能
  只凭两边都有“见证”字样就把它直接填成 `CodedDescent`。
- `CodedDescentAtGap` 把该数据限于确实有 gap 的情形；`WoodinPointwise`
  是任意相应外部可数模型中逐实数的捕获。
  这些接口仍可独立研究。接原推论时，固定反射路线在
  `CountableSeparation` 会合，不需要先挤进其中任何一个更强的接口。
- §3.7 的 `TraceTests`（可数塔极大性、Steel 包含、匹配坍缩、弱封印）
  与 3.9 的一致性前提仍然保留。此提交不能宣称 §3.7、4.4 或 §3.8–3.9
  已从无额外前提的原假设完成。
