# 4.4 标记测试可以缩到主种子吗？

[旧模型问题](GH_OLD_THETA_HANDOFF.md)的局部化现在有一条可直接使用的结论。可以保留固定实数、配对指标和整个解码失败条件。原 HOD 秩截段只得到精确的交。**尚未排除旧模型的严格 Θ 界，也未给出 SCS 成功见证。**

## 可用的入口

从 [`gh_union_test_origin`](../src/References/Woodin/UltimateL_WoodinGHUnionTestOrigin.lean) 取原来可数的外层模型 V，实际的 N = L(A,ℝ)，以及 $K=V_\alpha^{\mathrm{HOD}^N}$ 和失败点 x。这里 V 和 K 初等等价。N 有 `GhIndexedGap`。所有序数、有限序列和良基性均在相应的模型内解释。

1. [`gh_union_native_principal`](../src/References/Woodin/UltimateL_WoodinGHUnionNativePrincipal.lean) 给出 Aₓ 在 **V 中** 的 UB 性。由 trace，N 中的每个实数集都属于 V 的 Γ。把 N 内部计算的主模型按原来的映射送入 V，得到以 Aₓ 为参数在 V 里直接构造的 S = L(Aₓ,ℝ)。[`gh_union_nested_iso`](../src/References/Woodin/UltimateL_WoodinGHUnionNestedClass.lean) 证明该对应是满的。S 有同一 x、f、g 的 `GhIndexedGap`。
2. [`gh_union_principal_gap`](../src/References/Woodin/UltimateL_WoodinGHUnionPrincipalGap.lean) 中的关键是任意成功的已表示码都会往上传。先在 S 中恢复双侧投影树，用[序数树投影绝对性](../src/References/Woodin/UltimateL_WoodinGHUnionProjectionUp.lean)把同一对树移入 N，然后在 N 中应用 Martin 定理。实数语言真值也保持，所以 N 的失败排除了 S 中所有允许的解码器。原先的正见证则由主种子的定义取得。
3. S 中还证明了 [`GhGeneratingTests`](../src/References/Woodin/UltimateL_WoodinGHUnionGenerator.lean)。每个成功解码图 E 都使 L(E,ℝ) 等于 S。由 [`gh_union_generating_top`](../src/References/Woodin/UltimateL_WoodinGHUnionGeneratingTheta.lean)，在 S 内，任意种子模型中有标记见证当且仅当它的 Θ 等于 Θˢ。这也等价于该模型就是 S。新主种子的 Wadge 秩是所有严格较小的实数集种子模型的 Θ 的上确界。
4. 若要直接证明分离，可用 [`gh_union_separation_of_no_native_counterexample`](../src/References/Woodin/UltimateL_WoodinGHUnionTraceGap.lean) 排除这个带 UB 来源和生成性质的局部反例。也可以用同文件的 `gh_union_separation_of_native_reduction` 给出相应的 SCS 见证。两条出口都有一个待证前提。

## 原 HOD 截段保留多少

[种子模型的实数幂集](../src/References/Woodin/UltimateL_WoodinGHUnionSeedRank.lean)由它的 Θ 唯一确定，在 N 中是 OD 的。它属于 S，又含有 Aₓ，因此可以用它和 ℝ 重建 S。由此得到 [HODˢ 到 HODᴺ 的包含](../src/References/Woodin/UltimateL_WoodinGHUnionSeedHOD.lean)。[秩比较](../src/References/Woodin/UltimateL_WoodinGHUnionRankRestriction.lean)只在共同传递集上比较两张层级递归表，避免假设两个幂集相等。

[`gh_union_marked_cut`](../src/References/Woodin/UltimateL_WoodinGHUnionHODCut.lean) 在相同高度 α 给出 $K'=V_\alpha^{\mathrm{HOD}^S}$ 到 K 的保成员映射。像恰为 K ∩ HODˢ，且含 x。这里使用 N 内部的 S，和外层直接构造的 S 的对应如上。没有证明 K′ 满足 ZFC、与 V 初等等价，或与 K 实数相同。主种子模型也可能就是 N。因此这个结果不能单独作为严格递降，更不能把 K 的失败谓词直接搬到 K′。
