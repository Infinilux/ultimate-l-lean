# Woodin 注 4.4：同一模型中的正面证明路线

状态：2026-12-25。本文是证明路线和缺口记录，不是已经完成的 Lean 证明。

## 目标

在原来的 N=L(A,ℝ) 内，固定 x、f、g 不变，把存在一个通过原 GhFixedGoal 的实数集，提升为存在一个仍通过原测试且同时有正、负序数 Suslin 树的实数集。若要求为已经选定的、带符号 Wadge 序最小且自对偶的原见证 E 造树，可以把新见证的两棵树沿归约拉回；不用改变测试，也不用改变 N。

## 文献证明：同一 N 内的 Σ₁ 反射

1. `gh_trace_st_natural` 把实际的 trace 和 UB 种子接到 N 的 AD⁺ 及 V=L(P(ℝ)) 前件。这里的幂集和决定性都是 N 内部的。实数全集 ℝ 以及原参数 x、f、g 由 `gh_parameter_members` 放在用双 Suslin 关系编码的传递载体之并 M_S 中。
2. `gh_scs_body_bounded` 与 `gh_scs_ambient_truth` 把原测试的非空性写为 Σ₁：∃Y [Y⊆ℝ 且 Y 通过原测试]。方括号内的公式是 Δ₀；不把旧见证 E 当参数。
3. 在 N 内用 Woodin 的 Σ₁ 反射定理，将这个存在句反射到 M_S。M_S 传递，故找到的 Y 在 N 内仍通过同一测试；`gh_union_marked_iff` 把反射结论接到 Y 的正、负树。若原最小 E 自对偶，则 E≤±Y，沿连续归约拉回相应两棵树即可。
4. **Lean 的未证输入**：上述文献反射的固定实例 `Derives ZFAD ghSTFixedInstance`，不是原测试的改写或参数资格。见 `UltimateL_WoodinSTTraceAntecedent.lean`、`UltimateL_WoodinSTFixedInstance.lean` 和 `gh_separation_of_st_fixed_instance`。已检查的条件定理不等于该输入也被证明。

原文：[Steel–Trang，Theorem 1（归于 Woodin）](https://math.berkeley.edu/~steel/papers/AD%2Breflection.pdf#page=1)。刊载的重述：[Chan–Jackson–Trang，Fact 3.15](https://doi.org/10.1017/jsl.2025.10151)。这里用 Theorem 1，不把 Theorem 3 的附加条件当成该反射定理的前件。

## 不把反射定理当输入：构造单侧源树

已严格通过 Lean 的 [24f98c1](https://github.com/Infinilux/ultimate-l-lean/commit/24f98c11f0a54d5724ef70b7e49e077540dbef2d) 给出 `gh_direct_high_projection_one_sign_return`：

- 在同实数的外模型 D 中，只需找一棵普通序数树，标签序数 α<Θᴺ。其投影 B 满足 E≤±B；B 不必通过原测试。
- 先把 B 的表示降回 N，再降下连续归约，利用 E 自对偶把两种符号都接通。于是 N 中得到投影恰为 E 和 ℝ∖E 的双树，并保留原 x、f、g 和原测试。
- **尚未得到**这样的 α、B、树。外模型给出 UB 标度或一个没有宽度界的投影，不足以调用此定理。

### 最新纸面进展：锥乘积的末端截断

[末端截断引理](Woodin44-EndCut.zh.md) 证明：在同真长度的总预良序中把锥乘积里的局部长度取到最小后，不再有位于所有真初段之上、总长度之下的额外末端。替换预良序时，用第二个实数携带截断阈值；每个真实秩可另选一个锥基来保留，无须假设单个局部模型看到全局共尾秩。

这个引理是纸面证明，未过 Lean。它只消除末端，不排除中间缺口：消掉某一段的差距，再接回长尾，严格变小可能被序数加法吞掉。也没有证明用于截断的函数码一定在原 sharp 载体，或实际乘积有 Θᴺ 以下的统一界。现在继续查能否同步控制各真初段，或直接构造足以调用单侧回传的源树。
