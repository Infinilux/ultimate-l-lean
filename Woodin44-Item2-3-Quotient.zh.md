# ②-3：原模型 Q 商与真实截面树的重标
本记录区分已经由 Lean 核验的构造和需要补证的数学前提。这里没有构造 ②-2 负责的 Q。

**已严格核验。** `gh_native_profile_quotient_image` 比较同一批实数的商，`gh_profile_actual_trace_no_order` 在现有 trace 外模型排除实数良序。给定原模型 Q 的精确二分和外层商的实际良序，`gh_profile_native_small_class_numbers` 在原模型中构造真实满射 `u:ℝ↠β`，核恰是 Q，而且 β 严格小于原 Θ。给定对真实标记截面的覆盖和核相容性，`gh_profile_small_tree_from_numbers` 对每个实际出现的 (s,完整秩截面) 取命名它的实数的最小 u 值，不选实数代表；在相同前缀中标签相同当且仅当全部截面相同。正投影仍是原 B。这些引理没有把旧编号保序当要求。

**还不是完整 ②-3。** 目标分支还没有固定 Q 二分的无条件 Lean 证明，下游还要核对 ②-2 的实际命名、同类条件以及原测试回传。不能以“外层商可良序”直接断言原模型拥有那个良序，也不能用“商大小 ≤Θ”代替 β<Θ。

**独立文献路线。** [Chan–Jackson, The Cardinality of Wellordered Disjoint Unions of Quotients of Smooth Equivalence Relations, Theorem 3.2 (Woodin)](https://williamchan-math.github.io/papers/disjoint_union_smooth.pdf#page=6) 给出 ZF+AD⁺ 下的详细证明，并非把本题见证反射列作前提。第一种情形：局部 L[S,d] 的 OD_S 齐性分块覆盖所有实数，用锥测度合并成可良序的类列。一个较直接的实现是先把局部分块按 Q 饱和，给 x 取与其 Q 类相交的最小块号；两点的块号在共同锥上相等恰对应 Q 等价。用可数交锥排除局部序号的无限下降。第二种情形：对未覆盖集用 Vopěnka 的 OD_S 强迫，利用 ∞-Borel 定义在同序数模型间的绝对性和产品泛性，得到两两不等价的完美族。所需是实际强迫、泛性与绝对性，而不是假设该完美族；此出处与核验状态不可混淆。
