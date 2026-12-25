# ①：负实数截面秩剖面树（B = 原见证 E）

**范围**：这份交接只覆盖正面路线①的候选与树。**没有证明字母界，也没有证明 Woodin 注 4.4**。本构造不使用 Woodin Σ₁ 见证反射。分别列出已验接口和当前接线缺口。

## 同一模型、同一个投影

取原 trace 中 D=L(Γ,ℝ)，N=L(A,ℝ)。项目 [gh_trace_common_ad_scale_cover](src/References/Woodin/UltimateL_WoodinGHTraceScaleJoin.lean) 给出共同的 AD 上模型、逐元素不变的包含映射、同一实数全集，以及对每个 N 中实数集的普通正树；该声明的 `source` 参数不能忽略。对 trace 使用的可数 ZFC 背景和真类 Woodin 前件，[`gh_ub_scale`](https://github.com/Infinilux/ultimate-l-lean/blob/79c084f9df3ff5845f623b4f91df620f3caba0c9/src/References/Woodin/UltimateL_WoodinGHTracedScaleSource.lean) 在 `references` 的明确快照提供逐个 UB 实数集的所需标度。这里是源码依赖对照，不声称后者已复制进本专题分支。以下仅在 D 内选这条来源给 E 的一棵树 T，不要求它标签 <Θᴺ，也不预设新树。取 B=E（在 D 中是包含像）；正归约是恒等连续映射，原 x、f、g 不动。

## 删去非必要节点

对每个 z∈E，T_z 是序数树的非空闭枝集，有唯一字典序最左枝 b_z：逐位选可延长成一条完整枝的最小下一字母，递归结果的每个前缀在 T，故结果本身是枝。ZF 的分离和替代把 z↦b_z 做成实际集合函数，无须挑选实数良序。K 是 (z,b_z) 的所有前缀组成的树。K⊆T 保证负面不会新增；每个真 z 的原最左枝保留，故 p[K]=E。**不**要求 K 的每一条极限枝都是某个最左图的点。

## 真实负截面的秩与行

在 D 内，对每个实际负实数 y∉E，K_y 无枝。其有限节点可良序，故子节点指向父节点的关系良基（若一个非空子集无极小元，就从中递归选最小后继，得到枝）；不用对每个 y 选择任意秩函数。取其唯一真高度 r_y。对非空有限数字串 s，每个见于 K 的 (s,u) 定义
```
C_s = {y∉E : s ⊑ y},
F_{s,u} : C_s → Ord,   F_{s,u}(y)=r_y((s,u)).
```
y extends s precisely when this same paired node belongs to K_y. 当 C_s 为空，若有任何合法节点，则所有行是同一个空函数；若没有合法节点，行族为空。这一点防止空负截面凭空制造阳性输入。

固定 D 中一个原有限词空间到任意序数的单射 j。固定 s，只保留不同的函数 F（逐点相等），按「实现 (s,F) 的最小 j 编号」递增排列；记 λ_s 为该良序的序型，row(s,i) 为第 i 行。不同的 j 可能产生不同序型，评估②时必须固定一个。所有定义只用 D 中的集合与替代。**高度值和标签是不同的东西**：可选任意足够高的 η 容纳读出的高度，不要求 η<Θᴺ。

## 新树为什么可以拼接彼此无关的源节点

设 α=sup{λ_s: s 是有限数字串}（包括空串，与 Lean 的实际标号表一致；新枝只读取非空前缀）。新树普通节点是等长的 (s,t)∈ωⁿ×αⁿ，满足：

1. 对每个 k<n，t(k)<λ_{s↾(k+1)}。
2. 对每个 k+1<n 和所有 y∈C_{s↾(k+2)}，
   row(s↾(k+2),t(k+1))(y) < row(s↾(k+1),t(k))(y)。

前缀仍满足同样约束，这是一棵集合意义的树。给 x∈E，逐层选 b_x 的节点所在行的**唯一**编号。对与较长数字前缀一致的每个负 y，这两个相邻原节点属于同一个 K_y，是真实的一步扩展，故秩严格下降。这样得到投影覆盖。
反之，若有一条投到 x∉E 的新枝，则在所有层代入同一真实负 y=x，会得到一条 ω 长的序数严格下降列，矛盾。新枝的相邻行**无需**由彼此相容的原正节点代表，这正是区别于给整棵树重新编号之处。

例如 E={x:x(1)>0} 可取一棵正树，要求其第一见证字母等于 x(1)>0，其余为零（取真枝的所有前缀）。在每个长度一的数字串 s 上，都有无穷多真最左子字母；同一 s 亦有负延长 y。但对负 y，每个长度一的原节点在 K_y 内都没有后继，所以所有行都是常零行，新树该处只用一个字母。这表明压缩可以严格，**不保证**对给定的原 E 一定严格。

## 给②的命题

固定上述 K 和排序。证明 **sup_s λ_s < Θᴺ** 就足够，毋须限制原 T 的序数、所有原子节点数、各 r_y 的值域或容纳高度的 η。可直接取一枚 ξ<Θᴺ 使所有 λ_s≤ξ；只证明每列单独 <Θᴺ 而不知道 D 是否保持 cf(Θᴺ)>ω，不够。从左枝实数可在 D 中给 α 一个满射（用一个自然数指定前缀长度；无效输入返回默认值；α=0 单列处理）。这只控制 **Θᴰ**，不能偷换成 Θᴺ。满足②且 D 中具有此树后方可用 [单侧回传](UltimateL_WoodinOneSignMinimumReturn.lean)。


## 已核验的接口

- [负截面真高度与行](src/References/Woodin/UltimateL_Woodin44SectionProfiles.lean)：`section_height_table`、`source_node_profiles`。负截面的规范高度表在 D 内构造。
- [逐列压缩](src/References/Woodin/UltimateL_Woodin44GlobalRowChart.lean) 和 [真实前缀标号](src/References/Woodin/UltimateL_Woodin44SourceRowLabels.lean)：`ActualRowOrdinal` 明确给出同列最小代表的序关系、规范高度以及满射的实际值域 α。
- [普通树和真实源枝](src/References/Woodin/UltimateL_WoodinRankProfileTree.lean)、[分支标签函数](src/References/Woodin/UltimateL_WoodinRankProfileSource.lean)、[行读表](src/References/Woodin/UltimateL_WoodinRankProfileRealized.lean) 和 [集合论组合](src/References/Woodin/UltimateL_Woodin44ActualProfileTree.lean)：具体产生新树而非假设存在解。
- [源树完整入口](src/References/Woodin/UltimateL_Woodin44LeftmostProfileTree.lean)：`gh_actual_leftmost_profile_tree` 在任意 ZF、给定原普通正树的情况下构造左支核心、字母 α、新树和精确投影；不用加入无枝有秩、DC、列枚举或小序数假设。指定源节点编号 j 时可用 `gh_actual_profile_at_word_code`。
- 专题分支 `gh_trace_common_ad_scale_cover` 提供上面的相同实数、相同 E 的原树接口。源树实例已过严格核验，专门的 trace→最终树整体入口仍在编译，本段不替代那个核验。
- **没有任何 α<Θᴺ 结论**。②需要界住的是 `GhActualProfileWidth` 中满射的那个 α；穷尽同一列的不同函数后才计算序型，而不是按对应秩值的大小计数。
