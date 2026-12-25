# 原实闭包内的 Martin–Steel 可数最小标签比较

分支：`woodin44-item4-marked-scs`。这是②‑2选定的实际 MS 源，不是最终截面秩比较表 C。文中 M 是承载实际测度、商图和满足解的外部集合论模型；N 是与 M 有相同实数的原模型，经全嵌入 u 读值。

`ms_original_countable_comparison_table` 在 N 里同时构造一张表 O。对任意真实正名字 x,y、同一词坐标 i 和其真实最小标签 a,b，有：

    O(i,(x,y)) ↔ (在 M 内存在 a 到 ω 的注入) 且 a≤b。

因此只要两者至少一个可数，O 如实判定 a≤b。如果两个都不可数，O 不判定它们的相对大小。「可数」在上述模型中由实际集合函数作证，不是外界看模型可数。

为什么能下移：只通过共同实数传送实际候选词的边表和 ω 的子集，而不传原测度池、序数码或原满足解。测度图射在可数序数上逐点固定。若某个满足解 f 的第 i 项为可数最小值 a，子水平集 {j : f(j)≤a} 是可回传、对子节点闭合的内部良基图；其在 N 的真秩 r 满足 u(r)=a。反方向，任何原模型中的真良基闭图证书给出真实最小值：所有解均支配该良基图的秩，而且能把整张闭图的真秩同时写入一个合法解。原模型可在所有名字上用同一个公式找证书，无需逐个选取实参数。

严格核验的五模块：MSCountableChart，MSWellfoundedCone，MSNativeActiveEdges，MSNativeLowRead，MSCountableComparison（文件名前缀 UltimateL_Woodin44）。最终公理审计只有 propext、Classical.choice、Quot.sound。原模型全部两侧不可数时的比较，以及由有限词读取最终 SectionHeight 的统一表，**未由此证明**。
