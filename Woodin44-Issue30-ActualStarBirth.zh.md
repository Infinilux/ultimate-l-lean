# Issue 30：指定 H 的所有 ℝ* 实数、真实有界出生与返树

## 结论

沿用前批 `actual_pair_of_five` 的输入，不另假定新实数处的投影读法。M ⊨ ZFC，Λ>ω 为 Woodin 共尾的极限，H 是指定的全长 Lévy 泛型，T=M[H]，j 为 check 映射。D ⊨ ZF，d:D→T 是 FullMap；给定同一行 m 满足 `fromLeft_m ψ`，其中 d(m₃) 就是按有界前缀定义的 ℝ*，d(m₂,m₄,m₅,m₆,m₇) 分别是 j(s,p,x,f,g)。这里的左侧公式、s 和 p 的资格仍是实质输入。记 E=d(m₉)。

* `Steel66.actual_star_pair` 在 M 找到同一对对所有大小 <Λ 的偏序绝对互补的树 V,W。对 **T 内每个 y**，有
  * y∈E ↔ y∈ℝ* 且 y∈p[j(V)]；
  * y∈ℝ* 且 y∉E ↔ y∈ℝ* 且 y∈p[j(W)]。
* `birth_of_five` 输出真正的 `ProductLevy.RStarHomBirth` 以及原 x,f,g 测试在 E、ℝ* 上的成功。`signed_birth_of_five` 额外在同一真实有界阶段给出正、负树的 `StageProjectionUnion`，分别恰为 E 和 ℝ*∖E。未假定 Λ 正则或 cf Λ>ω。这里不能将 ℝ*∖E 换成所有终模型实数对 E 的补；没有声称当前定义需要后一条件的更强版本。
* `returns_of_five`：若有 ZF 模型 N、V₀ 和 FullMap h:M→N、i:T→V₀、r:N→V₀，满足所有地面参数的 i∘j=r∘h，且 i(ℝ*)=r(ℝᴺ)，N 有所需 DC，则在 N 有 Y，r(Y)=i(E)，Y 通过 h(x),h(f),h(g) 的原测试并有双树。`marked_of_five` 因而给出原有 `GhMarkedSCSBasis`。特别地，若 D 自身包含这个地面且检查映射相合，则 `same_set_of_five` 在 D 直接给出原第九槽 m₉ 的双树；无需假设有另一个成功集。

* `strict_return_of_five`：若再给出目标 N 自己的 Θ，则结论可加强为 **同一个** α<Θᴺ、同一个 ω×α 和同一有限词空间上的两棵树。`GhTwoSuslin` 的定义只要任意序数树；`common_small` 先在 N 里对正负两树分别调用 `gh_small_suslin_projection`（仅枚举规范最左枝实际使用的标签），再取两个新序数中的较大者，用内部包含单射作坐标重编码。不是对旧字母表、外部 Θ 或 N[G] 的 Θ 作估计。

## 新实数为何也正确

1. 在共同模型中限制小因子图，得到对原树字母表的内部单射。逐坐标证明旧有限词经重编码恰为小因子像，对所有内部自然数成立。重编码的树只是小因子树的子树，足以单向传递有枝性。用投影反射回因子模型，不把外部良基性当输入。
2. 对每个符号 b，用单个一阶句表示：存在 ℝ* 实数使 b 侧树有枝，而原逐位询问答 !b。**实数受量词约束**，不是伪装成旧参数。用共同延拓转移该句，在右侧由 ℝ* 同一性找到对应因子实数；同一实数同时满足投影和反向答案，和因子中的真实地面读法矛盾。
3. 任一 ℝ* 实数有某个有界出生前缀。取更大的 Woodin 控制这个前缀偏序的大小；由该偏序上的强制互补性至少一侧有枝。送枝到指定全长 H，用第 2 步排除错号，再用原 m 行的真值判定，得到两个充要条件。
4. 真正的零截断偏序只有一个条件。由平凡强迫的名归纳，零阶段 check 映射满射。把“对所有小偏序强制互补”整体编为一阶公式，沿这个同构转移，不是只对外部挑出的偏序作断言。由既有投影并定理取得同一阶段的两侧结论，再接 `bounded_hom_fixed_witness`。

## 与实际 N 的距离

`gh_kw_traced_matching`、`GhKWMatched` 已得到的方块，其地面是 Prikry 外部 N[G] 中的 HOD(p)，直接右侧是 **N[G]**，而不是原 N。它给出这个地面的全长坍缩、check 相容性及 ℝ* 同一性；它本身没有给出 HOD(p)→原 N 的 FullMap，也没有从 N[G] 自动拉回任意实数集或树。即使 N[G] 没有新增实数，也不应从这一点推出所有树在 N。

故实际应用还要单独验证：同一地面的 Woodin 共尾；D、m、ψ 及五个参数的上述实际安放（若只在有界阶段出现，须先以相应地面吸收）；以及真正通往原 N 的方块或独立的回降论证。本批不把这些假设当成已证，也不声称注 4.4 已完成。

## 重放顺序

Lean 4.36.0，`-DwarningAsError=true`。声明只用标准公理 propext、Classical.choice、Quot.sound。下列模块名省略共同前缀 `UltimateL_WoodinIssue30`：

1. `FactorLetters`
2. `FactorBranch`
3. `FactorBit`
4. `ClashQuestion`
5. `FactorClash`
6. `OppositeSign`
7. `StarCover`
8. `StarReading`
9. `ActualStarPair`
10. `ZeroStage`
11. `TrueBirth`
12. `FiveBirth`
13. `ReturnFive`
14. `StrictReturn`
