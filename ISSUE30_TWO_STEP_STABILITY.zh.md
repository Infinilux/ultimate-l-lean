# Issue #30：固定原五参数读法满足真正的两次小强迫稳定性

**本批已经消掉 Steel 4.2 在本项目的一项输入：两次小强迫稳定性。**
另一项塔正确性还没有消掉。这里使用与上一批（★）完全相同的实际输入；不是已经构造了原 N 所需的导出模型或星树。
参照 [Steel, *The Derived Model Theorem*, 4.2](https://math.berkeley.edu/~steel/papers/dm.pdf#page=17)
和 [6.6](https://math.berkeley.edu/~steel/papers/dm.pdf#page=30)。本文只说明下述已编译的特例，不把文献结果作为公理。

## 入口及适用范围

`UltimateL.Intro.WeakCollapse.Steel66.stability_of_five`（`...FiveStability.lean`）。
M 是项目内任意 ZFC 结构，ω < Λ，Λ 是极限序数且其中的 Woodin 共尾。
给定普通 Lévy 坍缩及**指定的**全长泛型 H、地面检验名嵌入 j，T=M[H]。
给定 D ⊨ ZF、满成员嵌入 d:D→T 和 D 中满足 `FiniteShell.fromLeft_m ψ` 的
[ω,L,S,R,p,x,f,g,β,E]。这包括实际树和实数集、原解码和带标记的成功。
要求 d(R)=R*ₕ（所有有界初段的实数）并对齐 S,p,x,f,g 的检验值。
不要求 β 是额外的地面参数，不要求地面 S 的大小或秩小于 Λ，不另给中间模型的成功集。

记 χ=`issue30VirtualReadSchema ψ`、a=`issue30Args p s x f g`。结论为

> 对每个 δ∈Λ，M 满足 `issue30Stable_m χ`，赋值为 ((a.push ω).push δ)。

具体的外部可数版 `SmallStep.two_step` 说：第一步是真偏序 P 和指定泛型，P 可注入某 μ<δ；在第一扩张内，第二步偏序 U 可注入检验值 δ，取其任意指定泛型。对**第一扩张内的每个实数 y**，第一次扩张中 χ(a,y) 与第二次扩张中 χ(a,y) 等值，传参与 y 都用各自实际检验名嵌入。
特别是第二步允许等于 δ 的大小，不是两次都要求 <δ。授权读法是同一个 χ，五个参数按同一嵌入移动；没有把 E 或 β 作为 χ 的新自由参数。

## 如何得到它

1. **同一次小扩张的吸收。** `SmallStep.absorb_at_limit` 给定任意小偏序 X 和原定泛型 g，在 M、M[g] 两侧各构造一个全长普通 Lévy 泛型，及两最终扩张的满射同构 e。e 在全部 M 的检验值上交换，且把第一侧真实 R* 恰送到第二侧真实 R*。这里用到外部可数性以取泛型。小偏序不要求初始有顶、不要求载体低秩：取 g 命中的条件下方锥，按大小见证注入序数，换成有顶低秩表示，再按原生同构回到同一个扩张；用该表示和小强迫保持定理证明 Woodin 仍然共尾。
2. **不是“两个任意泛型的 R* 相等”。** 取较高的 Woodin κ，普通前缀到 κ+1，与有限序列坍缩的稠密表示一起吸收小强迫。只在左前缀扩张取一条尾泛型，右边由同构运送。对任意足够晚的切口，用对应的前缀和同一截断尾重建该切口；逐表双向比较读实，得到 R*，不要求最终扩张中的每个实数都有有界支承。特别不排除 cf Λ=ω。
3. **为何适用于指定 H。** `ground_signal` 从给定 d、H、E 取回地面 β，建立一次有限有符号问句。对称名齐性 `fixed_truth` 把这个问句送到上一步实际构造的左泛型，不把 H 本身换成一条声称相同的新泛型。由同构连同 R* 和全部地面参数送到右泛型。`signed_result` 通过已证小壳比较把这个有符号问句解释成虚拟读法的真实位；正负两种均有效。
4. **允许新实。** 第一次只搬存在的成功层（`retain`），在第一扩张用 `retarget` 在同一层的同一成功集上对新 y 重新取位，再用 `unchanged` 搬这一个位。第二次使用的是保留下来的共尾 Woodin。没有先假设中间模型能用原测试成功，也不需要断言各模型中最小位置相等。
5. **去掉外部可数性。** `pull_signal`、`stable` 对含 13 个给定对象的可数初等子结构，用检验名和规范 R* 名构成的强迫公式向下反射原有符号问句；只在小模型另取泛型。内部稳定性公式再向上反射。没有把“存在外部泛型”作为一阶句反射；也没有使用外部良基性、标准自然数或额外不可达。

## 与原 (★) 和 4.2 的接点

`Steel66.pair_of_five`（`...FiveToPair.lean`）在上述输入和真实地面 Baire 空间外，**仅另要求**共尾多个 δ<Λ 是 Woodin 且满足同一 χ,a 的 `issue30Tower_m`。
它直接使用 `trace_of_five` 的同一个 Y：
Y 满足原 `GhFixedGoal`、`Issue30Exact`，且每个地面实数 y 上 y∈Y ⇔ j(y)∈d(E)。
对同一个 Y，得到地面的 `GroundPair` 和对全部大小 <Λ 偏序的 `QComplements`。
这里没有再选一个只有形式相同的答案集。

**仍未得**：实际塔样本上的 `issue30Tower_m`、原 N 的真实安放和所需树/读法输入、把地面所获双树在所有有界阶段的投影逐位认作原 d(E) 并接回 Hom*。不能仅凭地面位相等把 d(E) 认作 j(Y)。

## 重放顺序

Lean 4.36.0，`-DwarningAsError=true`；以下条目均加前缀 `UltimateL_WoodinIssue30`、后缀 `.lean`。
由已入库 `TraceOfFive` 起，末件另用已入库 `InternalTests`。各文件均有 `#print axioms`；仅标准公理。

1. `LevyImage`
2. `FilterJoin`
3. `SplitImage`
4. `CutReplace`
5. `ActualExtension`
6. `MoveTable`
7. `MoveRead`
8. `CoverByTail`
9. `LiftOrdinaryTail`
10. `SpliceJoint`
11. `SpliceStar`
12. `AbsorbOrdinary`
13. `OrdinalCone`
14. `AbsorbSmall`
15. `SmallSurvival`
16. `SignedResult`
17. `ShiftRead`
18. `TrueTwoStep`
19. `PullSignal`
20. `InternalStable`
21. `FiveStability`
22. `FiveToPair`
