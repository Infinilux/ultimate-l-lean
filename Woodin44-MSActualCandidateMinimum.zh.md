# Woodin 4.4 ②-2：回到实际 Martin–Steel 互补树源

目标仍为固定原 N=L(A,ℝ)、原 E；不改 GhFixedGoal 与原参数。

## 源码核对（references@79c084f）

实际 `gh_ub_scale` 的 `UBScaleGhAdapter.gh_source_certificate` 用 `high_complement_of_ub_tests` 获得足够完备、可数的负测度池，再经 `UBScaleScaleSource.measured_source_ub_comparisons_l` / `UBScaleSourcePool.measured_complement_inaccessible` 得到实际 Martin–Steel 互补有限检验树。它的真正节点谓词就是 YesMetaZFC 的 `Rq_complement_node_d`。原固定 GhFixedGoal 是对 E 的 Rt_truth_d 测试，不指定这一测度池、源节点编号、商表或序数界。

实际 source 给出：
- 有限测度池词空间 L 及一个实际单射 h:L→ω；
- `Rq_candidate_d(w,P,Q,T,x,t)` 是否为真实集中协调候选词；
- `Rq_ready_d` 为已到检验长度的非空编号候选词；
- `Rq_checks_d` 给所有 ready 词的各自标签上界，及相邻候选边的 `Rq_label_step_d` 下降检验。这项使用高序数商 chart 的 lift，不是只看候选树普通秩。

## 已严格证出原 N 对象

`UltimateL_Woodin44MSCandidateReturn.lean`
- `actual_ms_candidate_table_original`：对同一 N 与 ambient M 的满映射、同一真实 ℝ，整个 L 编号与所有真实有限数字词的候选真值组成旧可数集的子集，可编码成单个真实实数；同实数故回 N。N 中实际 `NativeCandidate(D,C,x,i)` 只读原 x、有限词和返回的固定表，精确 iff 原 ambient 的实际 `Rq_candidate_d(...,x,t)`（h(t)=i）。严谨使用 `rq_candidate_cut_l`，而非把整个高源树当作实数码。
- `actual_ms_candidate_edges_original`：整个 L 的直接子边关系，编码为两个真实自然编号的原 N 关系；对每个实际 t,u 精确 iff `Step_d ω t u`。不依赖 x；按第一张表过滤即可在 N 得任一实际 x 的候选集中图。

这是 MS 源**低维输入**的统一回传，不是每个外层规范最左枝节点的高标签相等或原左枝核心父子图。

## 已严格证出实际高标签系统结构

`UltimateL_Woodin44MSMinimumLabels.lean`
- `ms_child_label_lower`：真实 `Rq_pool_quotients_d` 规范商表中若 b∈lift(a)，将子标签降低到 b′≤b 保持严格下降；从实际 lift 见证的商函数值取得序数性，再用其传递性。
- `actual_ms_coordinate_minimum`：若 MS 完整检查存在一个真解 f，则在同一模型通过内部分离与 Replacement，给每个内部自然编号定义其在所有完整解中的最小标签；这些标签同时构成一个真实完整解。每个独立上界取其坐标的真实最小见证；每条父子下降取实现最小父标签的一个完整见证，然后把其中子标签降低至子坐标全局最小即可。无需把各坐标的见证选择成函数，无外部标准自然数假设。也无需假定整体候选图良基。

这些结果证明实际 MS 左支最小标签的一个更强结构（下一步可与实际 zip/branch 合同接通）。但不凭空推出 N 已能比较两个不同候选图的最小高标签。特别是候选图可以有无限枝，每枝却为坏的测度塔；原 `Td_measured_projection_d` 还要求该枝的 thread completeness，所以单纯取候选树良基秩无效。候选图等价的商也未必在 D 可良序；不能直接把上述原 N 的实码图等价当作②-3的 Q。

## 进一步精准目标

1. 将 MS 完整解逐坐标最小与实际普通源树的 GhChartLeftmost 逐列值接通（原源码 zip 节点和完整检查）。
2. 实际 `ActualUBOrdinalScale.limit` 有完整坐标下半连续性，而专题分支 `GhIndividuallyUBScale.ScaleCoordinateLimit` 暂仅传会员极限法则；若保留完整不等式，可证明归一化源中分配给 x 的范数向量才是真正的规范左支，而不是任意外部较大值。
3. 从已回 N 的统一候选图，证明固定高商系统各最小值如何比较/何时相同。这一步仍未证；高商 chart 不是实数码，仅仅只调用可数多个商嵌入也不保证其完整序数图可回传。

以上两个新增模块以固定 Lean 4.36.0、warningAsError=true 严格核验，只依赖标准 propext, Classical.choice, Quot.sound；无 sorry、新数学公理。

## 实际 MS 最小标签和归一化接口（已严格接通）

- `UltimateL_Woodin44MSExactSourceBranch.lean`：`ms_zip_branch_exact` 把**同一条**成对完整源枝逐点连接到实际完整 Rq_checks 标签解，而非只证明投影存在；`actual_ms_leftmost_coordinates` 证明实际旧树 GhChartLeftmost 的右坐标恰是完整解的各坐标全局最小值。
- `UltimateL_Woodin44CrossNormImages.lean`：保存真实 AnchorWords 和 GhNormTree 的满映射像，任意下层真正完整枝映到上层真正完整枝；上层真实最左性反射到下层。无假设一般初等性。
- `UltimateL_Woodin44CrossNormCompiler.lean`：输入同一 ambient M 的实际旧最左枝锚及其真实 UB 范数向量，D 为实际 trace 满嵌入子模型，joined comparison code 来自选定源的真实比较。 `actual_cross_norm_compiler` 用原 `gh_native_norm_ranks` 和同样的实际编译词图构造 D 树及两边同列精确相等、严格序比较。 `actual_cross_norm_leftmost` 使用同列反演把任何真实 D 枝提升至 M 并还原真正旧枝，故 D 编译图中分配给 x 的词就是它真实的最左枝（精确 p[T]=原 B）。不需要额外引入一般完整尺度极限不等式。 `actual_cross_prefix_equality` 得真实 D 规范枝的有限前缀字面相等 iff 对应原 M 的规范枝前缀相等。只要选择实际原 MS source，就有精确的跨模型来源；不是只对任意同投影树声称这项性质。

## 任意高标签的真实原 N 充分比较（已严格）

- 增补 `UltimateL_Woodin44MSCandidateReturn.lean` 的 `actual_ms_candidate_prefix_original`：整个 countable L 词菜单的全部前缀关系（不仅直接后继）一次实际原 N 回传。
- `UltimateL_Woodin44MSConeDominance.lean`：`ms_cone_hybrid` 和 `ms_cone_minimum_le`。对一个实际候选词 t₀，若 x 的所有后继 active 候选在 y 上也 active，取 x,y 的实际完整最小解 f,g。仅在 t₀ 的后继锥内，取 f、g 对应坐标的最小，锥外保持 f。父取 f 时子不会变大；父取 g 时子必也在锥内、两端在 y active，故它的值仍不超过 g。实际 chart 的严格下降保持。构造的同一内部完整解合法，所以 x 根的真实全局最小≤y 根真实全局最小。无需锥良基。允许两边无限坏候选塔。
- `UltimateL_Woodin44MSNativeDominance.lean`：`ms_inactive_minimum_zero` 对任何未 active 编号（包括空候选和未分配编号）证明实际最小值是零。若该编号不出现在检查中，替换为零仍是实际完整解。 `actual_ms_native_dominance_table` 不假定候选表在 N，而是实际构造 N 中整张候选表及前缀表；原 N 纯 `NativeConeLe` 读取两张表，给出任意实际高最小值的充分顺序关系，双向给真相等。未分配编号也处理（无实际候选中的该编号则两边最小值为零）。
- `UltimateL_Woodin44MSNativePrefixEq.lean`：`actual_ms_native_prefix_equality` 给统一原 N 表：若两个原正实在 n 之前的原实数字一致、每个 i<n 原候选锥包含双向成立，则对应的原 M 真实规范左枝长度 n 整个节点字面相等。结合上一跨模型定理，这一下传到实际 D 归一化源的真实节点。这里不把高序数值或目标比较图 C 输入原 N；使用真实 MS 源、原实数、可数菜单表、真实完整检查及最小解。

**仍缺必要性与全商。** 双向候选锥包含是充分而非必要。候选图可能不同而父标签相同；真正决定它的是所有 active child 在对应 chart 中的最小父阈值（使实际 lift 严格超过 child 最小值的标签）。异 measure type 的要求可能互相支配，故普通无类型秩模拟或只读取有限 ready 层不能直接判定全部比较。无限下降要求可在每个有限部分满足，不代表有完整标签解。原 N 中这项较细等价可能有不可良序的实数多类；在独立证明其 D 可良序之前不能作为②-3 的 Q。若要得到更粗良好商，须进一步证明跨 chart 的最低阈值主导比较可按原 N 信息精确读取。

新增六模块及原表扩展全部固定 Lean 4.36.0、warningAsError=true 严格检查，标准三公理，不含 sorry 或额外数学公理。


## 文献复核与停点（纸面，不是新 Lean 证明）

1. **原实际 RK 图的拼合并没有现成的原模型回传引理。** `references@79c084f` 的 `UBScaleGhAdapter.gh_source_certificate`、`UBScaleSourcePool.measured_complement_inaccessible` 以 proper-class Woodins、真实 UB、可数完备测度池为源；所得 chart 是每一测度各自的序数商及相干投影的 lift，不是一个已给定的共同迭代策略。即使两个子测度有同一个向下投影，把它们作普通张量积通常也不能使两条父坐标相等。真正需要的是在公共纤维积上保持该投影的充分完备测度，还要让其产生的阈值比较统一可在 N 读出。生成一个兼容的过滤子并不等于获得满足完备性的极大过滤子。Goldberg 的 [On products of ultrafilters](https://arxiv.org/abs/2102.04677) 区分积与拼合，其交换/唯一性有额外条件；[The Rudin–Frolik order and the Ultrapower Axiom](https://arxiv.org/abs/1810.04288) 的比较结构又依赖 UA 等前提。没有找到能从这里的实际源前提出发、提供上述**两项**结论的可引用证明。仓库 `GHMartinBinaryAmalgam` 拼合的是连续策略的有限实数词道，不是这个 RK 图的测度。不能拿普通产品、UA、强紧致性或全 chart 的额外原模型编码作默认前提。

2. **真实的备选源，而非高 chart 的下降定理。** Schlutzenberg–Steel, [Stationary tower free homogeneously Suslin scales](https://arxiv.org/pdf/2406.02727)（2024），Corollary 1.6 假定四个递增 Woodin 且 E 有最高者的后继级 UB。Lemma 2.3 对应给出可数 coarse premouse、具 strong hull condensation 的 decent 迭代策略及其 HC 部分的低于第三个 Woodin 的 homogeneously Suslin 表示。其 Claims 8–11 通过共同 terminal inflation 比较真正局部词，并得到以该 HC 策略为参数的 Δ¹₂ 尺度关系。这是避免 stationary tower 的另一项环境尺度构造，不是从现有高 MS chart 直接读出 N 比较。若确实在 ambient 复现此构造，并额外证明 **整张 HC 策略的真实实数码（或能令该码由原 N 的实数集连续还原的一个固定归约）进入同一个原 N**，则在相同真实实数上读统一尺度关系可避免现有 ②-2 的高 chart 标签问题，甚至直接接原 N 的尺度→树接口。当前源码没有这一策略捕获证明；ambient 的 Hom/UB 只足以进入较大的 trace D，不保证在 N。四 Woodin 及相应 UB 树可在 ambient 源条件中研究，但这里未形式化新构造。尤其硬分支假定 N 无 E 正树时，该捕获命题正是需要排除困难情形的实质步骤，不能当作免费前提。原 Steel [The Derived Model Theorem](https://math.berkeley.edu/~steel/papers/dm.pdf) §4.3 的原树尺度论证也只取得 UB，未解决这个同源 N 的返回。

3. **停点。** 已验的候选图回传、最小标签、源归一化和充分比较不需要重做；真正尚缺的是任意（可含无限坏候选塔）高 chart 最低阈值的必要比较，或在选定实际源上构造符合 `ker(真实节点名字) ⊆ Q ⊆ ker(真实剖面)` 的原 N 关系（见 [RelativePrefixSandwich](Woodin44-RelativePrefixSandwich.zh.md)）。后者可不直接恢复秩值。此次文献复核没有找到弥补此缺口的现成定理，不增加假定此结论的包装引理，不声称 ②-2 或 Remark 4.4 已完成。
