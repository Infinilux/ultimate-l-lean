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
