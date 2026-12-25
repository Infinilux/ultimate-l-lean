# Woodin 注 4.4 ②-2：真实截面秩比较的结构化回传

范围：原模型 N 与同实数的外模型 D，原正集 E 不变。只处理选定普通源树的规范最左枝核心 K₀；实际 SectionHeight 的零秩定义（叶）及未定义（不在截面）严格区分。不使用目标树存在、Woodin 未验反射、额外尺度公理或待证的比较图 C∈N。

## 已通过 Lean 内核的结构端点

- `UltimateL_Woodin44RankSimulation.lean`：`rank_simulation_iff`、`section_height_compare_iff`。对于真正的秩函数，r(c)≤r(d) 当且仅当存在一个包含 (c,d) 的模拟关系。每个源直接子节点在目标直接子节点中有至少一个匹配者。不要求单射，不要求唯一匹配，不需要外部可数选择，也不需要跨任意有限延迟。完整性从秩上确界定义构造；可靠性从最小坏源秩产生更小坏源秩。缺失节点无秩，不能用零替代。
- `UltimateL_Woodin44NamedRankReturn.lean`：`true_rank_on_names`、`true_rank_image`、`named_rank_comparison_return`。对于 D 的真实截面 C，若名字到节点是满射（可重复），精确拉回每条直接父子边，则拉回关系的真秩与原秩一致。若名字集合及该边关系属于 N，原模型可由 ZF 良基秩递归实际得到自身的秩比较；满映射保持成员与真秩定义。不是把 C 或原秩数值当作 N 中已有对象。
- `UltimateL_Woodin44SectionNameDomain.lean`：`section_pair_name_domain_original`、`section_pair_name_graph`、`section_comparison_of_original_edges`。名字是 (n,x)，n∈ω 且 x∈E，在前 n 位与负实 y 一致。这个完整域无条件属于原 N，外模型中它与 K₀_y 的真实节点通过规范最左枝前缀对应成唯一满射。末端适配原 `GhActualLeftCore`、`SectionHeight`：只剩原模型中的真实**命名直接父子关系** S，便可构造精确截面比较。该 S 的每个真值必须与实际旧树的直接 Step 一致，不用知道旧序数标签值。

上述三模块在固定 Lean 4.36.0 和原依赖上以 warningAsError=true 严格检查。每个核验端点只依赖 propext、Classical.choice、Quot.sound；无 sorry 或新增数学公理。

## 精确剩余

对每个负 y，设 A_y 是现已证出的原名字域。需要 N 中一张全体有效名字的统一边关系（或统一带 y 的边图）：当 c,d 分别为名字 a,b 的 D 中真实规范最左枝节点，
`Rd_entry_d a b S ↔ Step_d ω d c`（方向 child→parent）。这一对象可用实际原源的有限前缀同一性来构造。原模型已有 E、实数和有限前缀并不自动决定 ordinal witness 前缀同一性。以上端点没有证明源的这一性质；②-2 尚未完成。

## 防止错误的无条件回传（纸面条件反例）

单有同实数与同一投影，不足以保证任意正常源树的左枝比较图属于 N。具体条件：

1. A⊆ℝ 在 D 而不在 N，并且 h[A] 在 D 有真实普通正树（不从同实数自动推出；实际全 UB 迹模型的源定理可在适用时供树）。
2. 有负 y、长度 n≥1 前缀 s=y↾n、原 N 中连续注入 h:ℝ→E∩[s] 且 h(r)(n)≠y(n)，另有 z∈E 延伸 y↾(n+1)。E 有实际正树。
3. 新源树 T 取如下真实完整支的所有有限前缀：标签前 n−1 个为0，在第 n−1 位写 tag0（由 h[A] 的证码得到）或 tag1（由 E 的旧证码得到），第 n 位之后保留对应证码。任何新源的完全支只能选择 tag0 或 tag1，然后其尾部属于相应原树（各有限尾前缀均在原树），故投影恰好仍是 E。
4. 在固定正实 x 上，规范最左枝前 n−1 个标签固定，第 n−1 个标签取 tag0 iff x∈h[A]。在负截面 K₀_y，tag0 的长度 n 节点是实际被正实最左枝保留的节点；它没有直接子节点，因为所有产生该节点的正实在第 n 位与 y 不同。z 的 tag1 节点有实际下一节点（z 延伸 y↾(n+1)），故真秩>0。所有取 tag1 的 h(r) 在 s 处与 z 为字面同一节点。因此固定比较 C(s,z,h(r),y) 当且仅当 r∉A。若这张比较图属于 N，则按原 N 中 h,z,s,y 分离可恢复 A，矛盾。

这项条件反例只限制任意源不变的回传论证。尚未证明满足源选择约束的特定原 UB 迹树也具有该问题；该源的额外塔不变性需要独立核验。上述具体 tag 树构造在本提交中是纸面论证，非完整 Lean 定理。不能用它断言②-2 对已有特定源不可能。

## 有限边界中真正回到 N 的比较片段（后续严格接线）

`UltimateL_Woodin44SectionRankSlices.lean`:
- `section_height_zero_of_empty_next`: 在实际 K₀_y 中，若长度 n+1 的数字圆柱内无 E 实数，则当前层所有节点都是真正的叶，真秩为0；无需知道任何序数标签。所有节点确实来自正实的规范最左枝，因此不允许凭空补一个子节点。
- `section_no_next_read_original`: 这个无正实的条件是原 N 内 Δ₀ 公式，与 D 的读法完全一致。
- `rank_tag_slice_recovers_set`: 严格核验了上节纸面条件反例的真秩回读末端。实际 tag0 叶、tag1 有子，且一个 D 的实际名字图按外部 A 选择这两个节点；若固定正面秩比较的原 N 实数截面存在，则原 N 的分离给出 A₀，其满映射像恰是 A。不是对实际源选择已构造出全部 tag 树。另参分支 eb2b16e 的 `gh_original_trace_source_escape`，可用真实联合 UB scale 比较码在 hard 情形提供外部新实数集，而非凭空假设新增 P(ℝ)。

`UltimateL_Woodin44SectionFiniteHeight.lean`:
- `section_finite_remainder` / `section_finite_remainder_step`: n≤m 在模型自身 ω 内时，构造模型内的真自然 d，满足 n+d=m；推进一个自然数长度后的新剩余 e 恰有 d=e+1。
- `finite_section_rank_upper`: 若真实截面的每个节点长度≤m，则原实际真秩 r(a)≤d（n+d=m, |a|=n）。内部分离出坏秩，取最小坏秩，由真秩上确界产生更小坏秩；没有把内部 ω 当作外部标准 Nat。
- `finite_section_rank_lower`: 若同一实际枝 b 的所有长度≤m 的前缀都属于该截面，则其长度 n 的实际节点 r(a)≥d。对最小坏秩取该枝的实际下一前缀，预算恰降一个后继，推出更小坏秩。

故在可见的有限拓扑边界（所有正实不能延伸到 m+1，而某一正实 x′ 确实匹配到 m），后者的实际规范左枝前缀秩为 m−n，任意同前缀的另一个有效名字秩不超过它。这部分比较只用原实数与 E 的有限圆柱。将上界与下界接到实际 `SectionHeight` 和原 N 分离由并行接线模块完成。若 y 在 E 的拓扑闭包中，不存在这种有限 m，这项本身并不关闭全部比较图；特殊源的一般回传仍是②-2缺口。

上述新增内核严格编译、标准三公理审计，无 sorry。

## 单个实际节点的局部锥（后续严格）

`UltimateL_Woodin44FiniteConeRanks.lean`：
1. `actual_child_closed_height_restriction`：若选定部分截面包含其所有真实直接后继，则实际 Wr 图的限制仍是该部分的真 Wr，而不是别的任意高度。通过真实函数限制与每个节点秩的上确界公式。
2. `finite_section_rank_upper_cone`：有限深度条件只需适用于实际节点 a 的伸展锥 a⊆b，并不要求同一负截面的其它分支有有限高度。界仍是原秩 α≤m−n，真实内部自然数。
3. `unbounded_section_cone_rank`：若每个内部自然 m≥n 的锥中均有一支真实正枝匹配到 m（b 可依赖 m），则原节点的真实截面秩≥实际 ω。用此前有限下界与内部 ω 的自然加法闭包，而非误造一支无限负枝。

三条严格编译，标准 Lean 三公理审计。这样，固定实际节点的全部有限数字支持词可作为真正的实数码；对任何负 y，若它最终离开该码，则按局部有限上/下界得到精确有限高度，否则只得到高度≥ω。把这个支持码返回 N 的工作由并行原模型代码接线完成；不能把单个或可数多个固定支持码的回传当成所有名字的统一比较已构造。
