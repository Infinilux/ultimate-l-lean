# Woodin 4.4 ②-2：实际标记源的严格反例端点

这是对“同实数、同一投影、普通源树，足以令真实左支比较属于原 N”这一**源无关推论**的条件障碍。尚不能断言当前①选定的 UB-scale 压缩归一化源也具有这个障碍。证明的是有限标记树本身，不是任意虚构 rank 图。

## 实际源树的完整性与唯一标记读

使用已验 eb2b16e 源中的 `UltimateL_Woodin44FixedTagNode.lean` 和 `UltimateL_Woodin44FixedTagTower.lean`（真实普通树节点定义、两源及同字母表在实际塔中固定时的有界定义固定性）。

- `UltimateL_Woodin44FixedTagBranches.lean`: `tagged_branch_decoded_word` 从完整新配对词解出一条完整旧配对词：原数字取第 i 位，旧序数见证取真实内部时钟 c(i) 的位置。 `tagged_branch_sound` 对每个内部自然 k，通过时钟找一个足够长的真实新前缀，旧词长 k 的前缀必须属于相应旧树；标记位相同禁止两通道混换。旧完整支是同一条实际函数，不在各有限长度各自选择见证。
- `UltimateL_Woodin44FixedTagClock.lean`: `actual_tag_clock` 无条件在模型自身 ω 内构造时钟 i↦(b+1)+i，其中 b 为标记位；覆盖所有严格大于 b 的尾坐标，尾上单射且每个内部有限 k 有足够大的窗口；无外部标准自然数假设。
- `UltimateL_Woodin44FixedTagBuild.lean`: `actual_tagged_branch_from_lane` 从真正旧完整枝构造单一完整新枝； `actual_tagged_projection` 得新树 T 的精确投影 p[T]=p[H]∪p[E]。若 p[H]⊆p[E]，原投影保持 E。 `actual_tagged_branch_padding` 所有真实新枝都被迫在标记前选择 pad； `actual_tagged_leftmost_mark` 在 z<o 的情况下，真正的 GhChartLeftmost 选择 z 当且仅当 x∈p[H]。不是“某个可选枝可取 z”而是真正规范枝。

## 精确原截面秩比较

`UltimateL_Woodin44FixedTagRankSplit.lean`:
- `same_tag_prefix`: 两条真正左枝在固定数字前缀 s 上取同一标记，其整个标记前缀节点字面相等。
- `first_tag_actual_leaf`: 若第一通道没有任何正实延伸 y 的下一长度 m，真实第一标记节点在实际负截面的直接子节点不可能存在；任意假想子节点必须由另一条**真实规范最左枝**支撑，而其标记等于第一标记，故该支撑正实属于 p[H]，违反缺失圆柱事实。
- `actual_tagged_section_rank_split`: 令标记位 b，n=b+1，m=n+1；原负实 y，原正参考实 x' 匹配 y 的前 m 位。第一通道 p[H] 没有匹配 m 的正实。对任何匹配 n 的正实 x，令 a'、a 是真实左枝前 n 位，β、α 是原真实 SectionHeight 的秩。严格得到 **β≤α iff x∉p[H]**。构造参考支第 m 位真实前缀（在原 core 且在负截面）作为实际下一节点；故 β>0。第一通道节点秩0；第二通道节点与参考 a' 字面相等。这里没有假设 tag0/tag1 的秩数值。
- `tagged_comparison_native_slice_recovers`: 真正原模型 N 中函数 h: R→R，外层实数集 A⊆R，满足所有 h(r) 是正实、匹配 y 的 n 位，且 h(r)∈p[H] iff r∈A。固定参考与前缀的原 N 比较截面 U 如存在，则构造实际 A₀∈N，满映射像就是 A。证明自动取 h(r) 的真正规范左枝及其实际负截面节点、真秩，不把节点名、秩图或比较回传当作对象输入。U 是假想统一原比较 C 的一个原生截面，读法精确适用于所有有效名字。

故若 A∈D﹨N、真实 H 表示 h[A]、E 表示原 E，且上述有限圆柱与 h 条件满足，则此真实普通源树的比较图不可能整体属于 N。A 的具体候选可用 `gh_original_trace_source_escape` 给出的 hard 情形外部联合 UB-scale 比较码。还须真实 H 源及原 h 的几何条件（本模块未从任意 hard E 推出这种连续注入）。塔固定性为已证的条件推论：输入两棵树与字母表满足原 fixed-tree 约束，实际标记构造也满足；不是宣称任何 D 普通树自然是指定 UB 树。

**源资格限制。** 当前①实际源来自经过特定逐列归一化的 UB-scale，而非任意同投影普通树。上述端点直接覆盖具体 tagged 普通源与其实际 core；若要反驳这条更狭窄的源选择，须证明 tagged 源（或同标记的等效源）在实际 trace/scale 归一化接口中合法，且标记与真实截面比较结果保留。这项不能靠“所有尺度自动具有最左范数”或“同一投影”推出；并行源工作区分这一缺口。也不意味着不存在可使比较返回 N 的良好源。应优先寻找额外真实的源结构、而非尝试从同实数自动回传任意源的比较。

四个新增模块全部在固定 Lean 4.36.0 与原依赖中以 warningAsError=true 严格核验；各端点标准 propext、Classical.choice、Quot.sound（个别不需全部），无 sorry、无新增数学公理。
