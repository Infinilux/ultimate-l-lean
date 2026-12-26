# 辅助序数比较图 J（4‑1‑1①）

固定主证书 H（以及固定算术读法）后，对每个实数代码 p 用相同实数公式读出该 lane 的未加标签图。若它满足真实传递坍塌的纯实数测试，全部序数名字都可入表。节点是实数对 (p,a)，值是 a 的实际坍塌序数。不按 J 的复杂度重新挑选 H。

- [实际构造](../src/References/Woodin/UltimateL_WoodinGHNormRankDiagram.lean)：每个节点解码唯一；同一 lane 内向下覆盖全部序数前驱；内部收集和取序数界给出一张统一函数图。无需为实数族选择坍塌，也不把任何两个不同 lane 的原始名字视作同一对象。
- [递归正确性](../src/References/Woodin/UltimateL_WoodinGHNormRankComparison.lean)：J(c,d) 当且仅当 d 有一个同 lane 的序数前驱 e，且 J(e,c) 不成立。比较在所有有效节点间工作。通过递归的 J 读到的严格比较必等于两个实际序数的成员关系。
- [实数核验](../src/References/Woodin/UltimateL_WoodinGHNormRankCheck.lean)：固定模板只量化实数；输入主读法与辅助读法分开。读出 β、t 时比较的是各自实际序数，两个方向都不严格更小恰对应相等（用序数三歧）。为 J 留出的 lane 不参与主 H 的度最小化。

[实际三层接入](../src/References/Woodin/UltimateL_WoodinGHNormConcreteRank.lean) 从 H 与算术表构造同一 Q 和外层证书，核验器在真实打包读法下严格等价于 J 的递归；对任意合法有符号候选，实际主 lane 足以比较其命名序数，不需要候选的无关位全部清空。

该成果提供实际 J、核验以及跨候选名的比较，并不单独证明两道全局最小性已接回最终合法证书。
