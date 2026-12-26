# 注 4.4 第 ③ 项 · 同实数模型间的 ∞-Borel 传递

本增量以 `ultimate-l-lean-all-20261224.zip` 内的 `references/` 为基线。解压到该分支根目录即可。若入口文件另有本地修改，请合并三个注册文件的差异。包内只有 21 个新模块、三个注册文件、本说明及本次检查记录。第 ④ 项不在本次改动范围内。

## 已证与未证

在 [局部 AD⁺ 入口](../src/References/Woodin/UltimateL_WoodinGHLocalADPlus.lean) 中，定理使用原有 `GhTraced`，量化可数 ZFC 模型、真类多个 Woodin、实际 trace 和单个 UB 种子 A。没有要求外部良基或标准 ω。

| 定理 | 已证结论 | 仍需输入 |
|---|---|---|
| `gh_projection_boolean_diagram` | 普通序数树投影有逐点等价的良基布尔图 | ZF 中的普通投影树 |
| `gh_local_infinity_borel_of_suslin` | 小模型中的 B 有单一序数子集码，固定公式在 L(P,x) 判读 | 同实数内外模型、外层 AD、外层对 B 的精确投影 |
| `gh_trace_local_infinity_borel` | 同一个 Woodin 截断可对所有 B 使用。每个 B 可独立给出自己的数据 | 该 B 的逐坐标 UB 标度，或产生最左比较行的树 |
| `gh_traced_infinity_borel` | 实际 L(A,ℝ) 中所有实数集有 ∞-Borel 码 | `GhTracedScaleSource` |
| `gh_ordinal_scs_games_iff_rank_test` | 外层 SCS 序数博弈决定性等价于有界反例树秩条件 | ZF、实数空间及 Θ |
| `gh_traced_local_ad_plus` | 局部 AD、DC、∞-Borel 和序数决定性四个分量 | `GhTracedScaleSource` 及 `GhTracedRankSource` |

最后两项来源仍须证明。第 ③ 项尚未无条件完成，也未推出第 ④ 项的 SCS 见证或注 4.4 的完整选择结论。

## 证明思路

1. **从投影到布尔图。** 在 [Height](../src/References/Woodin/UltimateL_WoodinGHInfinitaryHeight.lean) 和 [Tree](../src/References/Woodin/UltimateL_WoodinGHInfinitaryTree.lean) 中，选取有限词空间的序数上界 ρ，令 Λ 为 ρ 的 Hartogs 数。节点 s 在层 i 存活，当且仅当 s 属于截面且每个 j∈i 都有立即延伸 t 在 j 存活。分支上的节点在每层存活。若无分支，截面树有满射秩且秩长小于 Λ，取违反秩界的最小秩即得矛盾。两类布尔节点实现这条递推，叶端由有限前缀检测不相容。根在 Λ 层的真值恰好是投影。
2. **剪枝、编号和压缩。** [Compression](../src/References/Woodin/UltimateL_WoodinGHInfinitaryCompression.lean) 先在小模型选取依赖于 B 的 δ<Θ。沿用原有剪枝定理。若根以下分支均小，将整张图重编号。否则取良基意义下极小的大分支节点，同时给它的前 δ 个子图命名。首次命中给出满射至 δ 的预良序。长度上界排除一个 Wadge 归约方向，AD 给出反向连续归约，两张有限前缀表即可读取比较。
3. **回到小模型。** 编码引理把整套节点、边、标签与索引表带回小模型。[Pure](../src/References/Woodin/UltimateL_WoodinGHInfinitaryPure.lean) 将它们与模式、前缀表打包为一个有界序数子集 P，并证明 `GhPureBooleanHit` 只用 P 和输入 x 即能在实际 L(P,x) 给出正确真值。δ<Θ 界定图的地址空间。最终打包的 P 只声明包含于某个序数 τ。
4. **接入实际模型。** [Trace](../src/References/Woodin/UltimateL_WoodinGHInfinitaryTrace.lean) 先构造 L(A,ℝ) 到 L(Γ,ℝ) 的同实数嵌入。只对所考察的 B 使用原有逐坐标标度合码定理。在小模型取相对补集后，再到大模型构造第二棵树。树留在大模型，∞-Borel 码在小模型。序数博弈策略沿用仓库原有的下降定理。
5. **策略与反例树。** [OrdinalGameRank](../src/References/Woodin/UltimateL_WoodinGHOrdinalGameRank.lean) 将反方的树限制在符合给定策略的历史上。无反例等价于限制树有下降秩。用两个字母表的共同基数界及部分实数编码，把秩长压在 Θ 以下。这一步不使用 Θ 的正则性。存在某方及策略使限制树有这样的秩仍是待证结论。

## 继续工作的两个目标

- **标度。** 见 [Sources](../src/References/Woodin/UltimateL_WoodinGHInfinitarySources.lean) 中 `GhLocalScaleSource`。在给定的稳定 Woodin 截断 δ，只需处理属于目标 L(A,ℝ) 的 UB 实数集 B。可直接构造逐坐标 UB 标度，也可为 B 选择一棵投影树，逐行证明最左比较集满足 `GhTreeUBAt`。仅有旧实数上最左分支的绝对性还不够。
- **序数博弈。** 在实际 L(Γ,ℝ) 中证明 `GhOrdinalRankTest`。对每个指定游戏选一方及策略，使其失败集合的投影树限制到遵守策略的历史后有严格下降秩。等价定理允许直接从 `GhOrdinalSCSGames` 入手。

## 复验

Lean 4.36.0，YesMetaZFC 固定版本 `fdf328e5e071457225cbe981b98f7091b7e341b5`。本次按导入依赖顺序直接运行 Lean，每个模块使用 `-j2 -DwarningAsError=true`，复用已编译的未变依赖。检查了 ExternalProofs、CheckExternal 和注册布局。未执行完整的 Lake CI。关键定理的类型及公理输出见 `verification/GH_ITEM3.log`。显式前提不会出现在公理列表里。

在已配置依赖的 references 根目录可按仓库方式复验。

```sh
python3 scripts/check_layout.py
lake --wfail build ExternalProofs
lake env lean -DwarningAsError=true CheckExternal.lean
```
