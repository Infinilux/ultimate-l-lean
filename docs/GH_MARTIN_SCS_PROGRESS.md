# 从 Martin 齐次化到固定测试的序数名字

按原任务编号，第 2、3 项已完成。第 4 项的局部 AD⁺ 和第 5 项的实际反射仍在证明中。以下以 `1053760` 为基线，补上同一序数的全部名字同时失败的归约。总目标仍是原文 §§3.8–3.9 需要的 `Derives ultimateZFC (negative traceSentence)`。

## 目前最窄的一个入口

见 [GHUnionOrdinalFiber](../src/References/Woodin/UltimateL_WoodinGHUnionOrdinalFiber.lean)。令 N 是 trace 来源的实际 UB 模型 L(A,ℝ)，H 是 N 的 HOD，δ 是 N 内 SCS 载体之并的序数高度。SCS 表示一个实数集及其在 ℝ 中的补集各有一棵普通 Suslin 树。下文的可数性、ω₁ 和树都在指定模型内解释。

若原分离有反例，[gh_union_many_origin](../src/References/Woodin/UltimateL_WoodinGHUnionManyOrigin.lean) 给出同一个 N、同一对配对指标 f,g 以及在 H 中可数的例外集 D。每个 H 实数 y 若不在 D，都带有原始 `GhIndexedGap`。这同时给出 y 的正见证和对全部已表示解码器的排除。

1. **定位同一个序数。** `gh_union_omitted_name_fiber` 取 H 中可数序数秩函数在 D 上漏掉的一个 i。只用含实际坍缩同构的 `GhOrdName`。恒等映射上的编码引理给出至少一个真名，避免把格式错误时回落到零的码算作见证。每个在 H 中真正命名 i 的实数 y 都在 D 外，故都给出 `GhIndexedGap … y f g`。通过配对指标唯一性，H 中的指标映入 N 后恰为 f,g。
2. **用这个 i 作共同上界。** `gh_union_failed_fiber_bound` 给出对每个 N 内的实数集种子模型 S=L(C,ℝ)，

   $$\Theta^S\leq\delta\quad\Longrightarrow\quad \omega_1^{\mathrm{HOD}^S}\leq i<\omega_1^H.$$

   右侧严格不等式来自第一步。若某个小种子的 HOD 认为 i 可数，就在其中编码 i。沿[已证的 HOD 包含](../src/References/Woodin/UltimateL_WoodinGHUnionSeedHOD.lean)同时上传名字和坍缩同构，得到 H 中命名同一 i 的 y。它在 S 中 OD。由[种子判据](../src/References/Woodin/UltimateL_WoodinGHUnionSeedCut.lean)，S 的实数集在 N 中均为 SCS，与[该名字的实际缺口](../src/References/Woodin/UltimateL_WoodinGHUnionSeedSample.lean)矛盾。这一步没有假定任何跨模型初等嵌入。
3. **剩下的局部命题。** `gh_union_separation_of_ordinal_basis` 仍有一个显式前提 `basis`。在上述实际 trace 范围内，对每个满足共同上界的 H 可数序数 i，若其每个 H 真名各有通过原测试的图，就为其中**一个**真名 y 找到 E，使

   ```lean
   GhFixedGoal y.val p.val q.val E R ∧ GhTwoSuslin Z w R E
   ```

   这里 p、q 是 H 中的配对指标。由 Martin 定理，E 有表示，于是与这个 y 自己的 `miss` 矛盾。可以在取见证前选择名字，选定后不能用另一个名字的图。这个归约没有证明 `GhUnionOrdinalBasis`。

**下一步的两个选择。** 可以排除满足共同上界的 i，已有[共尾性接线](../src/References/Woodin/UltimateL_WoodinGHUnionCountReduction.lean)。也可以保留上界，在上述一组名字中直接取得成功图。若走后者，一棵字母表严格小于 δ 的正树也足以排除失败，见 [gh_union_success_requires_long_tree](../src/References/Woodin/UltimateL_WoodinGHUnionTreeCut.lean)。单有一棵小于 Θ 的树尚不够，实际缺口下 δ 严格小于 Θ。即使 N 与 S 有相同实数，也不能据此推断两个 HOD 有相同的可数序数。

## 第 2、3 项怎样接通

最终入口是 [gh_martin_two_suslin](../src/References/Woodin/UltimateL_WoodinGHMartinTwoSuslin.lean)。同一 ZF 模型内给定 `Baire_d`、`AD_d`、`Dc_d`、`Theta` 和 `GhTwoSuslin Z w R A`，结论是 `GhPresented Z w R θ A ∧ GhRawHom Z w θ A`。两侧原树的字母表可任意大。相对模型的入口是同文件的 `gh_martin_relative_scs`。

* **实际节点。** 分别压缩正反原树，固定同一份历史编号、好码集合、坏码树及比分。用[实际比分极限](../src/References/Woodin/UltimateL_WoodinGHMartinScoreScale.lean)和[实际节点](../src/References/Woodin/UltimateL_WoodinGHMartinActualBallots.lean)统一比较规则。在有好延拓的长度 n 节点上，令 X 大当且仅当 X 是比分词空间的子集，且 II 赢得相应比较游戏。
* **两次联合对局。** [决断与交的方程](../src/References/Woodin/UltimateL_WoodinGHMartinBallotLoops.lean)中，记合并为 W。若两侧都被 I 否决，解 y = W(f(y),g(y))。若两次 II 获胜但交被否决，解 z = W(f(y),y) 及 y = W(g(z),h(z))。第二式的两个应答读同一 z。I 的一步延迟与合并通道共同给出内部定点，再按好码比分和坏码分支分别比较，得到[真超滤子](../src/References/Woodin/UltimateL_WoodinGHMartinBallotMeasure.lean)。此处只合并两次应答。
* **投影。** 对 n≤m 和短词集 X，长词集为所有限制到 n 后属于 X 的词。把短策略嵌入长历史，对嵌入范围外的位复制输入。由[实际正长度投影](../src/References/Woodin/UltimateL_WoodinGHMartinPositiveProjection.lean)得到双向大集判据。[空词行](../src/References/Woodin/UltimateL_WoodinGHMartinZeroRow.lean)单独取主超滤。
* **联合与逐行完备性。** [实际塔](../src/References/Woodin/UltimateL_WoodinGHMartinLiveTower.lean)按行的唯一性组成内部函数。沿真分支，联合完备性给出同时命中各行测试的贯穿分支。要检验第 n 行的第 j 个测试，把它拉回到 n+j 行，未指定行用全集。取贯穿分支在 n 的限制，利用限制唯一性得到每个测试的同一见证。见[逐行可数完备](../src/References/Woodin/UltimateL_WoodinGHMartinRowComplete.lean)。这里的加法、序列和测试都属于模型。
* **回到原集合。** [组装](../src/References/Woodin/UltimateL_WoodinGHMartinRawAssembly.lean)利用同前缀时的行一致性收集整张表，无好延拓的节点另配主超滤。经比分树、常值函数编码的连续拉回和规范化得到原集合的表示。早期 `gh_martin_live_tower` 显式要求节点与投影，最终入口已消去这两项输入。

## 第 4 项还缺哪些构造

分清共同的 AD 模型 D=L(Γ,ℝ) 与目标 N=L(A,ℝ)。[联合比较码](../src/References/Woodin/UltimateL_WoodinGHTraceScaleJoin.lean)可以在有逐坐标 UB 标度时把目标集合放进 D 的树表示。对补集再做一次也只在 D 中取得树。

| 待证内容 | 已证到哪里 | 下一步的验收条件 |
|---|---|---|
| UB 标度来源 | [gh_individuallyUBScale_of_source_tree_production](../src/References/Woodin/UltimateL_WoodinGHUBLeftScaleSource.lean) 已完成截断与拼装 | 对实际 UB 集和所需 Woodin 截断，构造一棵投影到该集合的树。对同一棵树的每条最左分支比较行，给出截断下的 `GhTreeUBAt`。 |
| 序数决定性 | [正反拉回树](../src/References/Woodin/UltimateL_WoodinGHOrdinalTwoSmallTrees.lean)、[小幂集上的 DC](../src/References/Woodin/UltimateL_WoodinGHOrdinalGameDC.lean) 及[策略下传](../src/References/Woodin/UltimateL_WoodinGHOrdinalGamePullback.lean)已有证明 | 在 D 中证明 `GhOrdinalSCSGames`，为相应的非空序数走法游戏给出实际赢家与策略。两棵树覆盖所有对局并未选出策略。 |
| ∞-Borel 码下传 | 已有[序数树读码](../src/References/Woodin/UltimateL_WoodinGHPureTreeCode.lean)、[统一大小界](../src/References/Woodin/UltimateL_WoodinGHPresentedLengthBound.lean)、[剪枝](../src/References/Woodin/UltimateL_WoodinGHInfinitaryBooleanPrune.lean)及[大分支归约](../src/References/Woodin/UltimateL_WoodinGHInfinitaryWadgePull.lean) | 把起始表示接入同一布尔语义。处理首个大分支前的子图和没有大分支的全图，在 N 内重建有界码并逐实数验证。 |

## 第 5 项的两种反射目标

* **载体接口。** [GhSCSCarrierReflection](../src/References/Woodin/UltimateL_WoodinGHSCSCarrierSeparation.lean) 对参数 R,x,f,g 的自由闭合有界矩阵，要求把存在见证 H 放在传递载体 T 中，名字满射 F 和名字关系 P 双向精确表示成员关系。按实际配对编码得到边集 B，B 和 R∖B 都要有普通树。允许重名。把成功图 E 及其相对补集放入同一 H，再取同一载体的文字列。整个过程不把旧图加入反射参数，也不要求 F 本身为 SCS。已有的[实名传递壳](../src/References/Woodin/UltimateL_WoodinGHSteelTrangRealHull.lean)缺少新边集的双树性质。
* **固定测试。** [旧模型判据](../src/References/Woodin/UltimateL_WoodinGHUnionOldThreshold.lean)令 η、γ、α 分别是旧 SCS 模型、首个遗漏度生成的模型、实际主种子模型的 Θ。在实际缺口下 δ≤η≤γ≤α 且 δ<γ，η 只能取 δ 或 γ。旧模型有成功见证恰当且仅当 δ<η 且 γ=α。即使得到旧模型见证，还要给一个成功见证的双树。不能把旧模型里任意实数集直接当作 SCS。详见[旧模型](GH_OLD_THETA_HANDOFF.md)、[主种子局部化](GH_PRINCIPAL_LOCALIZATION.md)和[共同上界](GH_COUNTABLE_CAPTURE.md)。

上述途径是可选的充分条件。局部 AD⁺ 的证明和一般载体反射无需同时作为序数名字归约的附加输入。直接下降路线的真值、移动编码及有限探针障碍保留在[原交接记录](GH_MARKED_TRACE_HANDOFF.md)中。有限数位一致，即使代表是完整实数，也不能保证原量词子指令为真。
