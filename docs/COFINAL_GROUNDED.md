# 可数塔的测度表示与基模型恢复

[扩张与基模型](../src/Integration/UltimateL_CofinalGrounded.lean) · [可数塔与最后推论](../src/Integration/UltimateL_CofinalSteel.lean) · [公理检查](../CheckExternal.lean)

## 可数塔的反向包含

[`countableTowerSteel`](../src/Integration/UltimateL_WeakTowerSteel.lean) 直接证明 [`CountableTowerSteel`](../src/Integration/UltimateL_OriginalTowerSealing.lean) 的原定义。每个外部可数的 ZFC 基模型、每个可数塔窗口和每种指定的呈现都在量词范围内。内部 ω 可以非标准。`towerSteelTests` 用已有的全塔证明补上另一项。`theorem34_both_sc` 由此在任意 ZFC 基模型、原超紧基数及真类 Woodin 基数假设下得到两种塔的 `ForcedSealing`。这里使用仓库第 3.4 节的模型语义和力迫接口。

### 从树到测度

1. [`generic_source_of_treeBaire`](../src/Integration/UltimateL_WoodinMeasured.lean) 先选高于完备度的 Woodin 基数，再对相应坍缩取互补树，最后选容纳整套参数的更高不可达秩层。经 YesMetaZFC 的秩层反射、闭包和吸收，`woodin_measured_pair` 给正负两棵树一个共同的内部可数测度池。
2. [`weak_of_pool`](../src/Support/MeasuredTrees/UltimateL_RQRunCodes.lean) 让第二个实数的第 $n$ 位记录第 $n+1$ 行测度的编号。第零行由空词确定。`run_prefix_unique` 给出前缀决定性，`run_closed` 保证所有合法前缀组成的分支仍可解码。于是 `woodin_weak_homogeneous` 对任意数位配对和指定完备度给出 $A$ 的弱齐次表示。
3. [`HomogeneousOnTree.extend`](../src/Support/MeasuredTrees/UltimateL_RQTreeRetraction.lean) 把非空关系上的合法图延拓到全词空间。第一次离开活前缀时固定一条延续分支。必须保留原来的闭树限制，才能在延拓后精确恢复原关系。空集另由空开集的 Baire 证书处理。

### 不要求基模型外部良基

[`small_woodin`](../src/Integration/UltimateL_WoodinPreservation.lean) 在选择临界点前，将原集合谓词及其在 $V_{\delta}$ 上的内部满足关系编码为同一谓词。用 ω 标记原集合。公式行的标签都是 Kuratowski 有序对，不可能与传递集 ω 混淆。

[五个固定公式](../src/Integration/UltimateL_InternalPredicates.lean) 传递赋值更新、关系、相等、或非及存在量词的语义。[`Clauses.correct`](../src/Integration/UltimateL_InternalRows.lean) 对程序内部行号作最小反例归纳。[`Table.embedding` 与 `Table.decode`](../src/Integration/UltimateL_InternalTruthLift.lean) 给出全部内部码上的 `Spred_emb_d`，并在每个要求的秩窗口恢复谓词一致性。只用到目标内的赋值和单坐标更新。临界点对 ω 和各变量编号的固定性足够，行标签可以随嵌入移动。

### 如何拉回投影

先选测试界，再取足够完备的齐次关系。测度系统经 `recover_system` 拉回。有限词的集合在内部可数，故闭树可用特征实数编码。[`pull_closed_projection`](../src/Support/MeasuredTrees/UltimateL_RQProjectionPull.lean) 用实数空间的满性拉回闭树和投影。见证关系可以随测试界改变，投影原像由单射性唯一确定。

[`restrict_measured_tree`](../src/Support/MeasuredTrees/UltimateL_RQClosedRestriction.lean) 先限制到原树的分支。[`treeBaire_of_closed_projections`](../src/Support/MeasuredTrees/UltimateL_RQRealProjection.lean) 对限制后的测度树做实投影和秩补树构造，在塔中得到 `TreeBaire`。这里没有假设任意 UB 集合在投影下封闭。

## 第 3.7 节的匹配

[实投影的传递](../src/Integration/UltimateL_MatchedProjection.lean) · [UB 集合族的比较](../src/Integration/UltimateL_WeakGammaMatch.lean) · [与原条件的等价性](../src/Integration/UltimateL_RealSideInference.lean) · [可见的坍缩](../src/Integration/UltimateL_VisibleCollapse.lean)

### 给定实数比较图就能比较 UB 集合族

固定可数塔扩张 $A$、Lévy 坍缩扩张 $B$ 和到共同 ZF 模型的满像嵌入 $e,f$。`RealCollapseSide.collections` 在同一张图上由实数空间相等推出 $e(Γ_A)=f(Γ_B)$。不需要 `GroundedMatchInputs.tower` 和 `GroundedMatchInputs.collapse` 的强齐次表示输入。

1. 先在接收侧选测试集合 $V$。用其基数对应的旧序数和两种力迫的大小确定下界。`generic_woodins` 在任意集合力迫扩张中保留真类 Woodin 基数。对非空 UB 集合，在来源侧选择足够完备的弱齐次表示。空集直接给出开集证书。
2. 把齐次关系延拓到全词空间，单独保留闭树限制。用基模型测度恢复和已核对的序列搬运延拓后的表示。有限词空间可数，用特征实数传递闭树。投影的实数见证限定在已匹配的实数空间内，共同外模型可以有更多实数。
3. `transfer_weak_at` 逐个处理测试集合。接收侧的投影由满像嵌入的单射性唯一确定，表示本身可随测试集合变化。`treeBaire_of_closed_projections` 恢复 UB 性，再交换两侧。

### 原匹配条件的精确归约

- `match_iff_realSide` 对任意可数基模型成立。反向核对原条件时，`FullMap.ext_of_ordinals` 将旧序数上的一致性提升为所有旧集合上的一致性。在包含待比较对象的传递集上固定一张序数枚举图。两张像图在共同模型内定义分歧集，内部基础公理排除最小分歧。无需假定外部良基。
- `match_iff_alignedCuts` 将 `Match` 等价地改写为存在一个 Lévy 泛型，双方能读取对方的所有有界泛型片段，且有在旧序数上对齐的共同外模型。`FilterComparison.theorem37` 仍需这一存在性和 Woodin 4.9(2) 的对象推导。`FilterComparison.cor38_and_cor39` 还使用 `WoodinChoice`，其中不可证性结论保留一致性前提。
- 外部良基时，`sameUB_iff_sharedCuts` 对每一个固定的坍缩泛型成立。此时已有 `common_outer` 构造共同外模型。`matchingUB_iff_sharedCuts` 是对所有窗口的存在量化版本。

### 已构造的泛型与剩余问题

`Levy.visible_collapse` 从高度零出发。每一步在塔中为旧的有界坍缩扩张取真正的尾段泛型，沿不交坐标拼成更高的可见阶段。共尾链的并是原 Lévy 力迫的泛型 $H$。塔能读取 $H$ 的所有有界片段，故对每个基模型集合 $X$，坍缩扩张中的每条内部 $ω → X$ 序列都能在塔中按同一张图读取。

反向需要控制延长步骤。`Levy.LocalCapture` 要求给定一个可见阶段和一个塔实数，可延长到仍可见的阶段，使该实数属于此阶段扩张在塔中的像。`Visible.contains_iff_named` 给出它与阶段名字的对应。`LocalCapture.mutual_reads` 先把高度升到指定界以上，再用局部捕获，得到同一个泛型的双向读取。`LocalCapture.sameUB` 在外部良基情形接回原结论。

局部捕获仍未证明。现有 `tower_cut_real_quotient` 可以把旧滤子和给定实数纳入小塔截段，下一步要把相应的小商力迫吸收到普通 Lévy 尾段中，同时保留旧滤子的字面限制。对任意可数基模型，还需为最终选出的泛型构造对齐的共同外模型。单独知道每个阶段在塔中可见，不能推出外部选定的整条链在塔中成集。

## 另一条较强的表示路线

原来的 `steel_inclusion_of_cofinal` 和 `GroundedMatchInputs.countableTowerSteel` 保留。它们处理从共尾表示出发的情形。独立的 `countableTowerSteel` 不依赖 `GroundedMatchInputs`，也不解决两个扩张之间的实数匹配问题。

## 两个扩张共有的数学问题

固定一个外部可数的基模型、任意集合力迫扩张及其核对映射 $e$。令 $R$ 是扩张的 Baire 空间。`grounded_sound_iff_measurable_homogeneity` 在基模型满足 `Wd_proper_d` 时证明以下两项等价。

1. 对每个基模型序数 $b$，都有 `CofinalGrounded e w b R` 和扩张中的 `Sound`。
2. 对每个 $A\subseteq R$，若 `TreeBaire` 成立，则对扩张中每个可测基数 $\kappa$，都有 [`Word.Homogeneous`](../src/Support/MeasuredTrees/UltimateL_RQWordSystem.lean)。

第 2 项要求构造扩张内的一个集合 $P$ 和一张图 $s\mapsto\mu_s$。每个长度为 $n$ 的有限词对应 $P^n$ 上的 $\kappa$ 完备超滤。沿每个实数 $x$ 的各层要相容，且

$$
x\in A\quad\longleftrightarrow\quad
(\mu_{x\upharpoonright n})_{n\in\omega}\text{ 满足内部线程完备性。}
$$

`cofinal_normal_lifts` 用 `woodin_proper_measurables_l` 选择超过力迫大小和指定序数的基模型可测基数，再用 `cr_small_measure_l` 得到扩张中的正规测度和精确的基模型生成式。`extension_sound_of_countable` 用扩张的外部可数性给出 `Sound`。两步都适用于可数塔和 Lévy 坍缩。

## 转换证明

- [有限幂上的测度](../src/Support/MeasuredTrees/UltimateL_RQWordLift.lean) 经 $v\mapsto (n,v)$ 推到带长度标签的共同支撑。截断给出固定的前驱映射。`lift_graph` 将各行组成一张内部图。
- [秩函数表](../src/Support/MeasuredTrees/UltimateL_RQWordRanks.lean) 在模型内作限制和延拓。[下降比较](../src/Support/MeasuredTrees/UltimateL_RQWordDescent.lean) 将每条边上的严格下降在两种支撑间传递。反向从坏塔提取秩时使用有限词空间的 Hartogs 数。`Homogeneous.represents` 先按无下降判据分离一个集合，再由线程等价证明它在所有实数上与 $A$ 一致。
- [从 Steel 表示恢复前缀图](../src/Support/MeasuredTrees/UltimateL_RQWordOrbit.lean) 在测度池里取 $(L(s),|s|)$ 对应的行。用同一棵 BaseHit 树验证拒绝的实数，用已有的下降拉回验证接受的实数。
- [基模型恢复](../src/Integration/UltimateL_CofinalGrounded.lean) 先把支撑、前驱和标签搬到核对对象。若 $\kappa$ 高于力迫大小，只需在核对序数 $e(\kappa)$ 上检验一次完备性。[`LevySolovay.restriction_renewal`](../src/Support/Forcing/UltimateL_LevySolovayTrace.lean) 对每一行取迹，并证明新测度就是该迹的规范提升。整张测度图留在扩张内。反向使用恒等比较恢复任意扩张内部的测试指标。

此处原样复用 `references` 分支的三个支撑规范化模块和 `32fb585` 的 Lévy–Solovay 引理。

## Martin–Steel 齐次化的边界

`woodin_rank_trees` 在任意给定的下界以上为 $A$ 和补集构造共用商表的 Martin–Solovay 秩树，正号由负号测度树的秩检验给出，反向亦然。[`homogeneous_of_marked_copy`](../src/Support/MeasuredTrees/UltimateL_RQMarkedSystem.lean) 在具有同步读取映射和分支判据的标记树情形下构造全词空间上的系统。

一般情形仍需从任意弱齐次表示构造仅依赖 $x$ 前缀的相容测度图，同时消去第二个实数。现有可数塔证明允许保留这个实数并在塔内投影，不能直接推出上述 `CofinalGrounded`。可对照 [Steel 的弱齐次表示定理 1.2](https://math.berkeley.edu/~steel/papers/dm2.jul06.pdf#page=3) 和 [Martin–Steel 齐次性定理](https://math.berkeley.edu/~steel/papers/dm.pdf#page=9)。
