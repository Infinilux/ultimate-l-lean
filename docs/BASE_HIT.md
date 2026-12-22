# 从测度一命中到 GroundSound

[核心定理](../src/Support/MeasuredTrees/UltimateL_TdHitProjection.lean) · [测度表示](../src/Support/MeasuredTrees/UltimateL_TdMeasuredRepresentation.lean) · [基模型证明](../src/Support/MeasuredTrees/UltimateL_TdGroundSound.lean) · [类型和公理检查](../CheckExternal.lean)

## 结论

在 `UltimateL.Sealing.Measure` 中，`RQNodeData.exists_base_hit` 先构造配对字母表 $Q=\omega\times X$、有限词空间 $S$ 和树 $D$。对任意内部实数 $x$、给定的实数测度塔以及满足实际轨道递推式的 $W$，它在每个 $n\in\omega^M$ 给出

$$
R_{\rm hit}=\{a\in X:\forall v\,(g_n(a)=v\Rightarrow
\exists q\in D\cap Q^n\;\operatorname{TdZip}(x\upharpoonright n,v,q))\}
\quad\text{且}\quad R_{\rm hit}\in\mu_n .
$$

旧的 `d.Q` 是标签枚举，$\mu_n$ 是前缀标签对应的原测度。由 `InternalRealTower.sections_iff_buildTdTower_base_preimage` 得到推前测度下的截面条件。树必须与表示一起构造，例如空树的命中集为空。这里同一棵树服务于所有实数，并有反向投影保证。

## 树与命中

1. [选取见证](../src/Support/MeasuredTrees/UltimateL_TdHitTree.lean)。在模型内对每个 $y\in R\setminus A$ 选一次下降见证 $F_y$。令 $L(t)$ 表示前缀的标签。对长度 $k+1$、$k=i+1$ 的配对前缀 $(t,v)$，要求所有延长 $t$ 的这类实数 $y$ 都满足

   $$
   F_y(L(t))(v(k)) \in F_y(L(t\upharpoonright k))(v(i)).
   $$

   每个前缀都要通过检验，因此分离得到的树向下封闭。第一次比较读坐标 0 和 1，使用长度 1 和 2 的标签。

2. [同时满足所有要求](../src/Support/MeasuredTrees/UltimateL_TdHitMeasure.lean)。逐坐标用 `nm_small_fiber_l` 固定内部函数 $X\to R$ 的各位数字，再取内部可数交，得到测度一的常值纤维。对一族由实数索引的大集，给每个遗漏点选出遗漏它的一行，在其余点取默认实数。常值纤维与其固定索引对应的行相交，交集就包含于每一行。这一步只需 $\kappa$ 为序数且 $\omega\in\kappa$。

3. [内部归纳](../src/Support/MeasuredTrees/UltimateL_TdHitInduction.lean)。后继步在新输入 $a$ 上把 $g_k(p(a))$ 延长一个字母 $a$。用 `tower_projects` 拉回原有命中大集，与新的同时下降大集相交。若 $k=i+1$，再读一次递推式，最后两个字母正是 $p(a),a$。长度 0 和 1 没有相邻比较。以分离得到的 `Level` 作内部归纳，最后用向上封闭取得精确原像。

4. [排除错误投影](../src/Support/MeasuredTrees/UltimateL_TdHitProjection.lean)。假设 $x\notin A$ 上有枝。沿枝出现的秩组成模型内的非空集合。基础公理给出极小元，下一步比较给出更小的成员。这里无需外部良基性或标准自然数。

## 接入

[`buildTdTower_from_orbit` 和 `orbit_pool_eq`](../src/Support/MeasuredTrees/UltimateL_TdTowerBuild.lean) 固定一个轨道与一个可数池。`RQNodeData.measured_tree` 对每个实数给出截面与相干性，对 $x\in A$ 使用[下降拉回](../src/Support/MeasuredTrees/UltimateL_TdDescRepsPullback.lean)给出线程完备性，得到普通投影、测度投影与 $x\in A$ 的等价性。

[`treeBaire_of_measured_presentations`](../src/Support/MeasureSystems/UltimateL_SteelRecodedComplement.lean) 按强迫选择完备度，使用 RQ 补树并在扩张中保持重编码后的互补关系。`sound_of_countable_base_hit` 对外部可数的 ZFC 模型证明 `Sound`，`groundSound` 特化到仓库的 `GroundSound`。`steel_of_systems` 还需要 `ExtensionRepresentation`。

以上为本项目的模型语义证明。检查时运行 README 中的两次构建和 `CheckExternal.lean`，查看定理类型与 `#print axioms`。

[扩张侧的测度表示与基模型恢复](COFINAL_GROUNDED.md)说明如何复用此处的树和测度池，以及从 `TreeBaire` 构造齐次表示时还需证明的条件。
