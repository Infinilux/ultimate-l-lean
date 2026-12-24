# 4.4 可捕获实数有多少

[序数名字归约](GH_MARTIN_SCS_PROGRESS.md)保留了下文的共同上界 i，并定位了 HOD 中命名 i 的全部真实编码。每个这样的名字都带有同一对指标下的失败测试。可以尝试在这组名字中为一个名字构造 SCS 成功图。

[主种子局部化](GH_PRINCIPAL_LOCALIZATION.md)跟踪一个失败点。这里回到原来的 HOD 秩截段，统一处理所有失败点。新结论给出一个**可数序数界**。排除该界足以证明分离，目前仍缺这一步。

## 对象句子

[gh_union_count_derivation](../src/References/Woodin/UltimateL_WoodinGHUnionCountLaw.lean) 在原推导核中给出

~~~lean
Derives (withWoodins traceSentence) ghUnionCountSentence
~~~

背景为 ZFC、真类多个 Woodin 基数和 trace。令 Γ 为全体 UB 实数集。句子断言存在 $B\in\Gamma$，有从 B 到 ω 的单射，并且

$$x\in B\ \longleftrightarrow\ x\in\mathbb R\ \land\ \exists A\in\Gamma\ (x\in\mathrm{HOD}^{L(A,\mathbb R)}).$$

* 由 trace，顶层 $L(\Gamma,\mathbb R)$ 算出的实数幂集恰为 Γ。参数 $(\mathbb R,\Gamma)$ 在其中 OD。用相对定义码转移，所有局部捕获实数在顶层都是 OD。这里不要求反向包含。
* 由 AD 和实数的可数选择，取[细 Martin 超滤](../src/References/Woodin/UltimateL_WoodinGHUnionFullMartin.lean)。若没有一个可数样本覆盖所有 OD 实数，就给每个样本指定它遗漏的最小 OD 实数。[逐位使用可数完备性](../src/References/Woodin/UltimateL_WoodinGHUnionRealVote.lean)，这些答案在测度一集上相同。由细性，几乎所有样本都含这个答案，[矛盾](../src/References/Woodin/UltimateL_WoodinGHUnionFullSample.lean)。
* [转回外层](../src/References/Woodin/UltimateL_WoodinGHUnionTopSample.lean)时保留见证单射。由遗漏集的 UB 性和补集封闭得到[精确的 B](../src/References/Woodin/UltimateL_WoodinGHUnionCountPass.lean)，并证明它也是固定测试的通过集。没有使用外部可数性来替代内部单射。

## 从测试失败到一个共同上界

假设原分离有反例。在实际模型 $N=L(A,\mathbb R)$ 中写 $H=\mathrm{HOD}^N$，令 δ 为 SCS 载体的序数高度。

1. [gh_union_many_origin](../src/References/Woodin/UltimateL_WoodinGHUnionManyOrigin.lean) 对原来的 $K=V_\alpha^H$ 应用可数性。B 在 K 的单射提升到 H。K 和 H 在这里有相同的实数。于是 H 中有可数实数集 D，使每个 $x\in\mathbb R^H\setminus D$ 都给出同一对指标下的失败。这里 D 取自 K，和外层 V 的 B 要分开。
2. 固定任意 $S=L(C,\mathbb R)^N$，其中 $C\subseteq\mathbb R$ 且 $\Theta^S\leq\delta$。S 的实数集在 N 中都是 SCS。如果上述 x 在 S 中 OD，主种子判据就给出 S 中的成功图，经 Martin 齐次化与失败冲突。由 HOD 包含，[一个 D 同时覆盖所有这些 S 的 HOD 实数](../src/References/Woodin/UltimateL_WoodinGHUnionSeedSample.lean)。
3. 在 H 里取实数编码可数序数的规范秩函数。D 遗漏某个 $i<\omega_1^H$。若 $i<\omega_1^{\mathrm{HOD}^S}$，就在该 HOD 里编码 i。[把码和坍缩同构一起提升](../src/References/Woodin/UltimateL_WoodinGHUnionCountOrdinal.lean)会使 D 命中 i。得到[统一界](../src/References/Woodin/UltimateL_WoodinGHUnionOmegaOneGap.lean)

$$\forall S\quad \Theta^S\leq\delta\ \Longrightarrow\ \omega_1^{\mathrm{HOD}^S}\leq i<\omega_1^H.$$

[gh_union_separation_of_omega_cofinal](../src/References/Woodin/UltimateL_WoodinGHUnionCountReduction.lean) 说明，只需在实际 trace 来源下证明这些小种子的 HOD 所算的 ω₁ 在 $\omega_1^H$ 中共尾。该充分条件尚未证明。N 与 S 实数相同，只能直接比较它们自己的 ω₁。两个 HOD 的实数可能不同。
