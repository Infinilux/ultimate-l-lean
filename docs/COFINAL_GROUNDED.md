# 可数塔的测度表示与基模型恢复

[扩张与基模型](../src/Integration/UltimateL_CofinalGrounded.lean) · [可数塔与最后推论](../src/Integration/UltimateL_CofinalSteel.lean) · [公理检查](../CheckExternal.lean)

## 已消去的前提

`GroundedMatchInputs.countableTowerSteel` 在原有 `GroundedMatchInputs` 下证明原定义的 `CountableTowerSteel`。证明只取 `H.tower` 给出的 `CofinalGrounded`。一旦有塔侧的共尾表示，`steel_inclusion_of_cofinal` 依次使用规范化、`enough`、`steel_of_homogeneity`，并用 [BaseHit](BASE_HIT.md) 给出基模型的 `Sound`。证明覆盖所有外部可数的 ZFC 模型，允许内部自然数非标准。

因此 `GroundedMatchInputs.cor38_and_cor39_of_woodin` 只列出 `GroundedMatchInputs`、Woodin 4.9(2) 的对象推导和 `WoodinChoice` 三个输入。这个推论保留原项目的推导与模型层次。单独的 `CountableTowerSteel` 仍待证明。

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

## 未结义务

`countableTowerSteel_of_tree_homogeneity` 将可数塔所需的实例单列出来。`TreeBaire` 给出各个力迫下互补的树，尚缺从这些树构造上述统一图的证明。`Td_measured_projection_d` 中的塔见证可以依赖整个实数，无法直接读出同一前缀的公共取值。应在从弱齐次到齐次的步骤解决这个量词差异。可对照 [Steel 的弱齐次表示定理 1.2](https://math.berkeley.edu/~steel/papers/dm2.jul06.pdf#page=3) 和 [Martin–Steel 齐次性定理](https://math.berkeley.edu/~steel/papers/dm.pdf#page=9)。
