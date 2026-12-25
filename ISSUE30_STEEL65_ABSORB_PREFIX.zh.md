# Issue #30 · Steel 6.5：同一塔上的可数性与保前缀吸收

本节接 `actual_tower_reals`。同一小因子、同一滤子 G，取三个真高度 u<v<t。L 是 W 的 V_t，U=L[G∩Q_u]，E=L[G∩Q_v]。后两者均为真正的 ZFC 扩张。以下 α、κ 用局部模型的序数表示，κ 取 u 的高度本身。

**主入口** `SmallFactor.actual_absorption`。设 A∈V_u 是旧前缀偏序，H⊆A 是给定的 L-泛型，H 有 W 中按 G∩Q_u 读取的旧表。则存在 E 中的 H 的同一份拷贝及 E 中的一个 K′⊆κ^{<ω}，满足：

1. H 的每一个条件按原解读精确对应，没有改成任意另一个前缀。
2. K′ 在 L[H] 上给出该有限列坍缩的真泛型。
3. **整个 U** 经同一成员满单射进入 L[H][K′]，在原地面对象上与两层检查映射交换。因而可以同时处理 U 的任意多旧读值，不能把这个结论误读成对不同实数分别换两个泛型。

证明要点：

* `Rich.cond` 把完整的有限列、闭包函数及单射图逐个在富初段和 W 之间搬运。由此平稳性与可数点塔条件双向一致；`Rich.towerLe` 处理加强。不是把外部可数当成内部可数。
* `local_rank` 用相对的秩历史证书及小壳的有界正确性恢复 L 中真正的低秩；`local_carrier` 把 Q_u 精确识别为 L 的同高度塔。由同一泛型命中足够大的可数点条件，`countable_below` 给出每一个旧 A∈V_u 在 U 内有到 ω 的单射。
* `raise_table` 先把表截到原矩形，故提高塔阶段不会加入多余命中。`actual_higher_generic` 在 E 内识别真正的 G∩Q_u；对旧 B∈V_v，𝒫(B×Q_u) 也是 V_v 的成员，在 E 内可数。借全部旧表生成一个 E 中的滤子，命中 U 的每个稠密集，并可经过指定的旧条件。取 B=κ^{<ω}。
* `Rich.inaccessible` 在仅具 KP 的大侧向 ZFC 初段传回正则性和强极限；`tower_size` 证明 Q_u 不大于 κ，A 的大小严格小于 κ。用库 `ct_absorb_prefix_l` 在同一个 E 中作商吸收。`interpret_table` 在固定检查映射上给出原 H 的读法，故目标中不要求调用者提供任何新泛型。

**边界**：这里的新增坍缩是 κ^{<ω}，不是已经拼好的普通 Lévy 区间。还需把它变成原 H 之后的整个区间，并证明新前缀在同一上层有表，再构造一条满足全部要求的长滤子。尚无完整 6.5/6.6(c)、Hom* 或原 N 的结论。

复核次序（前缀 `UltimateL_WoodinIssue30`，接 ActualTowerReals）：RichFunctions、RichStationary、RichTowerOrder、LocalHeights、TowerCountable、TowerView、UpperGeneric、CompatibleGeneric、RichInaccessible、SliceBound、AbsorbStep、ActualAbsorption。Lean 4.36.0，`-DwarningAsError=true`，主入口仅标准三公理。
