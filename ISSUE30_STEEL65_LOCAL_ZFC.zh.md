# Issue #30 · Steel 6.5：同一个 K 与真实的有界塔扩张

在前一节 `ISSUE30_STEEL65_BOUNDED_REALS.zh.md` 的基础上，把检查名字改成库中完整泛型扩张的名字求值。主入口 `Steel66.actual_tower_reals`：由原有小因子构造给出的同一个 K、同一个 G，对每个环境对象 z，

    z ∈ ℝᴷ  ↔  z:ω→ω 且存在两个塔高度 u<t，
                    z 是 W_t[G∩Q_u] 中实际名字的 Fn_value_d 读值。

这里 W_t 是 W 中内部 V_t 的传递子模型，Q_u 是原 W 的真实低层塔；没有把 W 当成满足完整 ZFC 的模型。实数左端是 K 中满足 `actual_m` 的同一集合在环境模型的成员。全程允许一般（不要求外部良基或标准自然数的）环境模型。

* `rank_truth`、`SmallFactor.level_zfc`：每条固定公式对作为参数的集合相对化后均为有界公式。用原壳的有界正确性转回真正不可达的 V_{πt} 取 ZFC，再传回 W_t。没有要求高于任意参数的新不可达。
* `level_rich`、`nested`、`local_generic`：W 中 W_t 元素的子集仍在 W_t；Q_u 本身在 W_t。只在 Q_u×Q_u 上截原次序，取原 G 的限制为同一个真泛型，不假设未截取的次序编码也属于 W_t。
* `Table.restrict`、`Table.subvalue`、`Table.fn_value`：对原集 A 的检查子集读法用 A×Q_u 上的旧关系记录；截表后可进较低背景，通过库的泛型扩张子集表定理得到真名字，反向也从名字恢复表。ω×ω 特例就给出实数的名字求值。
* `SmallFactor.reduce_table` 对给定 u 和任意更大的 t 适用。不是给每个坐标另选背景。由 `by_extension` 和前一节的两向结论得到主入口。

**尚待**：塔与 Lévy 坍缩仍是不同偏序。这一证明没有把这些局部扩张吸收到一条相容的指定 Lévy 泛型 H；更不能声称已经取得 6.6(c) 对该 H 的 R* 等式，或项目原 N 的实现与 Hom* 结论。

严格复核次序（前缀 `UltimateL_WoodinIssue30`）：SmallerGround、RichGround、RestrictedGeneric、NameTables、ReadTable、LocalTable、ValueRead、ActualTowerReals。Lean 4.36.0，`-DwarningAsError=true`，主结论仅标准三公理。
