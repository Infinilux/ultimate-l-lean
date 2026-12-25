# Issue #30｜Steel 6.5 的有界塔实数输入

入口 `Steel66.bounded_reals`。仍是上一批同一个 W、K、G、j，不变更原比较 ψ，也不引入外部良基或外部标准 ω。前提仍是任意 M ⊨ ZFC，Λ 为大于 ω 的极限、Woodin 在 Λ 下共尾，V=V_Λ，b 为塔条件。

**双向等式**：K 内的真实 ω→ω 实数恰好是 W 中某一个合格有界塔阶段的检查子集名字，按 G 在该阶段的限制逐坐标读到的实数。具体见 `SmallFactor.CheckReal`。在同一阶段有真实 `Generic_d`，同一 a∈G∩Q，D=ω×ω，库的 `Ck_bound_d Q a D τ` 与 `Name_d W Q τ`。第 (i,j) 位为真当且仅当 τ 内有对 (check_a((i,j)),c)，其中 c∈G∩Q。实数空间仍是上一批比较中的 `actual_m`。

1. `all_numbers` 用集合内最小反例证原图固定全部自然数，不借外部有限性；`same_tower_reals` 证明 K 与第二个壳 Y 的实数逐一相同。
2. 取实际代表 r，a 为其定义域。在给定真实位 (i,j) 上，只保留 a 中使函数值有该位的点。这个集合含有真实交点，故平稳，且是 a 的子集。于是**一个**含 a 的合格高度已同时装下所有位的决定条件。反向从任意库里的 `Ct_real_dec_d` 真见证沿支承投影回同一交点。`TraceStages.digit_iff` 两向均已证。
3. 用环境的 `ct_real_name_l`，再通过一条有限公式把这个检查子集名字连同它的完整读法反射给 W。没有把 W 直接当成完整 ZF。
4. 反向允许任意满足上述检查名字读法的实数。用同一 t=X∩V_{πδ}∈Y，准确识别 X 中属于这一段滤子的所有真条件。关键是条件必须在 t 中，不是任意 Y 的条件。实数由这一个种子、旧名字和相应参数在 Y 上唯一恢复，不必事先假设 G 本身属于 K。

**范围**：是有界塔检查名字逐坐标语义的等式，不宣称在只给 KP 的 W 上已经构造了完整泛型扩张结构，更没有把这些塔阶段改叫 Lévy 阶段。还需要把它们实际吸收成**一个** Col(ω,<Λ̄)-泛型 H，同时保证 H 的各有界前缀不产生额外实数，随后才有 6.6(c) 的 R* 等式。Hom* 包含、指定泛型回升和项目原 N 的实现仍未由这一结果给出。

复核顺序（均为 `UltimateL_WoodinIssue30`）：更新 SmallFactor（公开增强后的 prepared_factor，保留原 small_factor 的完整类型），新增 TowerReals、DigitPoint、SingleStage、BoundedName、NamedImage、SeedRead、ImageOfNamed、BoundedReals。Lean 4.36.0，`-DwarningAsError=true`，末端仅标准三公理。
