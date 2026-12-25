# Issue #30 · Steel 6.5：回原 W，同时满足一条真稠密要求和一个 K 实数

接 `ISSUE30_STEEL65_ORDINARY_STEP.zh.md`。入口 `Steel66.SmallFactor.service`。不是在外部按标准自然数枚举任务；这一段只证明可起步、可持续延长、每一步处理原模型里的要求。

* `Standard` 是 KP 背景可用的普通 Lévy 偏序编码，ZFC 中与前文 `Levy` 一致。原 W 只给 KP 和有限保真。通过 `standardQ`、`prefixQ` 两个明列的有限测试，把全偏序 B 及其每个条件有界、稠密要求有低段投影的事实带到 W。条件有界用内部有限定义域的上界，不用 λ 正则或 ω 标准。换到 W 的较高 ZFC 层时，分别证明偏序一致及每个原稠密要求可迁移，两向使用。
* `Front α P H` 指原 W 里的真 Col(ω,<α) 偏序 P 上的 W-泛型 H，且 H 本身由同一塔 G 某个有界切片和一张 W 表读出。`start` 给出空前缀；`capture` 能同时把高度推过任给的下界并装入指定的 `ByTable` 实数。`sound` 反过来把按此前缀读出的表复合回原塔；`keep` 沿精确限制保持读数。
* `TowerView.prescribe` 在同一较高塔扩张中，按指定条件建尾泛型；`realized_join_at` 明证两个已选条件的并必在拼接后的同一泛型里，保留了原 `realized_join` 的类型。`accept` 负责命中真正的 W 稠密要求。
* `service` 输入同一 Front、任意有界高度 a、一个由旧塔表读出的实数 x、一个全偏序条件 p 及任意 E∈W。返回**一份**更长 Front β P′ H′，超过 a，H 恰好是 H′ 在 P 上的限制，x 有 H′ 表，p∈P′，且若 E 在 p 下稠密、p∈H′，则 H′ 命中 E。p 不在 H′ 时，由于 p 已在 P′，此否定也在以后保持。此处没有将稠密性假定为已在某个选中的前缀实现。

**尚待**：在环境模型内部对所有这些要求作统一调度并构造同一全长滤子，验证标准 R* 双向以及与 6.6 指定泛型的关系。本批不是全长同实、原 N 实现、Hom* 或 4.4 结论。

复核：前缀 `UltimateL_WoodinIssue30`。先更新 RealizedJoin、重编未改的 WholeInterval / ReturnTable / OrdinaryStep。新增 KpLevy、RichLevy、MoveGeneric、ActualPrefix、CaptureFront、PrefixSound、OrdinaryBound、PrefixTasks、PrescribeTail、PrescribedInterval、AcceptDense、StartFront、Service。Lean 4.36.0，`-DwarningAsError=true`。
