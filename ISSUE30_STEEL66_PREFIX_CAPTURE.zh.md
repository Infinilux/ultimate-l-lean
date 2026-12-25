# Issue #30 · Steel 6.6(c) 的整段滤子捕获

接 `ISSUE30_STEEL65_FULL_MATCH.zh.md`。对应 Steel《Derived Models Associated to Mice》p.31，得到同实之后，给 η 并取更高的后继 Woodin γ，使同一 H↾η 出现在相应有界塔扩张中的一步。

* `SmallFactor.FullMatch.all_prefixes`：对**每一个** η<λ̄，在同一全长 H 上取一份精确限制 Hη。先到较高已建设的前缀，在一个共同的 ZFC 秩层中用真正的普通 Lévy 初段正则嵌入回拉泛型，送回 W。低段滤子的塔表直接收缩输出域，故还保留同一个 G。
* `SmallFactor.FullMatch.prefix_capture`：对每个 η 固定上述 Hη 和一个界 r>η。给任意更高的合格塔阶段 u 以及再高的 ZFC 背景 t，有 `HasPrefix`：同一老偏序低于 u，在 L=W_t 中 Hη 是该偏序的真泛型，L[G∩Qᵤ] 里有实际名称 τ 和取值 Y，其所有成员恰是 Hη 中条件的检查像。不是为每个条件、每个实数或每个 t 另选滤子。
* `TowerView.factors`、`TowerView.Factors.include_value`：由同一实际 Y 取得 L[Hη] 中的真实第二步偏序和泛型；偏序大小至多为 u 高度的检查像，二步扩张与原 L[G∩Qᵤ] 在全部地面参数上同构。因而 L[Hη] 有满成员单射进入原塔扩张，逐个检查参数交换，且其内部泛型**恰送到 Y**。这一步用 YesMetaZFC 的 `cr_shell_quotient_l` 和已核的 `issue30_dense_restrict`，无外部良基前提。

范围：此处取值在 W 内共尾的真 ZFC 秩层，不给整个 W 加 ZFC。不包含下一步的 Hom 解释、4.6、两段塔的齐次系统比较或回到事先给定的全长泛型。

复编：接 ActualFullMatch，前缀 `UltimateL_WoodinIssue30`，依次 EveryPrefix、IntermediateQuotient、WholePrefix。Lean 4.36.0，`-DwarningAsError=true`，入口仅三个标准公理。
