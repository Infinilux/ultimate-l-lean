> 历史记录，保留当时的判断。当前证明范围见[证明路线](../PROOF_MAP.md)。

> 这里保留 v10 压缩包的原始说明。验证范围和进度沿用导入时的记录。当前协作入口见 [README](../../README.md)。

# Poveda 的 Ultimate-L 论文：Lean 4 形式化

目标是形式化 Alejandro Poveda 的 *The Failure of the Ultimate-L Conjecture*。仓库包含已验证的证明和仍有显式前提的定理；**论文主结论尚未完全形式化**。

- Lean：`4.36.0`
- [YesMetaZFC 固定版本](https://github.com/lanxinge/YesMetaZFC/tree/fdf328e5e071457225cbe981b98f7091b7e341b5)
- `UltimateL.lean` 为总入口；仓库模块名采用 `UltimateL_*.lean`。

## 构建

```sh
lake update
lake --wfail build
lake --wfail build ExternalProofs
lake env lean -DwarningAsError=true CheckExternal.lean
```

## 本次进展

本版导入 `UltimateL_SteelCriterion` 即可检查 [可数塔测度系统比较](COUNTABLE_STEEL.md)。已证明下降函数列的双向转移及实数集恢复，最终包含仍依赖两个同质性定理。本版新增 `UltimateL_SteelGroundSound.lean`，将 `GroundSound` 归约为从测度表示构造 `TreeBaire` 互补树；并新增 `UltimateL_SteelRQProjection.lean`，证明 `Projects` 与 RQ 的有限词前缀投影之间的精确接口，以及沿有限链复合投影。两项新增模块均尚待 Lean 编译复验；有限轨道映射和完整 RQ 测度池仍未构造。详见 [GroundSound 进度](GROUND_SOUND_PROGRESS.md)。其他路线与旧验证日志见 [证明范围和本地验证](EXTERNAL_PROGRESS.md)。

## 已验证的范围

| 内容 | Lean 入口与适用范围 |
| --- | --- |
| §2.6、§2.8 投影和反链捕获 | `CaptureModel.lemma_2_6_all`、`CaptureModel.lemma_2_8_all`；不要求自然数标准，结论使用现有局部条件接口。 |
| 可数塔逐点稠密命中 | `MeasureStep.can_label`；按对应模型、超紧与塔数据的显式前提构造标签。 |
| §2.1 两塔的 ω₁ 模态与完整塔的 δ 模态 | `TowerCopy.theorem_2_1_wf`；任意参数，从实际塔泛型构造所需的全域嵌入，无需外部可数。仍要求外部良基以及任意高不可达，故比原论文单独表述的前提强。 |
| §3.2 普遍贝尔性的两种定义 | `Sealing.theorem32`；任意 ZFC 模型，双向。 |
| §3.4–3.5 两塔正向包含 | `Sealing.remark35_wf`；不要求外部可数，不接收 Steel 反向包含。基模型仍须外部良基。 |
| §3.4 完整塔反向包含 | `Sealing.full_steel`（`UltimateL_SteelFullProof.lean`）；不要求外部良基或外部可数，但依赖 `SupercompactAt` 与 `TopGamma`。这只覆盖完整塔，不自动解决可数塔。 |
| §3.4 完整塔强迫等式 | `Sealing.theorem34_full_wf` 在外部良基基模型上直接给出 `ForcedSealing`，不需要可数塔反向包含。 |
| §3.4 可数塔反向包含 | `Measure.steel_of_systems` 仍需 `GroundSound` 与 `ExtensionRepresentation`。`countable_wadge` 已证明像族对扩张中的连续原像封闭。若能证明 `GroundCofinal`，可用 `steel_of_ground_cofinal` 接入。`CountableTowerTreeSelection` 是 `UltimateL_SteelBoth.lean` 中剩余的可数塔充分条件；不能把它当作已证明的结果。`steel_of_selection` 在 `UltimateL_SteelAssembly.lean` 中组合该可数塔输入与 `full_steel` 的完整塔证明。 |
| §3.7–3.9 及不可证性 | 已验证若干条件推导；匹配坍缩等前提尚待解除。良基模型版不能直接当作任意一阶模型版。 |

Woodin 点态捕获仍待完成。`pointwise_of_coded_descent` 需要未证的 `CodedDescent`。严格构建通过并不意味着所有显式前提都已解除。
