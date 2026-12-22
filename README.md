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

## 已验证的范围

| 内容 | Lean 入口与适用范围 |
| --- | --- |
| §2.6、§2.8 投影和反链捕获 | `CaptureModel.lemma_2_6_all`、`CaptureModel.lemma_2_8_all`；不要求自然数标准，结论使用现有局部条件接口。 |
| 可数塔逐点稠密命中 | `MeasureStep.can_label`；按对应模型、超紧与塔数据的显式前提构造标签。 |
| §2.1 两塔的 ω₁ 模态与完整塔的 δ 模态 | `TowerCopy.theorem_2_1_wf`；任意参数，从实际塔泛型构造所需的全域嵌入，无需外部可数。仍要求外部良基以及任意高不可达，故比原论文单独表述的前提强。 |
| §3.2 普遍贝尔性的两种定义 | `Sealing.theorem32`；任意 ZFC 模型，双向。 |
| §3.4–3.5 两塔正向包含 | `Sealing.remark35_wf`；不要求外部可数，不接收 Steel 反向包含。基模型仍须外部良基。 |
| §3.4 完整塔反向包含 | `Sealing.full_steel`（`UltimateL_SteelFullProof.lean`）；不要求外部良基或外部可数，但依赖 `SupercompactAt` 与 `TopGamma`。这只覆盖完整塔，不自动解决可数塔。 |
| §3.4 可数塔反向包含 | 仍待解决。`CountableTowerTreeSelection` 是 `UltimateL_SteelBoth.lean` 中剩余的可数塔充分条件；不能把它当作已证明的结果。`steel_of_selection` 在 `UltimateL_SteelAssembly.lean` 中组合该可数塔输入与 `full_steel` 的完整塔证明。 |
| §3.7–3.9 及不可证性 | 已验证若干条件推导；匹配坍缩等前提尚待解除。良基模型版不能直接当作任意一阶模型版。 |

Woodin 点态捕获定理仍是独立待接入结果。严格构建通过并不意味着所有显式前提都已解除。
