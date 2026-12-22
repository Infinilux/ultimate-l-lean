> 历史记录，保留当时的判断。当前证明范围见[证明路线](../PROOF_MAP.md)。

# Ultimate-L 形式化进度与复验

本版在上一版基础上新增 11 个 Lean 模块，证明了可数塔的下降函数列双向比较和实数集恢复。详见 [可数塔测度系统比较](COUNTABLE_STEEL.md)。可数塔反向包含仍依赖两个同质性定理。完整塔 §3.4 强迫等式已在外部良基基模型上证明。Woodin 点态捕获以及论文主结论尚未完成。

## 1. 完整塔的 §3.4

入口为 [UltimateL_SteelFullForced.lean](../../src/References/Steel/UltimateL_SteelFullForced.lean) 的 `UltimateL.Sealing.theorem34_full_wf`。设一阶基模型满足 ZFC，隶属关系在外部良基。给定超紧基数 δ、真类多个 Woodin 基数、实数空间 R 和普遍贝尔集合族 Γ，以及完整塔的载体和序关系，结论为

```lean
TowerData C w δ P U V ∧ ForcedSealing C P U V Γ
```

这里 V 就是基模型的 Vδ。结论使用工程原有的四参数强迫公式，涵盖每个条件。基模型无需外部可数，定理参数中也没有指定的泛型、`WFSteel` 或树选择假设。先前的 `full_steel` 只给出已有塔呈示下的反向包含，它自身无需外部良基。合并正向包含时仍用到了良基性。

[UltimateL_WellFoundedSealing.lean](../../src/Paper/Section3/UltimateL_WellFoundedSealing.lean) 中的 `image_forced_at` 将 W = Vδ 与名字、表格及强迫语句一起传给可数初等子模型。若在子模型里误入可数塔分支，`TowerData` 又会给出 W = Vθ 和 δ ∈ θ。于是 W ∈ W，与基础公理矛盾。这使完整塔证明可以只用 `full_reverse_wf`。原有的通用入口仍可调用。

## 2. 可数塔的连续归约

[UltimateL_SteelWadge.lean](../../src/References/Steel/UltimateL_SteelWadge.lean) 中的 `countable_wadge` 在任意一阶 ZFC 基模型上工作。假设 δ 是 Woodin 基数，给定实际可数塔泛型及其呈示。记坍缩后的像为 j，令 A 为扩张中任意实数子集。已证

> 若 B ∈ j(Γ)，并且扩张中有连续函数 h 满足对所有实数 x 有 x ∈ A ↔ h(x) ∈ B，则 A ∈ j(Γ)。

这个命题无需额外假定 A 普遍贝尔。它也不要求外部良基、外部可数、超紧或真类多个 Woodin 基数。

1. [SteelContinuous](../../src/References/Steel/UltimateL_SteelContinuous.lean) 在模型内部对前缀长度归纳，证明逐坐标连续的归约可与任意拓扑测试复合。复用原测试的稠密开集列和开集，得到 `ub_preimage`。
2. [SteelGraph](../../src/References/Steel/UltimateL_SteelGraph.lean) 证明归约图闭，用三元闭关系的实数编码在具有相同实数的模型中恢复函数及其连续性。`map_down` 只用 `FullMap` 和实数空间的一致性，不需要序数覆盖。
3. `image_closed_preimage` 在小模型中用分离公理构造原像，再由外延性与外层 A 比较。应用塔的初等性和实数一致性得到 `countable_wadge`。

**剩余问题**是对任意扩张中的普遍贝尔 A 找到足够高的 B 及归约。若能只用基模型中单个普遍贝尔集的像 j(b) 做到这一点，[SteelCofinal](../../src/References/Steel/UltimateL_SteelCofinal.lean) 的 `steel_of_ground_cofinal` 就给出 `WFSteel`。这个更具体的充分条件 `GroundCofinal` 尚未证明，也没有证明它与原目标等价。另一条路线仍可使用 `CountableTowerTreeSelection`。新路线使用修订稿第 23–25 节中的测度系统比较。下降函数判据下的比较已经证明。对应入口为 `Measure.steel_of_systems`，尚需 `GroundSound` 与 `ExtensionRepresentation`。

## 3. Woodin 点态捕获

对照 [Goldberg–Hathaway 第 9 节](https://arxiv.org/pdf/2505.01393#page=32)。设 H 是外层相对 HOD，K 是 H 中满足 ZF 的秩初段。所有满射和编码都按模型内部解释。

- [WoodinCodedCut](../../src/References/Woodin/UltimateL_WoodinCodedCut.lean) 的 `coded_set_down` 适用于 K 中任意源集合 r。如果 H 中存在从 r 到传递集合 X 的满射，则 X 与原满射图均在 K 内，且 K 仍认为该图是满射。证明先取 X 的秩像，再把满射与秩映射复合，推出秩像小于 Θ(r)。即使模型在外部非良基，这个论证依然适用。
- [WoodinLevel](../../src/References/Woodin/UltimateL_WoodinLevel.lean) 的 `level_down` 用相对 Jensen 递归的唯一性识别同一层，并下传带一个序数参数的唯一定义。`od_of_level` 将该层自身的 OD 码代入定义，消去集合参数。
- [WoodinLevelCapture](../../src/References/Woodin/UltimateL_WoodinLevelCapture.lean) 的 `capture_from_coded_level` 把局部 UB 测试、层号满射、这一层上的唯一定义和该层在 K 的相对模型中的 OD 性合并为 `RealCapture`。只要求选中的层是 OD。种子没有被当成可自由使用的序数参数。
- [WoodinBridge](../../src/References/Woodin/UltimateL_WoodinBridge.lean) 的 `pointwise_of_coded_descent` 给出 `CodedDescent → Derives ultimateZFC pointwiseSentence`。可构造实数用原有的 `capture_constructible` 单独处理。

**剩余问题**是构造 `CodedWitness`，特别是找到合适的 B、层号及编码，证明相应局部 UB 测试和该层在较小 L(B,ℝ) 中的 OD 性。外层 OD 的统一秩界本身不足以推出这些条件。该路线没有给无参数 Σ₂ 反射增加实数参数。

## 4. 本地验证

使用 Lean 4.36.0 和 YesMetaZFC 提交 `fdf328e5e071457225cbe981b98f7091b7e341b5`。本轮沿用固定依赖和锁文件，完成以下检查。构建使用该提交发布的 Linux 编译缓存，同一提交的依赖源码另行构建也成功。没有触发远程 GitHub Actions。

| 命令 | 结果 | 记录 |
| --- | --- | --- |
| `lake --wfail build` | 成功，4020 个任务，含依赖及缓存复用 | [default.log](../../verification/default.log) |
| `lake --wfail build ExternalProofs` | 成功，3918 个任务，含依赖及缓存复用 | [external.log](../../verification/external.log) |
| `lake env lean -DwarningAsError=true CheckExternal.lean` | 成功，46 项公理检查及 6 个接入示例 | [CheckExternal.log](../../verification/CheckExternal.log) |

公理输出只出现 `propext`、`Classical.choice`、`Quot.sound`。命题假设需查看类型。检查文件还会打印 `GroundCofinal`、`CodedDescent`、`CodedWitness` 和 `LevelODAt`。§3.8 的接入示例仍需要 `TraceTests` 与 `CodedDescent`。§3.9 还涉及一致性前提。

上一版修复了原 `SteelAssembly` 对 `WFSteel.full` 漏传良基性参数导致的错位。Lake 清单已纳入原包遗漏的四个模块及全部新增模块。源码包不含本地构建目录。
