> 历史记录，保留当时的判断。当前证明范围见[证明路线](../PROOF_MAP.md)。

# 可数塔 §3.4 的测度系统比较

入口为 [UltimateL_SteelCriterion.lean](../../src/References/Steel/UltimateL_SteelCriterion.lean)，名字空间为 `UltimateL.Sealing.Measure`。本次完成了修订稿第 23–25 节中以下降函数为判据的测度系统比较，以及实数集恢复。**可数塔反向包含仍有两个未证前提**。Lean 中的最终接口为

```lean
theorem steel_of_systems (sound : GroundSound.{u}) (rep : ExtensionRepresentation.{u}) :
    WFSteel.{u}
```

`WFSteel.full` 沿用已有的独立证明。可数塔分支没有使用连续归约共尾性、树选择、强迫极大性或完整塔的反向包含。上面两个参数的类型和各层定义均由 [CheckExternal.lean](../../CheckExternal.lean) 打印，输出见 [CheckExternal.log](../../verification/CheckExternal.log)。

## 核心结论

记基模型为 M，扩张为 D，原始可数塔商为 N。e 从 M 到 D，取检查名的值。j 从 M 到 N，取常值代表的类。i 从 N 到 D，取传递坍缩。模型中的集合、测度、函数图和序数均使用该模型的隶属关系。

给定 D 中以内部 ω 为指标的相干超滤子系统 ν，每项的支撑是同一个 e(X)，前缀投影来自旧函数。设 μₙ 是 νₙ 在旧子集上的迹。对于任意指定的相邻关系，满足代码中的完备性条件时，已经证明

> D 中有一整列沿这些边几乎处处严格下降的序数值函数，当且仅当 N 中对 j(μₙ) 及相应投影也有这样的一整列。

这里的严格下降指从 n 到 m，较长一层的函数值 h(x) 属于较短一层的函数值 f(p(x))，满足该条件的 x 构成测度一集合。函数列有一个模型内部的共同序数上界。外部的逐项选择不能代替内部的函数图。`Descent` 的任意边版本只需要逐边比较，应用到实数时才用 `Step` 选取具体的边。

对于扩张中给定的实数集 A，若对每个旧指标集 T 均有 `Normalized` 表示，则有**同一个** B 属于 N，满足 i(B) = A，且对 N 内的每个指标集 S，B 都有 `Represents` 表示。此结论由 `enough` 与 `recover_all` 合成。它不需要外部良基性或额外假定 A 在 N 中存在，也不需要把整个测度序列放回 M。

## 证明顺序

| 模块 | 已验证的步骤 |
| --- | --- |
| [SteelMeasure](../../src/References/Steel/UltimateL_SteelMeasure.lean) | `ground_core` 将 C ∈ j(μ) 的代表换成值域在 μ 内的旧函数，利用封闭性取 B ∈ μ 且 j(B) ⊆ C。`restriction` 在 D 内构造 e(x) ↦ i(j(x)) 在任意旧集合上的图。 |
| [SteelTrace](../../src/References/Steel/UltimateL_SteelTrace.lean) | `truth_table` 以迫使检查名属于给定名字的条件集为行。`representatives` 在 M 中按行选代表。`simultaneous` 取同时判定各代表的点。`old_trace` 恢复 μ，随后证明极大性和完备性继承。 |
| [SteelApprox](../../src/References/Steel/UltimateL_SteelApprox.lean) | `old_function` 对任意 f 从 e(X) 到 e(Y)，找到旧函数和一个旧的测度一集合，两函数在该集合上一致。先按条件收集已决定值的定义域，再取一个定义域为测度一的泛型条件。 |
| [SteelDrops](../../src/References/Steel/UltimateL_SteelDrops.lean) | `replace_drop` 利用相干性替换两个相邻函数。`trace_drop` 在 M 分离出旧比较集。`lift_drop` 用初等性转入 N。 |
| [SteelSystems](../../src/References/Steel/UltimateL_SteelSystems.lean) | `Coded` 要求一张内部函数图。`choose_agreement` 同时选择所有近似函数，`compose_rows` 同时构造所有拉回函数。 |
| [SteelComparison](../../src/References/Steel/UltimateL_SteelComparison.lean) | `descent_up` 和 `descent_down` 完成整列双向比较。向上用扩张没有新序数和实际可数塔的名字读取定理，向下用限制图及旧测度一子集。 |
| [SteelTransport](../../src/References/Steel/UltimateL_SteelTransport.lean) | `trace_list` 在 D 对每个 νₙ 与旧幂集取交，得到整列 e(μₙ)，经 `lift_list` 在 N 得到 j(μₙ) 的图。另证投影和完备性的传递。 |
| [SteelBranch](../../src/References/Steel/UltimateL_SteelBranch.lean) | `Labels` 要求编号覆盖所有有限自然数序列且无重复。`Step` 测试同一实数相差一项的两个前缀。`branch_iff` 把内部一阶公式 `BadBranch` 与下降列判据等同。 |
| [SteelRecovery](../../src/References/Steel/UltimateL_SteelRecovery.lean) | `recover_system` 在 N 内分离出没有下降见证的实数，并逐点证明坍缩后的集合等于 A。 |
| [SteelHomogeneous](../../src/References/Steel/UltimateL_SteelHomogeneous.lean) | `recover_all` 用坍缩的单射性统一不同完备度下的集合。每个 N 内的指标集都包含于某个常值秩层像中。`sound_image` 用初等性传递基模型中的充分性。 |
| [SteelCriterion](../../src/References/Steel/UltimateL_SteelCriterion.lean) | `enough` 只需请求一次以 T ∪ 𝒫(P) ∪ P ∪ ⋃P 为指标的完备性，即可满足全部局部比较需求。`steel_of_systems` 接入原有 `WFSteel`。 |

## GroundSound 的新归约

[UltimateL_SteelGroundSound.lean](../../src/References/Steel/UltimateL_SteelGroundSound.lean) 新增了 `GroundSound` 等价于以下命题的形式化归约源码：对每个良基基模型、每个实数空间和每个 `A`，只要 `A` 对所有指标集 `T` 都有 `Represents` 表示，就能为每个强迫构造 `TreeBaire` 所需的互补树。这个等价只调用已经形式化的 `theorem32_exact`，没有增加公理或额外假设；但新模块尚未在本环境编译。真正未解决的仍是 `Represents -> TreeBaire`。细节见 [GROUND_SOUND_PROGRESS.md](GROUND_SOUND_PROGRESS.md)。

## 尚未证明的两个定理

1. **ExtensionRepresentation**。给定扩张中的任意拓扑普遍贝尔集和任意旧指标集 T，须在扩张中构造所需完备度的相干测度表示。代码要求共同支撑 X 和前缀投影 p 来自 M，有限串编号 Q 来自 N。可尝试把不同长度的有限序列分层标记后合在一个支撑上，在非活动层任意补全投影。这个编码转换尚未证明。测度列本身只须属于 D。
2. **GroundSound**。在基模型中证明，若 A 对每个指标集都具有上述表示，则 A 满足工程的拓扑普遍贝尔定义。这个问题的陈述不涉及平稳塔。可尝试先构造对每个给定强迫互补的树，再通过已有 §3.2 进入拓扑定义。

这两个命题都以“没有内部下降函数列”为接受判据。若使用以“每列测度一集合存在共同分支”为定义的同质性定理，还需要形式化两种判据的等价性，特别是从无分支树的秩得到下降函数的步骤。`branch_iff` 只处理下降判据的内部编码，不能代替该等价性。当前工作没有将这两个命题加入公理集。

### RQ 前缀投影接口（v5）

新增 [SteelRQProjection](../../src/Support/MeasureSystems/UltimateL_SteelRQProjection.lean)：`Projects.toEdPush` 将两个极大滤子之间的测度一投影关系提升为完整的超滤推前方程；`Projects.toRqProjectAt` 在支撑已是有限词空间且映射为前缀限制图时，直接得到 RQ 的 `Rq_project_at_d`；`RQNodeData.projects_iterate` 则把相邻节点的投影沿任意有限链复合为模型内部函数图。该步骤打通了“Steel 投影关系 → RQ 前缀投影”的逻辑接口，但尚未构造从原固定支撑到有限词空间的轨道映射，也未收集全部推前测度为一个内部 RQ 测度池。
