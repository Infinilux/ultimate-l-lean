# Issue 30：Steel 子引理 6.7 的内部证明

对照 J. R. Steel, [The Derived Model Theorem, pp. 31–32](https://math.berkeley.edu/~steel/papers/dm.pdf#page=31)，Sublemma 6.7 及其在 Lemma 6.6(a) 的使用。源码命名空间 `UltimateL.Intro.WeakCollapse.Steel67`。

## 已证的原命题

`actual_steel_6_7`：在任意内部 ZFC 模型，给它的 ω、V_Λ 和可数平稳塔条件 b∈Q<Λ，存在一个实际平稳集，其点 X 都是 V_Λ 的可数初等子结构，b∈X 且 X∩⋃b∈b。对每个 δ∈X∩Λ，若 δ 是后继 Woodin 且 ⋃b∈V_δ，则对该层真实可数平稳塔的每个极大反链 D∈X，有

> 存在 a∈D∩X，且 X∩⋃a∈a。

此处“后继 Woodin”指 Woodin 且更低的 Woodin 在它下方有界，不是说 δ 是后继序数。极大反链使用库的 `Max_antichain_d`；偏序载体、顺序和条件均由实际的 `Ct_carrier_d`、`Ft_le_d`、`Ct_cond_d` 给出。平稳性使用 `Cs_stationary_d`，对对象模型中每个有限序列闭包检验产生一个点。并未将“存在一个合适 X”冒充平稳性。

`steel_6_7` 给出可分离的精确点集 `Point`，在每个所需高度检查所有预稠密任务。`Point.meet` 把极大反链转成预稠密任务，并把捕获见证的迹还原成集合交。预稠密谓词容许混有非条件；对极大反链，由其每一项确是条件保证捕获到的是条件。`stationary` 允许将目标换成包含 V_Λ 作为子集的更高指定层；`capture_trace` 还保留带任意对象可数参数集的背景 H_χ 初等壳及它在目标层的交。

没有假定 Λ 的共尾性为 ω，没有预选可数的 Woodin 列，也不要求外部模型可数、外部良基或 ω 标准。这一局部结论本身不需要 Λ 是 Woodin 极限：它处理实际存在的所有相关后继 Woodin；若要从这些高度得到共尾塔，还需 Λ 下方有共尾多个 Woodin。

## 证明怎样终止

* 令 U=⋃b，A 为 Λ 下方满足 U∈V_δ 的全部后继 Woodin。对 δ∈A，先在背景中收集完整的一层 Woodin 反射资料和保护集 R_δ∈V_δ。取 γ<δ 高过 A∩δ，令 R_δ 同时覆盖 U 与 V_γ；特别，若 ε∈A∩δ，则 **V_ε 的每个子集**都属于 R_δ。用两张整表作为参数，不把整族高度塞进可数壳。
* 在一个足够大的 H_χ 中，以 b 的平稳性取得含表和参数的可数初等初始壳 X₀，X₀∩U∈b。若当前壳 X 有遗漏，取最小遗漏高度 δ∈X。调用 YesMetaZFC 的 `co_package_exists_l`、`cs_close_l` 在这一高度完成所有预稠密任务，得到 Y⊇X，且 Y∩R_δ=X∩R_δ。因此原来的 b 迹、每个较早高度 ε、本层整个任务 D⊆V_ε 和所有见证的支撑迹均受到保护。尤其不会在低处新增未检查的任务。
* 若不存在同时成功的壳，`long_search` 用对象理论内的超限依赖选择构造长度为 Hartogs(ω) 的历史，记录每次修复的高度和新壳。每个阶段先取 X₀ 和此前壳的并。它是可数初等壳，并与每个先前壳在其已保护窗口完全一致。因此修复高度严格增加，并且每个新高度属于 X₀ 或某个先前壳；这里不能只取第一个 ω 阶段就停。
* `Trail.stops` 在更大的 H_κ 取一个可数初等壳 N，包含 X₀、阶段到新壳的表、修复高度到阶段的逆表。令 i 为 Hartogs(ω) 中不在 N 的最小序数。所有 j<i 都在 N，故对应的新壳在 N；它们和 X₀ 都对象可数，所以是 N 的子集。阶段 i 的修复高度于是属于 N。由逆表取值却得 i∈N，矛盾。
* 最后把所得壳投影到指定目标，利用已装入的 Skolem 表和任意给定的闭包检验，逐个验证初等性、平稳性以及捕获迹的不变性。

## 证明范围与复核

只完成 6.7 及上述实际加强，不代表已经得到 6.6 的匹配塌缩泛型、相关超幂或项目原 N 的反射。后续仍需核实真实小因子像和这一捕获壳来自同一次坍缩。

依赖顺序，统一前缀 `UltimateL_WoodinIssue30`：GuardBook、PrefixCapture、CaptureSearch、CaptureUnion、CaptureExtend、CaptureStop、CaptureHeights、CaptureRestrict、Steel67、Steel67Antichain。Lean 4.36.0，`-DwarningAsError=true`；末端 `#print axioms actual_steel_6_7` 仅 propext、Classical.choice、Quot.sound。
