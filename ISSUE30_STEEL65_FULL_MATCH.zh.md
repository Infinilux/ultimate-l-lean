# Issue #30 · Steel 6.5 在 6.6 小因子中的全长同实

接 `ISSUE30_STEEL65_W_SERVICE.zh.md`。主入口 `Steel66.actual_full_match`，Lean 4.36.0，`-DwarningAsError=true`。沿用上一批的 `actual_tower_reals` 全部上游假设：任意环境模型 M⊨ZFC，模型内 ω、极限 Λ、ω∈Λ、V=V_Λ、塔条件 b、共尾 Woodin，固定比较公式 ψ，可指定 pack 和额外有限反射表。不增设外部良基、外部可数、标准 ω 或比给定参数更高的不可达。

## 新结论

在同一对小壳的坍缩 W、K，同一塔 G 和同一个 K 的实际实数空间 Q 上，构造环境模型中的**一份**全长普通 Lévy 泛型 H，偏序正是 W 按普通有限部分函数识别的 Col(ω,<λ̄)，λ̄ 是 Λ 在 W 中的原像。`FullMatch.generic` 是对整个 W 的 `Generic_d`，并非只针对某些选中前缀。对每个环境对象 x：

1. x∈Q 当且仅当 x 是实数，且在同一塔有界切片的某个 ZFC 层扩张中有实际名称及其取值（前批 `FromExtension`）。
2. x∈Q 当且仅当 x 是实数，且由 W 的一张表在 H 的某个**精确**有界限制上读出（`FullMatch.exact`）。反向对每个 W 内的有界普通偏序及其表成立，甚至无需预设该限制泛型；正向可以越过任意给定下界（`FullMatch.cofinal`）。
3. x∈Q 当且仅当 x 是实数，且在取自 W 的某个真正 ZFC 秩层的普通有界 Lévy 扩张里，有 `Name_d`、`Fn_value_d` 的实际取值（`LevyValue`）。该层的滤子恰是上述同一 H 在相应偏序上的限制，不是独立的泛型。

## 为什么这一次能走到全长

* `OldGeneric` 用原 W 内稠密集和实际图包含定义 W 泛型。一个前缀滤子能由同一塔的有界切片读出，当且仅当能用 W 中一个支承和一张表读出，且支承的反坍缩在某个反坍缩后的有界 V 层中（`low_iff`）。反向取更高阶段，仅对 G 中的条件用 `Stage.contains`，再截表。由此得到环境内部的单一前缀谓词，不假定外部选择的阶段族本身在 M。
* `Agenda` 用 W、K 各自的坍缩双射，把所有 (下界、K 实数、全长条件、W 要求) 组成 M 中同一个可数集合。K 的实数空间非空用 KP 中的恒等函数证明。
* `FrontOrder` 把前缀编码成 (条件集、滤子)，序关系是条件集扩大且滤子精确限制。高度只作存在量词，避免由条件集唯一恢复高度。`RequestFamily` 在 M 中构造每项要求对应的前缀集合；上一批 `service` 证明它确实稠密。`schedule` 使用 M 自己的 DC 和 ω 得到实际有向集，不用外部可数枚举。
* `unite` 在 M 内取并。有向性保证每个已选前缀的限制不多不少。`full_generic` 把任意两个全长条件同时放到一个前缀；给定 p∈H 及 W 中在 p 下稠密的 E，用已处理 (p,E) 的前缀和精确限制命中 E。无需假定 λ̄ 正则。
* `read_late` 把任意有界限制所读的表提升到更晚已选前缀，`sound` 把读数送回同一塔。最后 `ordinary_names` 在相同的真 ZFC 秩层中把 W 表与真实强迫名称双向互换。

**范围**：这是 6.6 小壳内的全长同实结论，H 是构造出的匹配滤子。没有说 H 等于事先任取或另一地面上指定的泛型，也未把整个仅有限反射的 W 当作 ZFC。将这一结论用于 6.6 的具体对称项、同一原参数与比较回升，以及实际原 N 的新导出模型实现仍须分别证明。这不是完整 6.6、Hom*、4.4，亦非完整论文。

复编顺序：前缀 `UltimateL_WoodinIssue30`，接 Service，依次 OldGeneric、LowTable、RecognizeFront、Agenda、SelectTasks、FrontOrder、RequestFamily、Schedule、Unite、FullMatch、OrdinaryNames、ActualFullMatch。
