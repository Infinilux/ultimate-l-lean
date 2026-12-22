# Woodin 注 4.4 的证明思路与 Lean 验证范围

本包只含新增文件。设 Γ = Γ∞ 是环境模型中全体普遍贝尔实数集，N = L(Γ,ℝ)。目标是从 V = Ultimate-L 推出 N ⊨ AC，并推出 Γ ⊊ 𝒫(ℝ) ∩ N。**目前证明有条件，尚未得到无额外前提的 WoodinChoice。**

## 主证明路线

1. **先把实数定义出来。** 对 x ∈ ℝ，定理 2.7(1) 给出 D ∈ Γ，使 x ∈ HODᴸ⁽ᴰ˒ℝ⁾。将局部模型的 Θ 和 x 的定义码作为序数参数。Wadge 比较保证同 Θ 的候选给出相同的模型。于是 N 能用同一个参数 p = ⟨ℝ,Γ⟩ 和序数定义每个实数。这里使用原工程的 `RelativeCode.ob_of_capture`。
2. **再处理 Γ 的成员。** 对 A ∈ Γ，寻找 B ⊆ ℝ，使 A ∈ L(B,ℝ)，且 B 在某个 L(D,ℝ) 中可由实数和序数定义。用 `Local.transfer` 把 B 的局部定义转入 N。此时 ℝ、B 都属于 N 内部的 HOD[p]，由 `closure` 可在其中重建 L(B,ℝ)，从而 A 也能由 p 和序数定义。`choice_of_local` 只要求 B ⊆ ℝ，无须 B ∈ Γ。
3. **如何找到 B。** 在包含 A 的局部 AD 模型 K 中取 g = 𝒫(ℝ)ᴷ。若每个实数都能被某个 B ∈ g 的 HODᴸ⁽ᴮ˒ℝ⁾ 捕获，同 Θ 比较就让所有实数都属于 K 内的 OD[⟨ℝ,g⟩]。这与下一节的对角论证矛盾。故有实数 x 被所有这些 HOD 遗漏。用点态捕获找到 D，再用 `LocalRealBasis` 换成一个在 L(D,ℝ) 中可从实数与序数定义的捕获参数 B。由遗漏性，B ∉ L(A,ℝ)。在共同 AD 模型中作 Wadge 比较，得 A ∈ L(B,ℝ)。
4. **得到 AC。** 上一步适用于每个 A ∈ Γ。原工程对有限参数的编码把结论扩展到 N 中任意集合，再应用 YesMetaZFC 的 `ja_ob_zfc_l`。定理 `choice_of_ad_basis` 对应这条路线，仍需 `WoodinAD`、`WoodinPointwise` 和 `LocalRealBasis`。其中前两项分别来自定理 2.4(2) 的 AD 部分与定理 2.7(1)，第三项为另需证明的充分条件。

## AD 下的对角游戏

[游戏证明](../src/References/Woodin/UltimateL_WoodinRemarkGame.lean) 中的 `ad_missing` 已经在 ZF + AD 下证明 ∀p ∃x ∈ ℝ，x ∉ OD[p]。若结论失败，定义码给出一个从序数到实数的部分满射。取最短的序数域 κ，以实数编码策略，因而双方策略都可用 κ 中的指标表示。

规定 I 胜当且仅当某个与对局相容的 II 策略没有指标更小的相容 I 策略。若 II 在指标 i 有必胜策略，每个 I 的输入 x 都对应某个 j < i 的相容 I 策略。固定 i 和 j，对局唯一，故 j 就能唯一确定 x，违背 κ 的最小性。若 I 在指标 i 有必胜策略，把 II 的输入编码成一对实数 (y,z)。对固定 y，取两个不同的 z。相容的 II 策略指标必有一个小于 i，否则两盘都只能用同一对指标 (i,i)，与对局唯一性矛盾。于是 j < i 的指标也能部分满射到所有 y。两个分支都矛盾。

所有最小值和首个分歧位置都在模型内部取，未假定其自然数或序数从外部看是标准的。

## 放宽局部定义的统一性

[紧致性证明](../src/References/Woodin/UltimateL_WoodinRemarkFinite.lean) 允许各个 L(D,ℝ) 用不同的有界矩阵 φ 定义 OD 实数，即 x ∈ OD ↔ ∃B ⊆ ℝ φ(ω,ℝ,x,B)。

- `finite_definitions` 已证。假设每个相关局部模型都有这样的公式。如果没有有限列表覆盖全部模型，就可让任意有限批公式在同一个标记的种子处全部失败。用带一个参数的紧致性得到所有公式都失败的模型，与假设冲突。
- `representatives` 已证。固定 A，对列表中每个在包含 A 的局部模型里有效的公式，选一个这样的代表模型。有限次使用带标签的并集，得到同时包含所有代表参数和 A 的局部模型。
- `replay` 已证。若见证 B 属于 L(A,ℝ)，则任何包含 A 并认可相应定义的代表模型都可以重读这个有界见证，推出 x 属于该代表模型的 HOD。
- **组合已证。** `finite_local_generator` 在公共 AD 模型中用 `omitted` 选实数 x。若捕获 x 的 D 属于 L(A,ℝ)，则 D 也属于公共模型，违背遗漏性；由 `recover` 得 A ∈ L(D,ℝ)。在 L(D,ℝ) 中选出对 x 有效、可由 x 和序数定义的有界见证 B。若 B 属于 L(A,ℝ)，`replay` 会将同一个 x 放进预选代表模型的 HOD，再次违背遗漏性。再次应用 `recover` 得 A ∈ L(B,ℝ)，由 `choice_of_ad_finite` 得到 `WoodinChoice`。这里仍显式假设 `LocalDefinitions`、`RealParameterBasis`、`WoodinAD` 和 `WoodinPointwise`，没有证明无条件的注 4.4。

## 如何接入原工程

将压缩包解压至原工程根目录。三个 Lean 文件依赖原工程及其锁定版本的 YesMetaZFC。原有配置文件按要求未放入包内。在 lakefile.toml 的模块列表中，紧跟 `"UltimateL_WoodinRankCode",` 加入以下三行。

```toml
  "UltimateL_WoodinRemark44",
  "UltimateL_WoodinRemarkGame",
  "UltimateL_WoodinRemarkFinite",
```

在需要使用这些定理的文件中加入 `import UltimateL_WoodinRemarkFinite`，会传递导入前两份源码。在工程根目录运行 `lake --wfail build UltimateL_WoodinRemarkFinite`。三个文件已在接入后的原工程中通过编译。项目构建、CheckExternal 和布局检查均通过。所查定理只依赖 propext、Classical.choice 和 Quot.sound。定理签名中作为参数出现的前提仍须另行证明。

## 原文与其他证明路线

[原文第 33 页](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=33)引用[第 29 页定理 2.7](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=29)。[证明文件](../src/References/Woodin/UltimateL_WoodinRemark44.lean)使用命名空间 `UltimateL.Intro.Remark44`。

## 严格包含

`strict` 在满足 ZFC 和 V = Ultimate-L 的任意模型中，以定理 2.7(1) 的句子为输入，给出 Γ∞ ⊊ 𝒫(ℝ) ∩ L(Γ∞,ℝ)，包括一个非普遍贝尔集的存在性证明。`separation_derivation` 将定理 2.7(1) 的一阶推导转成 ¬traceSentence 的一阶推导。两者均无需 §3.7 或超紧基数，也没有在这里证明定理 2.7(1)。

## 选择公理

令 N = L(Γ∞,ℝ)。`choice_iff_one_parameter` 证明 N 满足 AC 当且仅当存在固定的 B ∈ Γ∞，使 N 中每个 E ∈ Γ∞ 均可由 ⟨Γ∞,B⟩ 与序数定义。正向压缩 Γ∞ 的内部枚举，反向把单参数编码延伸到 N 的任意集合，再在 N 中构造选择集。

`Local.transfer` 用 Θ 和序数代码定位局部定义，并检查输出属于被选模型。`closure` 在固定参数的相对 HOD 中重建局部 Jensen 模型。`woodinChoice` 给出原有类型 WoodinChoice，仍有三个显式前提。

- WoodinPointwise，即定理 2.7(1)。
- WoodinTheta，即同 Θ 的局部模型有相同论域。已有 WoodinAD.theta 可从单参数决定性推出它。
- LocalCofinality 是本次提出的充分条件，尚未证明。对每个 A ∈ Γ∞，须找到 B ∈ Γ∞ 使 A ∈ L(B,ℝ)，并且 B 在某个 L(D,ℝ) 中可由一个实数和序数定义，其中 D ∈ Γ∞。定理 2.7 的字面陈述没有提供这个条件。

可运行 `lake --wfail build UltimateL_WoodinRemark44`。文件末尾检查六个导出定理对公理的依赖，并在出现 sorryAx 时拒绝通过。

## 如何证明共尾性

`missing_below` 在每个 L(A,ℝ) 中使用其自身的实数幂集作为参数族。若这个族涵盖每个实数的 HOD 捕获，Θ 比较就能从同一参数定义所有实数。由此得到的尾部染色给出一个非普遍贝尔实集，与定理 2.4(1) 的闭包结论冲突。选取遗漏的实数 x 后，任何捕获它的 B 都不在 L(A,ℝ) 中。Wadge 比较于是给出 A ∈ L(B,ℝ)。

`choice_of_basis` 消去了单独的 Θ 比较和共尾性前提。这条路线的三个输入是定理 2.4(1) 的 `UBClosure`、定理 2.7(1) 的 `WoodinPointwise`，以及 `LocalRealBasis`。第三项要求在单个 L(D,ℝ) 内，对每个 HOD 实数 x，能用一个从实数和序数可定义的 B 捕获 x。三项都作为参数传入。

`Bounded.choice` 给出另一条路线，将第三项换成 `Bounded.LocalTests`。对固定背景要求有一条共同的有界公式 φ(ω,ℝ,x,B)，在每个相应模型中，存在实集 B 满足 φ 当且仅当 x 为 OD，并允许选取 OD(x) 的见证。两次有界公式绝对性将此见证带到 L(B,ℝ)。这里尚未构造这样的统一公式。可参照 [Sargsyan 定理 3.6](https://arxiv.org/pdf/1206.2712#page=37) 与 [Goldberg–Hathaway 第 6 节和第 9 节](https://arxiv.org/pdf/2505.01393#page=19)。这些资料不直接提供本工程的 Lean 实现。

## YesMetaZFC 核对

`choice_of_ob` 已接入 [ja_ob_zfc_l](https://github.com/lanxinge/YesMetaZFC/blob/fdf328e5e071457225cbe981b98f7091b7e341b5/YesMetaZFC/SetTheory/InnerModel/Relative/SingletonOrdinal.lean#L89)。另一个可用判据 `la_wellordered_seed_choice_l` 要求模型内部有从种子到序数的单射。外部 V 中的枚举无法直接填入它的参数。库中 `hod_sigma_complexity_l` 对象是集合论 Lévy 层级的 Σ₂ 公式，和对实数集作存在量化的 Σ²₁ 有区别。
