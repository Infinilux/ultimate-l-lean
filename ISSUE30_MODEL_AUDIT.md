# Issue #30：固定公式与模型范围独立审计

**结论。** 固定原 x、f、g 与 decode 的编译正确，外部可数性未混入对象公式。未发现现有编译或负 trace 下游需要改代码。必须区分两个输入：现成 `ghSTFixedInstance` 的参数范围比固定实参的 Σ²₁ 反射更宽；只交付后者时，直接走 `GhMarkedSCSBasis`。只证明外部良基的可数模型则两条路径都不能据此接通。

范围：`woodin44-item4-marked-scs` 工作分支快照，另核对下游 `faec7d5` 的 `UltimateL_WoodinIssue30Downstream.lean`。所引文件均以本快照为准，末尾给出识别哈希。没有审定逆导出模型、Zhu 引理 7、Woodin 反射定理的证明，也未把任何一项当作新增公理。

## 1. 定义和参数逐项核对

- `UltimateL_WoodinRankCode.lean:16–19`：decode 是一个固定的自由闭合二槽公式，槽 1 是序数码 q，最新槽是候选 y。`UltimateL_WoodinHCNameQuery.lean:122–140` 的 `gh_raw_od_m` 在被检结构中存在量化 q，继而对每个 y 核对原公式与 y、x 同成员的等价。全域唯一性不是只核 x 本身。原 q 无需成为反射参数，新图可用新的内部 q；不能随意更换原公式。
- `UltimateL_WoodinGHTraceSyntax.lean:15–49`、`GHTraceReal:14–53`：HC 行为 [x,ω,f,g]。五项中间行为 [x,x,ω,f,g]，取 [1,2,3,4]；四实数行为 [x,x,f,g]，由三槽 [x,f,g] 按 [0,0,1,2] 重命名而来。没有把 f、g 对调或添入额外实数。`gh_trace_real_truth_dc` 以内部 ZF、DC、真实 Baire 和索引以及 x∈R、E⊆R 为条件，等价于原 `GhTraceGraph`。不必使用有外部扩张模型的另一个版本。`GHVoteRootCoherence:123–139` 进一步解释内生坍缩：无实数降链配合**内部** DC 给内部良基关系，不是外部良基性。
- YesMetaZFC `InnerModel/Relative/RealTemplateSyntax.lean:11–60,78–104`：`holds` 读 E；实数量词分别编译为有界于 R 的存在及全称量词；`bounded` 构造子自带自由闭合及 Δ₀ 证据，不能藏入无界量词。`GHMarkedCarrierReflection:21–36` 与 `GHParameterSigma:29–52` 给出单一矩阵，压入 E 后按 [E,R,x,f,g] 排列。其语义为

      E ⊆ R ∧ Rt_truth_d E R (ghTraceReal decode decode_closed) [x,f,g].

  外层仅有一个无界存在量词 ∃E；形式上是带 R、x、f、g 的集合论 Σ₁ 公式，按实数集见证记作固定 Σ²₁ 测试。不是说整个普遍闭包、自然前提或 `ghSTFixedInstance` 这条蕴涵本身也是 Σ₁。E 不是常量，R 是本模型自己的 Baire 空间。
- `GHParameterQuotient:22–28` 和 `GHParameterUniverse:36–84` 以真实商的相等、成员两种 SCS 关系收集传递载体之并 U，证明 U 传递且 R、x、f、g 都是 U 的元素。`GHSteelTrangParameterCarrier:79–88` 的空种子载体也验证 R 和所有实数可作参数。这不要求把原 E 预先放进 U。`GHParameterSigma:55–70` 用有界绝对性处理 U 中的同一矩阵；`GHUnionMartin:34–55` 在内部 AD、DC 下把 U 的实数集认成 `GhTwoSuslin`，不是只要求一个外部正树。

## 2. 真正可用的前件和出口

在此快照中，`Woodin44-4-1-1-A1-A2-Verified-Lean.zip` 下 `src/UltimateL_WoodinGHInfinitarySources.lean:16–18` 给 `GhLocalADPlus`，`GHTracedScaleSource:37–38` 给 `gh_traced_local_ad_plus_checked`。没有把讨论中的简写 `PrincipalADPlus` 当成已存在的同名 Lean 声明。`STTraceAntecedent:21–63` 逐项核为

    M.Models ZFAD ∧ M.SatisfiesSentence ghSTNaturalSentence
      ↔ GhLocalADPlus Z R ∧ GhPowerGenerated R

这里有给定的 Baire 表示。AD 在基础理论中，其余自然前提含内部完整 DC、每个本地实数集的序数码与固定读法、Θ 以下非空字母表上的连续原像决定性，以及从**本模型**实数幂集的生成条件。不能用外层幂集代替。`gh_trace_st_natural` 从实际 trace 和 UB 种子提取这些条件。

**范围差异与最小修复：**

1. `STFixedInstance:20–31,82–101` 的 `GhSTDown` 对每一个 U 内四元组 a,b,c,d 全称量化。只取 a=R、b=x、c=f、d=g 的证明，不能直接交给 `pr : Derives ZFAD ghSTFixedInstance`。对任意四元组时，第一参数甚至未必是实数空间。若已有全范围推导，原路可用。
2. 对实际固定实例，无需补强到所有四元组。`GHSteelTrangRealHull:108–130` 的 `GhMarkedSCSBasis` 只需从任一满足原测试的 E⊆R 得到某个同参 E′ 通过同一测试并有 `GhTwoSuslin`。在所有所需的 `GhTraced` 相对模型中给这个实例，即可交给 `gh_separation_of_marked_scs_martin` 与 `gh_martin_relative_scs`。其中 `gh_marked_scs_basis_of_all` 的“所有集合都有双树”是更强的条件，不能无前提调用。
3. `UltimateL_WoodinIssue30Downstream.lean:14–28` 的输入已经是对象语言的负 trace 推导，之后用健全性。此处不需要利用可数性，仍须保留 `TraceTests` 和推论 3.9 的原一致性前件。

## 3. 可数性不是标准性，更不是外部良基

`GhTraced`（`GHTraceHeight:19–26`）先取任意 `V : Structure.{0}`、`C : V.Models ZFC` 和外部满射 `e : Nat → V.Domain`，再取其内部真类 Woodin、trace 和 UB 种子。所得 N 为外部子类型，故通过注入也外部可数。没有要求 N 或 V 的成员关系在元理论中良基。尤其：

- `Structure.{0}` 是 Lean 宇宙大小限制，不是可数性。`M.Models` 是外延性和各标准公理句的语义成立；内部基础公理不保证外部成员关系良基。不能把外部枚举当成 M 内的集合图、把 M 的 ω 当成 Lean 的 Nat，或把外部可数序列直接装进 M。
- `UltimateL_Intro_RankSimultaneous.lean:103–117` 从任一原模型经紧致性和 `countable_env_l` 产生一个外部可数且标准一阶闭句理论相同的模型；不提供外部传递坍缩。`GHSelectionGap:36–50,82–86` 使用的是该范围。若上游只处理可数传递模型、外部良基模型或 ω-标准模型，需要另证适用于一般可数模型的转移，或在对象理论内直接给推导。不能由完备性自动升级。
- 可检验的分界例子：只要 ZFAD 有模型，为新增常元 c 加入“c 是内部自然数”和对每个标准 n 的“n<c”，每个有限子集都可满足。紧致性后取含 c 的可数初等子模型，仍有非标准 c；从 c 在外部逐次取前驱得到外部无限降链。这不违背模型内部的基础公理。

## 4. 独立 Lean 核验

`UltimateL_WoodinIssue30ScopeAudit.lean` 在 Lean 4.36.0、`-DwarningAsError=true` 下以已有依赖通过，日志为同名 `.log`。九个定理的公理名单均为 propext、Classical.choice、Quot.sound 的子集。不是整仓冷编译。

- `zfad_derivation_iff_countable` 对任意闭句 s 证明：`Derives ZFAD s` 当且仅当每个外部可数的 ZFAD 模型都满足 s。证明用 YesMetaZFC `ProjectReflection.lean:27–44` 的带环境可数反射和 `ProjectCompleteness.lean:15–22` 的完备性；不存在外部良基前件。
- `body_delta`、`body_closed`、`matrix_iff`、`one_realset_iff` 独立重建槽位。`fixed_format`、`fixed_goal_iff`、`fixed_graph_iff` 直接实例化原 `ghTraceReal decode decode_closed`、`GhFixedGoal` 和 `GhTraceGraph`，核对语义，不主张另写的矩阵与宏展开的字面语法相同。`traced_countable` 在原 `GhTraced` 的范围证明相对模型外部可数。

快照 SHA-256 前 16 位：STFixedInstance `1935502ef84b26e4`，STTraceAntecedent `82a5628e91dcf643`，GHParameterSigma `8b6f63d4db8e4260`，GHSteelTrangRealHull `fde0acb0f951b6b5`，GHSteelTrangParameterCarrier `155abdd4ea6f3a5a`，Issue30Downstream `d2d08fb63597ff4a`。省略的源码名前缀均为 `UltimateL_Woodin`。本审计没有证明反射实例本身。
