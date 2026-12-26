# 注 4.4 第③项：局部 AD⁺ 的两项来源

本次接续 [∞-Borel 增量](GH_ITEM3_INFINITY_BOREL.md)。该增量列出的两个显式来源现已证明，原条件定理仍保留。第④项（固定测试见证降为 Suslin/co-Suslin）不在此结论中。

## 可直接导入的结果

在 `UltimateL.Intro.RankMarker` 下导入 [UltimateL_WoodinGHTracedScaleSource](../src/References/Woodin/UltimateL_WoodinGHTracedScaleSource.lean)：

```lean
import UltimateL_WoodinGHTracedScaleSource
open UltimateL.Intro.RankMarker

#check gh_ub_scale
#check gh_traced_scale_source
#check gh_traced_rank_source
#check gh_traced_infinity_borel_checked
#check gh_traced_local_ad_plus_checked
#print axioms gh_traced_local_ad_plus_checked
```

- `gh_ub_scale`：在外部可数的 ZFC 模型、有真类多个 Woodin 基数的原背景中，对任意 UB 实数集 B 构造 `GhIndividuallyUBScale`。它包含实际标度向量函数、极限条件和每一坐标上 UB 的比较行，不使用 trace。
- `gh_traced_scale_source : GhTracedScaleSource` 与 [`gh_traced_rank_source : GhTracedRankSource`](../src/References/Woodin/UltimateL_WoodinGHTracedRankSource.lean) 分别消去原来两个额外前提。
- `gh_traced_infinity_borel_checked`：在指定的 L(A,ℝ) 内，每个实数集都有项目定义的 ∞-Borel 码。
- `gh_traced_local_ad_plus_checked : GhTraced fun Z R => GhLocalADPlus Z R`：将上述两条已证明的来源传给原来的 `gh_traced_local_ad_plus`。保持 [GhTraced](../src/References/Woodin/UltimateL_WoodinGHTraceHeight.lean) 要求的可数 ZFC 模型、真类多个 Woodin、trace、实数空间、UB 种子及其实际相对模型。结论是 [GhLocalADPlus](../src/References/Woodin/UltimateL_WoodinGHInfinitarySources.lean) 的 AD、各实数集的 ∞-Borel 码、DC 和各非空 α<Θ 上连续拉回的序数博弈决定性。没有引入外部良基性或标准 ω 假设。

## 证明路径

**实际的 UB 标度。** 参考 J. Steel, [The Derived Model Theorem, §4，特别是 4.3、4.5、4.6](https://math.berkeley.edu/~steel/papers/dm.pdf#page=21)。原项目的单坐标比较与任意有限前缀的字典序比较不直接等同；这里追踪的是原单坐标公式本身。

1. [固定树的构造](../src/References/Woodin/UltimateL_WoodinGHUBFixedPresentation.lean)从给定 B 的正反树取得同一可数测度池，选取 B 的补集的弱齐次表示。仅将已有 `OrdinaryMeasures.absorbed_pair` 的可见性改为公开，证明正文不变。在塔高度以上选择两个更大的 Woodin，分别承载序数商及字母表。[MSBuild](../src/References/Woodin/UltimateL_WoodinGHUBMSBuild.lean) 在此字母表上造真正的编号互补树。
2. 在地面 M、塔目标 N、塔扩张 D 之间，区分常值嵌入 j:M→N、坍塌 i:N→D 与核对映射 e:M→D。[代表转置](../src/References/Woodin/UltimateL_WoodinGHUBTowerTranspose.lean)用一张内部商图和一个公共条件对齐测度一集上的函数；[商标签](../src/References/Woodin/UltimateL_WoodinGHUBQuotientFixed.lean)用 D 内的关系和最小反例给出真正的序数相等。[RK 投影](../src/References/Woodin/UltimateL_WoodinGHUBRKLabels.lean)证明前缀复合后这些标签仍然对齐，再由[有限候选和节点](../src/References/Woodin/UltimateL_WoodinGHUBMSRKTree.lean)得到特选树 S 的 i(j S)=e S。没有假定任意 Suslin 树固定。
3. [Baire 证书](../src/References/Woodin/UltimateL_WoodinGHUBTowerCertificate.lean)先针对小拓扑构造决定比较公式的开集。若无法给出证书，则可得到一个由错误点构成的实际平稳塔条件。利用 j″ 的支撑而非整族的 j 像，取回相对完整地面模型的旧泛型；两边在公共扩张读到同一实数，最左分支的比较给出矛盾。[拓扑截断](../src/References/Woodin/UltimateL_WoodinGHUBTopologyCut.lean)用收集公理统一界定潜在反例的秩，因而得到完整的 UB 性，不是假定某个有界版的树与拓扑等价。
4. [固定树到标度](../src/References/Woodin/UltimateL_WoodinGHUBFixedScale.lean)汇合所有坐标，得到原来的逐坐标标度。

**实际的序数博弈决定性。** [TraceDC](../src/References/Woodin/UltimateL_WoodinGHTraceDC.lean)利用 UB 行的可数合并、相对构造层上的参数解码和沿内部 ω 的确定性重放，证明这个特定 L(Γ,ℝ) 的 DC，而不是从一般 DCℝ 直接推全 DC。[OrdinalGameDetermined](../src/References/Woodin/UltimateL_WoodinGHOrdinalGameDetermined.lean)在 ZF + AD + DC 中从两侧 Suslin 表示构造完备度超过给定字母表的测度、连续读取时刻和安全博弈。I 方按引导策略构造整条分支；II 方在每个有限原历史投票，并沿真实输出用联合完备性反驳任何正分支。通过原有的秩检验等价和策略下降得到局部结论。

## 基线与复验

- 私有 `references` 基线 `1053760`，叠加 `Woodin44-Item3-InfinityBorel.zip` 的 21 个源文件及注册；本次后续证明新增 52 个 Lean 源文件，已有 `UltimateL_WoodinOrdinaryMeasures.lean` 只去掉一个 `private`。所有新模块均登记在 `lakefile.toml`、`ExternalProofs.lean` 和 `CheckExternal.lean` 中。
- Lean 4.36.0，YesMetaZFC 固定版本 `fdf328e5e071457225cbe981b98f7091b7e341b5`。按依赖顺序直接运行 Lean，参数 `-j2 -DwarningAsError=true`，复用未变依赖的已编译缓存。单模块记录与入口回归分开。没有把这一过程称为全新 Lake CI。
- [完整类型与公理输出](../verification/GH_ITEM3_CHECKED.log)和[对应的检查代码](../verification/GH_ITEM3_CHECKED.lean.txt)。顶层结果只依赖 `propext`、`Classical.choice`、`Quot.sound`。公理审计不替代显式参数审计，故同时打印了定义及最终类型。
- 在已配置依赖的仓库根目录复验：

```sh
python3 scripts/check_layout.py
lake --wfail build ExternalProofs
lake env lean -DwarningAsError=true CheckExternal.lean
cp verification/GH_ITEM3_CHECKED.lean.txt Item3Audit.lean
lake env lean -DwarningAsError=true Item3Audit.lean
```

## Archive integration provenance

The verified proof source was recovered from commit [37780e](https://github.com/Infinilux/ultimate-l-lean/commit/37780e), ZIP SHA256 `7d48b9df6ef4fa66d78579fd7aed6740558d3615310c4f12307a8daf9429e92e`; the 2304-target regression comes from [c37695d](https://github.com/Infinilux/ultimate-l-lean/commit/c37695d), ZIP SHA256 `6bf69ed357f4bd0c9ad51a8b69fb438141e88624fb3e4a6bd68870ab99bf8827`. After prior archived Larson steps 2/3 are integrated, 65 sources were unique, eight were byte-equivalent existing modules, and OrdinaryMeasures only needs the verified public visibility change. The historic regression is not a full CI on the newer union.

Independent local strict replay of 65 new modules and the visibility change all succeeded (66/66), and the combined exact Larson and local AD+ endpoints import together with only the standard three axioms: [replay log](../verification/GH_ITEM3_COMBINED_REPLAY.log). Full cold GitHub CI remains unavailable because Actions jobs did not start due to account billing/spending-limit restrictions.
