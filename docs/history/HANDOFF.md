> 历史记录，保留当时的判断。当前证明范围见[证明路线](../PROOF_MAP.md)。

# 剩余外部证明的交接

当前真正待补的是两项证明：§3.4 可数塔反向包含，以及 Woodin §2.7(1) 点态捕获。完整塔反向包含已有独立证明 `full_steel`（见下文），不再列为开放义务。不要改原有定义，也不要把目标加入公理集。仓库文件名采用下划线，Lean 名字空间仍用点。以下命令可直接打印含隐参的实际接口。

本版已完成外部良基基模型上完整塔的 §3.4 强迫等式。新增结果和开放条件请先读 [EXTERNAL_PROGRESS.md](EXTERNAL_PROGRESS.md)。实际 Lean 类型见 [CheckExternal.log](../../verification/CheckExternal.log)。

## 一、§3.4 可数塔反向包含

优先阅读 [测度系统比较及剩余证明](COUNTABLE_STEEL.md)。本轮已在 `UltimateL.Sealing.Measure` 中完成旧迹、旧函数近似、整列双向比较和表示恢复。后续优先攻克 `GroundSound` 的有限轨道映射。`UltimateL_SteelRQProjection.lean` 已证明：两个极大滤子之间的 `Projects` 等价于 `Ed_push_d`，在有限词空间和前缀图条件下等价于 `Rq_project_at_d`，且相邻投影可沿任意有限链复合。仍未证明从固定支撑 `X` 与自映射 `p` 构造有限词空间上的轨道图，并将全部推前测度收集为一个内部 RQ 测度池。已有的 `branch_iff` 只处理公式编码。不要把它读成共同分支与无下降列的等价性。

要证强迫扩张中的每个普遍贝尔实数集都属于原集合的塔像，即 Γ∞ᴶ ⊆ j(Γ∞)。正向是另一件事。

| 适用范围 | 交付的 Lean 类型 | 接入点 |
| --- | --- | --- |
| 外部良基 | `WFSteel.countable`；完整塔字段已由 `full_steel` 提供 | [WellFoundedSealing](../../src/Paper/Section3/UltimateL_WellFoundedSealing.lean) 的 `theorem34_wf` |
| 任意一阶模型 | 可数塔 `TowerTests.countable` 合取的 Steel 右项；完整塔 Steel 右项已有 `full_steel` | [WoodinSealing](../../src/Paper/Section3/UltimateL_WoodinSealing.lean) 的 `TowerTests`；§3.7 只用 `TraceTests.steel` |

* 可数塔 Q<δ：`WFSteel.countable` 的结论是 `SteelInclusion c.C s.order s.generic a (w := c.w) R Γ`。见 [CountableSealing](../../src/Paper/Section3/UltimateL_CountableSealing.lean)。
* 完整塔 P<δ：这一项已有更强的证明。`UltimateL_SteelFullProof.lean` 中的 `full_steel` 直接构造 `FullSteel c.C order g c.omega rank carrier a R Γ`，只需 `SupercompactAt` 与 `TopGamma`，不要求外部良基性，也不依赖 `TowerTreeSelection`。因此 `WFSteel.full` 可由它直接提供；不要把完整塔再列为待证义务。

`Context` 已含外部可数、ZFC、超紧 δ 和真类 Woodin；外部可数不代表外部良基。若只能给良基版本，请明确标注。良基版正向已有 `remark35_wf`，§3.7 另需匹配坍缩与弱封闭。一般版仍需相应的可数塔 Steel 证明；极大性是独立输入，不属于反向包含本身。已新增 `CountableTowerTreeSelection` 与 `countable_steel_of_selection`，把充分条件精确限制到可数塔实例；这只是把开放义务收窄并显式化，**并未证明该选择性质**。另有连续归约路线，见 `countable_wadge` 与 `steel_of_ground_cofinal`。若走这条路线，须证明归约的存在。

## 二、Woodin 2.7(1) 点态捕获

首选交付 `d : Derives ultimateZFC pointwiseSentence`；等价地交付 `WoodinPointwise`，由 [pointwise_iff_derives](../../src/Support/Descriptive/UltimateL_Intro_PointwiseSentence.lean) 双向转换。

[Capture](../../src/Support/Descriptive/UltimateL_Intro_Capture.lean) 中的 `RealCapture Z R Γ x` 要求对**每个**实数 x 找到 A ∈ Γ，使 x ∈ HODᴸ⁽ᴬ˒ᴿ⁾。A 可依赖 x。不能额外假定超紧、外部良基、标准 ω，或把 x 当参数加入无参数 Σ₂ 反射。只证传递模型情形不足以调用此等价。

`pointwise_of_coded_descent` 已接通条件推导。若走此路线，需为反射初段中的非可构造实数证明 `CodedDescent`。

## 验证与接入

`.github/workflows/lean-ci.yml` 在该分支 push、面向 `main` 的 pull request 及手动触发时，依次执行 `lake update`、默认库构建、`ExternalProofs` 构建和 `CheckExternal.lean`。这提供自动验证入口；只有 GitHub Actions 实际运行成功后才能报告构建通过。

在仓库根目录执行（首次构建先执行 `lake update`）：

```sh
lake --wfail build
lake --wfail build ExternalProofs
lake env lean -DwarningAsError=true CheckExternal.lean
lake env lean -DwarningAsError=true --stdin <<'LEAN'
import UltimateL
open YesMetaZFC.SetTheory
open Definitional.Project
open UltimateL.Intro UltimateL.Sealing
#print WFSteel
#print TraceTests
#check theorem34_wf
#check theorem37_wf
#check pointwise_iff_derives
#check cor38_of_pointwise
#check cor39_of_pointwise
example (tests : TraceTests.{0}) (d : Derives ultimateZFC pointwiseSentence) :
    Derives ultimateZFC (negative supercompactSentence) :=
  cor38_of_pointwise tests.inputs (pointwise_iff_derives.mpr d)
LEAN
```

新文件先用 `lake env lean -DwarningAsError=true External.lean` 检查，再对新定理做 `#print axioms` 并检查其类型中是否仍有外部前提。上面的 `example` 只演示条件接入；§3.9 还需要 `Consistent conjectureTheory` 才能推出不存在可证明的候选类。


## Latest GroundSound work: finite orbit algebra

`UltimateL_SteelOrbitAlgebra.lean` proves the abstract prefix pushforward identity for finite orbit words and converts adjacent Steel `Projects` relations into `Ed_push_d` equations. It also composes these equations across standard finite distances.

Do not overstate this as the RQ pool construction. The outstanding issue is internalization over the model's own `omega` (which may be nonstandard) and coding the entire finite-orbit family as one internal function. The next mathematical target is an internal recursion theorem for the graph `n -> p^n`, together with the label map from each real's finite prefix to the unique `Q`-label and then to its measure in `G`.
