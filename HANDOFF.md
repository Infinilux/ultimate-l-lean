# 两项外部证明的交接

目标是补上下面两个**证明**，不改原有定义，不把目标加进公理集。仓库文件名采用下划线，Lean 名字空间仍用点。以下命令可直接打印含隐参的实际接口。

## 一、§3.4 反向包含

要证强迫扩张中的每个普遍贝尔实数集都属于原集合的塔像，即 Γ∞ᴶ ⊆ j(Γ∞)。正向是另一件事。

| 适用范围 | 交付的 Lean 类型 | 接入点 |
| --- | --- | --- |
| 外部良基 | `WFSteel.{u}`，两字段都要 | [WellFoundedSealing](UltimateL_WellFoundedSealing.lean) 的 `theorem34_wf` |
| 任意一阶模型 | 以下两字段的类型，各去掉 `WellFounded c.M.mem →` | [WoodinSealing](UltimateL_WoodinSealing.lean) 的 `TowerTests` 两个合取的右项；§3.7 只用 `TraceTests.steel` |

* 可数塔 Q<δ：`WFSteel.countable` 的结论是 `SteelInclusion c.C s.order s.generic a (w := c.w) R Γ`。见 [CountableSealing](UltimateL_CountableSealing.lean)。
* 完整塔 P<δ：这一项已有更强的证明。`UltimateL_SteelFullProof.lean` 中的 `full_steel` 直接构造 `FullSteel c.C order g c.omega rank carrier a R Γ`，只需 `SupercompactAt` 与 `TopGamma`，不要求外部良基性，也不依赖 `TowerTreeSelection`。因此 `WFSteel.full` 可由它直接提供；不要把完整塔再列为待证义务。

`Context` 已含外部可数、ZFC、超紧 δ 和真类 Woodin；外部可数不代表外部良基。若只能给良基版本，请明确标注。良基版正向已有 `remark35_wf`，§3.7 另需匹配坍缩与弱封闭。一般版另需相应的极大性等输入，这些都不是反向包含的交付范围。

## 二、Woodin 2.7(1) 点态捕获

首选交付 `d : Derives ultimateZFC pointwiseSentence`；等价地交付 `WoodinPointwise`，由 [pointwise_iff_derives](UltimateL_Intro_PointwiseSentence.lean) 双向转换。

[Capture](UltimateL_Intro_Capture.lean) 中的 `RealCapture Z R Γ x` 要求对**每个**实数 x 找到 A ∈ Γ，使 x ∈ HODᴸ⁽ᴬ˒ᴿ⁾。A 可依赖 x。不能额外假定超紧、外部良基、标准 ω，或把 x 当参数加入无参数 Σ₂ 反射。只证传递模型情形不足以调用此等价。

## 验证与接入

在仓库根目录执行（首次构建先执行 `lake update`）：

```sh
lake --wfail build
lake --wfail build ExternalProofs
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
