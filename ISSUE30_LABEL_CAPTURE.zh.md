# Issue 30：只坍缩一个指定位置，下降它的实标签

**已在 Lean 4.36.0 验证**，入口 `issue30_label_capture`。与纸面“先证投影完美分裂再界初段码”不同，这段只为单个位置取坍缩，不假定两个独立泛型恰好匹配。不是完整的 Zhu 7、Steel 4.2 或 Remark 4.4。

## 准确结论和范围

任意一阶模型 M⊨ZFC、N⊨ZF，k:M→N 为满成员单射（每个旧集合的像没有额外成员），不要求 k 初等。M 有 ω、有限词空间 L、树 S、实数 h、**任意**序数 ξ。M 满足 `Issue30Typed`、`Issue30Closed` 和 `Issue30Fence`；最后一项在前批中已由原地面好树推出，并能沿满成员单射提升。若在 N 中有 k(S) 在 k(h) 上的真实图表、一个内部枚举证明该图表某槽位的序位是 k(ξ)、该槽位实标签为 y，则存在 M 的实数 z，使 k(z)=y。

不要求 M 已有 ξ+1 的可数表示，不要求 S 大小受某不可达限制，不要求 N 中所有新图表良基或可比较，不要求任一模型外部可数、外部良基或 ω 标准。这里的 N 是局部上模型的记号，不等于已实现了项目中的原始 N=L(A,ℝ)。

## 证明链和不可省的检查

1. `Seek` 至 `WitnessDown`：用有限行约束同步同一输入 h 和目标旧实标签，或指定的可数初段演示。若旧地面没有分支，用 DC 取无穷链的逆否和关系降秩排除上模型的见证。另起一棵普通树的假设不在入口里。
2. `IndexMatch` 至 `CountableRank`：对 M 已有的可数初段表示，沿互逆对齐重建到末项的内部枚举；由此 ξ+1 在 M 可数时，有 N 的图表命中该位置就有 M 的图表命中该位置。标签唯一性由旧栅栏推出，而非任意选择图表编号相等。
3. `AtomicReflection`、`SameSquare`：任取 N 对像偏序的泛型 G，用同一个 G 的原像 K 作下方泛型。在 N 内对名字比较中的失配取极小者，证明原子强迫的双向对应；据此给出 M[K]→N[G] 满成员单射，所有旧 check 值相容。没有从不相关的两个扩张假设一个共同上界。
4. `RankDigit`、`CollapseReads`、`CaptureCountable`：在 M 取 (ξ+1) 的有限词坍缩。对每份这样的 G，M[K] 可重建同位置图表，其标签提升到 N[G] 后由栅栏等于原 y 的 check。M 内的“某条件可能读到此数字”是一阶公式，**含 check 所用条件与强制该数字的条件的共同加强**。若 N 外部可数，每个可能数字可选一份经过其见证加强之像的 G，故只能等于 y 的该位；反向由真值引理。一次分离给出整个旧实数。不同数字可各取 G，不要求一个 G 同时包含所有提议条件。
5. `PairHulls`、`CaptureLabel`：同步作两个可数初等子结构，下壳恰是上壳沿 k 的逆像，故限制后的映射仍满成员。将上面的一阶性质、参数和 y 送入壳，得到结果后送回，删除外部可数性。

## 还没证明

命题给的是 **y∈ran(k)**。已有 `issue30_old_label_down` 可使旧图表命中同一标签和同一自然数槽位；这不自动证明该旧槽位在旧图表仍位于 ξ，尤其在 M 里 ξ 不可数时不可能。后续若要保留“同一位置”，必须先说明何处 ξ 已可数，或证明源结构在该处能恢复相应初段，不能用槽位相同代替序位相同。原项目所需真实 S、最小固定测试、相容塔/小壳上的点值传递和原 N 的实现亦非此处结论。

按顺序用同前缀 `UltimateL_WoodinIssue30` 编译：

Seek Denied SeekStream WitnessDown IndexMatch FrameImage ChartImage PresentedRank CountableRank AtomicReflection SameSquare RankDigit CollapseReads CaptureCountable PairHulls CaptureLabel
