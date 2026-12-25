# Issue 30：在 ξ+1 的坍缩中读位，保留同一个最小成功见证

## 为何更换读法

旧模型可能认为 ξ 不可数，故“标签是旧实数”本身不能推出旧模型已有序位 ξ 的可数图表。这里不作这个推断。改用一个新的**固定一阶公式**读同一组旧参数：[p,S,x,f,g]。它不把 ξ、B、任何图表或外部泛型作为自由参数，不改变 `GhFixedGoal`、原来的 f,g 或 decode。

对已给 S,h,ξ，`Issue30Virtual` 说 z 是本模型的一个实数；存在 ξ+1 的有限词坍缩偏序，所有 d,i 满足：

    z(d)=i  ⇔  在该坍缩中某条件能使同一 ξ 的实际图表标签的 d 位为 i。

右边使用 `Issue30CanDigit`，有真正的共同加强条件和同一组 check 名。关系是**整个图**相等，不是为同一个正位任选条件后忽略反面。没有假设所有可能值在一般情况下都组成实数；以下两种情况证明它们确实组成唯一的旧实。

## 已验结论

* `issue30_virtual_actual`：在任意 ZF 模型中，若有旧栅栏和实际图表在 ξ 命中 z，则坍缩读法给出且只给出 z。在坍缩后提升原图表，由栅栏排除相反举证；对原位用真值引理。该方向不需要选择公理；适用于原 D 的 pointed 扩张。
* `issue30_virtual_capture`：M⊨ZFC、N⊨ZF、k:M→N 满成员。M 有旧 S 的 typed、closed、fence，实数 h 和序数 ξ。在 N 中 k(S) 的 k(h) 图表在 k(ξ) 命中 y，则 M 中有 z，k(z)=y，且 M 之坍缩读法给出且只给出 z。利用前批的同一泛型拉回、按位识别和双壳去除外部可数。**不要求 M 有序位 ξ 的真实图表。**
* `issue30_rank_prefix` 真正限制内部枚举至每个 η+1，η<ξ；`issue30_capture_segment` 用一份上端命中同时推出所有 η≤ξ 的精确读法。没有要求各位置的外部等式可拼成模型内函数。
* `issue30_virtual_win` 在原 pointed 扩张中将真图表的 `Issue30Win` 变为坍缩读法的胜出。同一 ξ 和同一 B；每个更小 η 上对所有旧 D 的失败均保留，因为 η 上所有标签等价，而非只知正向存在。无需比较 >ξ 的位置。
* `issue30_force_win_from_hits`：对于任意 q≤p，只要有**一份**经过 q 的泛型使目标胜出，就得到 p 强制。若 p 不强制，正规性给一个迫否定的 q；仅对该 q 选泛型便矛盾。这条带实际旧名和滤子名，不要求任意两份已选扩张自动可比较。
* `issue30_virtual_psi`：任意 ZF，旧栅栏及原 Ψ 推出坍缩读法 Ψ，条件 p、S、参数 x,f,g、序位 ξ 和旧 B 全都不动。`issue30_dual_read` 接 `issue30_ground_choice`，在后者原有条件下同时给出两种读法的同一 q≤p、同一 ξ,B、原 `GhFixedGoal` 和两份精确逐点读取。

## 边界

这里尚未将原 D 与小塔模型的两份旧幂集等同，也**不要求**两份幂集相等。要证明小塔端的最小性，还须把任何较早的竞争旧集逐点重新分离回原 D。尤其必须把原 S 的真图表搬到 i(S)，用同一 pointed 实和**真序位**而非 i(ξ)，并处理两端共同泛型与参数来自何处。两项 Steel 4.2 点匹配、原 D 的 Martin 星树命中和原 N 安放尚不以本批结论作已证。

续 `CaptureLabel`，统一前缀 `UltimateL_WoodinIssue30`，依次：Virtual Genuine VirtualCapture VirtualSegment VirtualWin MatchedForce VirtualPsi。每个模块以 Lean 4.36.0、`-DwarningAsError=true`、`#print axioms` 检查。
