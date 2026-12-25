# Issue #30：从给定 H 上的同一成功集取回全部地面位（★）

**已证的是固定读法的地面截面，不是完整的 Steel 6.6，也不是原 N 的实现。**
参考 [Steel, *The Derived Model Theorem*, pp. 29–31](https://math.berkeley.edu/~steel/papers/dm.pdf#page=30)
的对称项与小壳步骤。这里不把完整 6.6 当公理引入，也不把每个壳上的成功集当成原成功集。

## 接口和精确量词

`UltimateL.Intro.WeakCollapse.Steel66.trace_of_five`（`UltimateL_WoodinIssue30TraceOfFive.lean`），
基础版 `original_trace`（`...OriginalTrace.lean`）和逐点版 `read_original`（`...ReadOriginal.lean`）。

* M 是任意项目语言中的 ZFC 模型，Λ 是大于 ω 的极限序数且有共尾的 Woodin；
  给定普通 Lévy 坍缩及其**指定的**真泛型 H，T = M[H]，j 是地面的完整检验名嵌入。
* 给定 D ⊨ ZF 和满成员嵌入 d : D → T，及 D 中一行 m = [ω,L,S,R,p,x,f,g,β,E]。
  m 满足 `FiniteShell.fromLeft_m ψ`：原树 `Issue30TreeBase`，实际实数集 R，原 x、f、g 属于 R，
  及同一 p、S、x、f、g 在**标记**读法下位置 β 的 `Issue30Psi`，其值为 E。
  读法中用的是原解码测试，ψ 是选定的机器公式。
* d(R) 必须恰为 `ReadsStar` 意义的 R*ₕ，即所有有界初段的实数，不是任取 T 的全部实数。
  仅 S、p、x、f、g 需要与 M 中原参数的检验值一致。ω 由满成员嵌入唯一性对齐；
  β 由原 Ψ 中的序数性和 `every_ordinal_old` 取回，不要求树的秩或 β 小于 Λ。
  D 无需在 T 中作为一个元素存在，也不需要 D 满足选择公理。
* 对 M 的实际实数集 R₀，结论在 M 中给出 β₀、δ、Y：j(β₀)=d(β)，δ≤β₀，
  同一 p、S、x、f、g 的**虚拟**读法在 δ 成功，Y⊆R₀ 且有 `GhFixedGoal x f g Y R₀`
  和 `Issue30Exact`，并且

  **∀ y∈ℝᴹ， y∈Y ⇔ j(y)∈d(E)。**

  这是单个 Y 的全体位；不是逐 y 更换最后的 Y，也不主张 j(Y)=d(E)。
  扩张新增的实数没有被这次比较覆盖。δ 可以严格小于 β₀。

## 为什么保留的是原 E 的位

1. 由已构造的 `actual_full_match` 在每个有限反射列表上取同一整长泛型和对应小因子。
   以有限列表上的细超滤同时取积。泛型的稠密集、局部名表、切口等可以逐坐标变动；
   `ProductGeneric` 和 `ProductOldRead` 证明所需量词仍对积结构成立。
   `TwinGround.realize` 因而得到一个真正的小地面 W[G]，其 R* 像恰为因子 K 的全体实数像。
   外围积模型同时有原 M 的初等对角像和 W 的初等像。这里没有把 M、W 或 K 当成外部良基模型。
2. 将所需地面参数和查询 y 一次打包，使两个初等像对齐。
   `Window.ask` 是单一有限公式，量化词空间和成功集，并把 y 的**正或负**成员位放在同一个成功集的量词内。
   `Window.ask_of_original` 从原 D 的同一行 m 发出所需符号。只在 D 对实际所需的有限 ZF 片段和左读公式
   作一次反射；接收端 `Window.unpack` 得到真实的满成员映射和所需有限定律。
3. `TwinGround.transfer_packet` 用给定 H 和所构造 G 的同一对称项传这**整句**，并非挑一个不同 H
   让原 E 成为地面参数。E 从未作为强迫的检验名传输。接收端的临时成功集可随 y 变化，
   但同一位已被有符号公式固定。
4. `TwinGround.compare_packet` 将这一临时成功集送入 `finite_comparison`。
   `query_fixed` 用实际内部函数图先逐个固定模型自己的自然数，再固定 y 这张关系，
   不是假定模型有标准 ω。由此虚拟谓词在 y 上恰为所传的符号。
   `Packet.issued_elem` 独立带回可成功的位置，不依赖存在正位。
5. 以模型内的恒等实数作首个查询，取到 δ、Y；任意 y 再用逐点等价和
   `issue30_psi_identified` 的值唯一性得到同一 Y 上的等价。最后 `ground_position`
   消掉 ω 及 β 的外加匹配。

## 尚未由此推出

原来的 N 能否实现为所需的 D、实际星树 S 及指出条件 p 的产生和有界地面资格、
如何从真实成功集获得上述标记读法，仍须各自证明。要应用 4.2，还必须对小强迫两端构造
与同一成功集相容的比较，不能拿两次彼此无关的存在性代替。这里没有假定或证明全塔良基、
全部 Hom* 初段结论、原 N 的 SCS 反射或 Remark 4.4 整体。

## 复编顺序（共同前缀 UltimateL_WoodinIssue30）

1. CodedGround, ActualStarImage, TwoSortRows, ProductGeneric, ProductOldRead
2. MatchedSamples, SimultaneousGround, JoinedTrace, TwinGround, TwinExtension
3. AlignedGround, CommonStar, TransferQuestion, WindowFormula, WindowReflect, SignedWindow
4. PointPacket, IssuedPosition, TwinRead, CompareSigned, ReadOriginal, OriginalTrace, TraceOfFive

Lean 4.36.0，`-DwarningAsError=true`；主入口 `#print axioms` 仅列
`propext`、`Classical.choice`、`Quot.sound`。
