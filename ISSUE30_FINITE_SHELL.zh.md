# Issue 30：固定读法只需有限反射，两个坍缩使用同一个地面

本批把先前 `issue30_small_cross` 等定理对小壳“整个 ZF / ZFC”的要求降为一个**先于参数、先于两个壳选择的有限公式表**，并实现一次选反射层、依次取两次真坍缩的版本。这里的 V 是局部共同环境，不是把项目原来的 N 换成另一个内模型。

## 有限性如何得到

给定固定的四元机器公式 ψ，`FiniteShell.finite_comparison` 给出一张有限表 L。表中的 `.law` 只在相应理论内要求：读法地面 M、参数地面 W、共同环境用 ZF，右侧 K 用 ZFC；`.preserves` 是从 W 到 K 对某个给定公式连同全部赋值的保真。仍保留外延性、三条满成员嵌入、共同的旧实集合，以及同一张图对所需序数的表示。

证明反设每张有限表都有反例。对有限表取细超滤，四个结构同时作超积。满成员性用逐坐标原像见证传到超积；公式、图的表示、旧实集合同一和原参数的等式按 Łoś 传递。细性使全理论和所需初等性在超积成立。以前的无限制比较给出返回位置和集合，再将两个代表列、两个等式和同一返回公式在超滤中取交，就得到**同一**坐标上的成功，矛盾。这里的细超滤是元证明中的工具，不是 Steel 的平稳塔泛型；没有假设外部良基性或以外部标准自然数代替对象模型的 ω。L 是存在性结论，未声称给出最短公式清单。

## 实际两壳的入口

`FiniteShell.shell_comparison` 在任意 V ⊨ ZFC 中，给任意包 pack 和额外有限表 extra，按 `ZFC.lr_hereditary_l` 取一个真实 H = V_θ，包含 pack、反射所选问题及两项辅助句（传递支承、实数空间）和 extra。θ 是高于 ω 的极限，无须再假设包上方有不可达。

1. 对 H 的任意内部编码初等子结构 X，要求 ω∈X 且 ω⊆X。**先**固定传递坍缩 W 和反坍缩 π:W→X。
2. 对同一个 H 的任意内部编码初等子结构 Y，要求 X⊆Y。**再**取传递坍缩 K 及 σ:K→Y，构造集合图 J = σ⁻¹∘π 和逐点对应的 j。返回对象明确保留第一步选过的 W、π。W 和 K 到局部共同环境的满成员性、j 的有限保真、支承存在和图表示由此给出。
3. `Collapses.real_trace` 通过右坍缩内实数空间和 Δ₀ 公式保真，证明其旧实 Q 恰是共同环境中属于 K 的 ω→ω 函数。`Collapses.ComesBack` 的输入仍需真实 M 的满成员映射 d、相应有限片段、左侧实际树与 Ψ，以及逐点事实 z∈dR ↔ z∈K 且 z:ω→ω。于是 Q=dR；并非从 X⊆Y 推出这条逐点事实，更没有要求两个旧幂集相等。
4. 左侧赋值顺序是 (ω,短词,S,R,p,x,f,g,ξ,D)，其中 S,p,x,f,g,ξ 有 W 中的原像 T,b,c,r,s,β；不要求 D 来自 W。右侧得到 δ=dξ、F=dD 及 `returned_m ψ`：δ≤jβ，虚拟位置读法的 Ψ，F⊆Q，原固定测试对应的 `ghDigitTrace_m`，以及全点的读法等价。未假设 jβ=β，也未以另一套 x,f,g 替换原参数。

## 仍缺哪些实例

定理对每对满足条件的壳给出比较，不生成 Steel 6.7 要求的捕获壳，不自动证明 Y 是**这一个** W 的小塔因子像，也不从两份独立泛型推出 6.5 的旧实逐点配对。指定 H 下原名的解释、真实星树和机器、6.6 的塔代表回升、项目原 N 在这一情形的安放仍须分别核实。本批不宣称已证反射或注 4.4。

## 复核顺序

统一前缀 `UltimateL_WoodinIssue30`：FineLists、FullProduct、ShellLos、ShellSyntax、FiniteComparison、ReflectedComparison、TwoCollapses、CollapseReals、CollapsedComparison、ShellComparison。Lean 4.36.0，`-DwarningAsError=true`；末端 `#print axioms FiniteShell.shell_comparison` 仅 propext、Classical.choice、Quot.sound。
