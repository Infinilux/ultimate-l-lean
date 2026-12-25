# Issue 30：原有符号问句的塔正确性与地面绝对互补树

入口：`UltimateL.Intro.WeakCollapse.Steel66.actual_pair_of_five`，文件 `UltimateL_WoodinIssue30ActualGroundPair.lean`。
相较 `pair_of_five`，**删除了最后一个塔测试输入**。`tower_of_five` 在每个小于 Λ 的后继 Woodin 上同时证明正、负读法的内部塔句；地面模型不要求外部可数、外部良基或标准自然数。

## 输入及所得

- 任意 M⊨ZFC、其内部 ω、Λ 极限且 ω∈Λ、Λ 以下 Woodin 共尾。给出普通全长 Lévy 偏序、指定真正 M-泛型 H 及检验名嵌入 j。地面 Baire 空间 R 由 `baire_exists_l` 可取。
- 与前一批完全相同的五个地面对象 s,p,x,f,g、固定公式 ψ 及实际左侧输入：D⊨ZF、满成员嵌入 d:D→M[H]、行 m 满足 `fromLeft_m ψ`，d(m₃) 为给定 H 的 R*，d(m₂,m₄,m₅,m₆,m₇) 分别对应 j(s,p,x,f,g)。E=m₉，不作新增参数。
- 取得原 β 的地面原像、ε≤β 和一个地面 Y，满足原测试 `GhFixedGoal`、`Issue30Exact`，并对地面的每个实数 y 有 y∈Y ⇔ j(y)∈d(E)。**同一 Y** 有一对地面树，任意大小 <Λ 的偏序都强制二者互补。不要求另给稳定性、塔句、任意扩张的俱乐部、额外泛型或现成双树。

## 证明中必须同步的对象

1. **真实前缀。** 从给定 H 截断到 α<Λ。在这个实际前缀扩张中重新开始全长坍缩，得到与原扩张同构的扩张，保留全部前缀检验值且恰送 R* 到 R*。因此 `read_at_prefix` 不限于原地面的实数，也不要求整个 H 上的所有实数都属于 R*。
2. **同一个高塔比较。** 假设在 δ 处有坏条件 q（同时加强代表定义域 D₀ 和错误强制条件 p₀）。`selected_ground` 在同一比较结构中提供 W,K 以及穿过 q 的塔滤子；每个被选中的条件 p 在小因子有自己的真实种子 j″⋃p，δ 上的切片是真泛型。对所需前缀 α 取得更高的 γ，δ 切片是 γ 塔的真截断，且整张 Hα 的读表由 γ 塔捕获。两侧第一步偏序大小都 <γ，实际第二步商在各自第一扩张中的大小都 ≤检验 γ；这正是 <γ⁺，不是擅自缩成 <γ。由内部稳定性得到同一查询实数上的一致性。未假设两条独立泛型的扩张相等。
3. **同一个真值。** `ladder_read` 把 K 的实数按共同环境中的像定位到 W[H] 的 R*，从其真实出生前缀取回查询。有限问句内只改查询槽 8，不改式、层、成功集或位置界。前缀读法和 K 读法均等于该有符号位。锥上最小位置无须是某个更早位置的像。
4. **逐代表同实。** 给定地面真实代表 f:D₀→A（A 正好是本符号的读法集），在 K 取 j(f) 在 D₀ 种子上的值 z。若原名 ν 有边 t 由 p 接受，p 种子与 j(⋃D₀) 的交正是 D₀ 种子，于是 j(t)∈z。`same_name_real` 把这个论证应用于 ν 的每一条真实取值边。自然数的一致来自共同模型中有图的映射和内部归纳；由两张图同域且为全函数，从正包含得到相等。`actual_representative` 因而在共同环境证明 ν 的真实值和 z 相同。没要求整塔外部良基，没用无关代表替代原名。
5. **排除两符号错误。** `MarkedFault` 保留原错误公式的最外层加强条件。用同一组初等映射带入具体 δ、D₀、ν、参数及 q；同一滤子既包含 D₀ 又包含 p₀。强迫真值定理与上述逐代表同实在实际点上矛盾。`tower_sentence` 因此给出整个 `issue30Tower_m`。取共尾的后继 Woodin，接到此前小强迫、探针和合并模块。

## 此结论不包含的事项

地面上逐位相同、不限小强迫的互补性、以及新增实上投影恰读为 d(E)，是三件不同的事。本批证明前两件；最后一件仍待独立识别。也没有证明原 N 可按所需方式安放、实际 S 与 p 来自有界阶段，或所需左侧输入已经由原 N 构出。此处不是原 N 的 Hom* 反射或注 4.4 总结论。

## 重放

Lean 4.36.0，`-DwarningAsError=true`，入口公理仅 propext、Classical.choice、Quot.sound。以下为模块名去掉 `UltimateL_WoodinIssue30` 后的顺序；既有 TwoStepFormula 只增补 `issue30Stable_sound`。

1. `TwoStepFormula`
2. `PrescribedSplit`
3. `PrescribedSplice`
4. `ExchangeInterval`
5. `FixedRestart`
6. `ReadAtPrefix`
7. `UpperReads`
8. `ComparePrefix`
9. `ActualSeeds`
10. `StageRows`
11. `FilterLadder`
12. `ProductLadder`
13. `SelectedGround`
14. `LadderTower`
15. `LadderCompare`
16. `FactorQuery`
17. `LadderRead`
18. `FactorValue`
19. `NamePoint`
20. `ActualRepresentative`
21. `MarkedFault`
22. `RefuteMarked`
23. `PullFailure`
24. `TowerSentence`
25. `ActualGroundPair`
