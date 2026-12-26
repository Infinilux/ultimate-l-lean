# Steel 与 Woodin 的原文出处

本文保留核对时的文献页码。当前进度见[证明路线](PROOF_MAP.md)，可数塔反向包含的独立证明见[可数塔与基模型恢复](COFINAL_GROUNDED.md)。

2026-12-22 核对时，Poveda 的[作者出版目录第 35 项](https://alejandropovedaruzafa.com/publications/)标为 Submitted (2026)，链接到 [18 页手稿](https://alejandropovedaruzafa.com/wp-content/uploads/2026/12/Arxiv.pdf)。以下页码和编号对应这份手稿。

## §3.4 可数塔的反向包含

- [Poveda，PDF 第 15 页，Thm. 3.4 与 Rem. 3.5](https://alejandropovedaruzafa.com/wp-content/uploads/2026/12/Arxiv.pdf#page=15)：反向指塔扩张中的 `Γ∞` 包含于基模型 `Γ∞` 的像 `j(Γ∞)`。原文将这一方向归于 [Steel，*The Derived Model Theorem*，Cor. 4.6](https://math.berkeley.edu/~steel/papers/dm.pdf#page=23)。
- Steel 的推论针对可数塔：第 (1) 项比较齐性系统，第 (2) 项给出 Wadge 初段结论。其原文陈述不是仓库里的 `SteelInclusion` 类型。
- [Lean 接口](../src/References/Steel/UltimateL_SteelCriterion.lean)：`steel_of_systems` 的 `GroundSound` 和 `ExtensionRepresentation` 是本仓库归约的证明义务，不是原论文新增的大基数公理。已证的完整塔结果不能替代可数塔。

## Woodin §2.7(1) 点态捕获

- [Woodin，2019 IMS 讲义，PDF 第 29 页，Thm. 2.7(1)](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=29)：在 `V = Ultimate-L` 下，对每个实数 `x`，存在可随 `x` 改变的普遍贝尔集 `A`，使 `x ∈ HOD^{L(A,ℝ)}`。这不是 Poveda 文中的 Lemma 2.7，后者讨论强迫的定向闭性。
- Poveda 在 PDF 第 16–17 页使用 [Woodin Rem. 4.4，PDF 第 33 页](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=33) 的下游结论。Rem. 4.4 引用的是 Woodin Thm. 2.7 整体，不宜写成 Poveda 直接引用了其中第 (1) 项。
- [Lean 目标](../src/Support/Descriptive/UltimateL_Intro_PointwiseSentence.lean)是 `Derives ultimateZFC pointwiseSentence`。[现有桥接引理](../src/References/Woodin/UltimateL_WoodinBridge.lean) `pointwise_of_coded_descent` 仍需 `CodedDescent`。后者是当前形式化路线的证明义务，不是 Woodin 原定理的额外假设。
