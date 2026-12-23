# 第 4 项交接：旧 SCS 模型的精确 Θ 界

**目标**是在真实反例所在的 `N=L(A,ℝ)` 中，为固定参数 `x,f,g` 和原始 `GhFixedGoal` 找到一个真正的 Suslin 且 co-Suslin（SCS）成功见证。源见证可以替换，固定测试不能替换。此目标尚未完成。

## 已经严格验证

- [旧模型重合分支](../src/References/Woodin/UltimateL_WoodinGHSteelTrangOldCoincidence.lean)（`620c8d7`）把一个成功见证送入旧模型，但并未证明这个新见证是 SCS。
- [精确界](../src/References/Woodin/UltimateL_WoodinGHSteelTrangOldThreshold.lean)（`33211f1`）：令 `G=ScS^N`（一个**实数集的集合**），`O=L(G,ℝ)`，`S=L(Aₓ,ℝ)`，其中 `Aₓ` 是该实际缺口的 Wadge 最小主种子。实际缺口蕴含 `O⊆S`，从而 `Θᴼ≤Θˢ`。而且原测试在 `O` 中有见证 **当且仅当** `Θᴼ=Θˢ`；没有见证 **当且仅当** `Θᴼ<Θˢ`。参见 `gh_principal_contains_old_pointclass` 和 `gh_indexed_old_theta_cut`。这里的结论只比较 `O` 和 `S`，不声称整个实际宇宙 `N` 就是 `S`。
- 可以恢复整个 `G`，而不只是逐个恢复它的成员：最小主种子含有一个成功但未表示的码，用符号 Wadge 归约可得到首个遗漏度 `D`；在 `L(D,ℝ)` 中用分离取出严格前驱，恰得全体 `G`。此步不假设 `Aₓ` 自己是 SCS。
- [Martin 组合结论](../src/References/Woodin/UltimateL_WoodinGHMartinTwoSuslin.lean)（`c5b1bc4`）已经把真正的双树表示接到原始分离目标；不要重做新编号 1、2。

## 只在这两个证明义务上继续

1. **新到旧：排除严格界。** 对实际来自 trace 的反例证明 `Θᴼ=Θˢ`，或直接给出旧模型中一个通过同一测试的见证。可检验的路线是对 `S=L(Aₓ,ℝ)` 作真正的局部化：查证主种子在外部共同模型的 UB 性、双树投影跨同实数内模型的绝对性、原测试在缩小模型中的保持，并检查缩小后原始 HOD 秩截断的哪些条件仍在。不能仅凭 Θ 包含或只凭“同实数”宣称递降成功。最小反例法还必须在严格分支中产出**新的、更小的真实反例**，而非只换一个模型记号。此路线未验证。
2. **旧到 SCS：降低见证复杂度。** 给定 `O` 中某个原测试见证，要在 `N` 中得到有双侧 Suslin 树的成功见证；不要求原样保留同一个见证。[Steel《The Derived Model Theorem》§6.2、6.3–6.4、Cor. 6.8](https://math.berkeley.edu/~steel/papers/dm.pdf#page=27)：6.2 说明旧模型的导出模型表示，6.8 给旧模型内已经成立的存在命题降见证。使用前必须构造或验证实际导出模型表示、实数以及点类的对应关系；6.8 不负责把 `N` 的存在命题先搬到 `O`。

[Steel–Trang](https://math.berkeley.edu/~steel/papers/AD%2Breflection.pdf#page=4) 在最大 Suslin 基数分支引用 Lemma 12 与 Zhu 讲义 Lemma 7。只有实数大小的传递壳还不够。Zhu 原讲义的旧 NUS 链接未取得正文，不能把推定的应用冒充其准确陈述。另见 [Larson–Sargsyan–Wilson，Remark 5.3、Theorem 9.1](https://paulblarson.github.io/every-set-uB.pdf#page=16)：其令新旧导出模型相等的结论额外要求该基数也是小于它的强基数之极限，不能把条件省掉。更大的共同 AD 模型里有树，不等于目标小模型里有树；也不能把一般谓词参数当作实参数套用基定理。
