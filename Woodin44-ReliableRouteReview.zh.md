# Remark 4.4 最少依赖路线复核

这是文献/现有代码审计，并非新增 Lean 证明。以下区分原 4.4 不相容结论与只在 Poveda 的超紧前提下证明 §3.8 的潜在替代。

## 目标与已验下游

原 Poveda §3.8 调用 Woodin IMS 讲义（2019）Theorem 2.7(1)、Remark 4.4；参见 [Poveda 原文 17 页](https://alejandropovedaruzafa.com/wp-content/uploads/2026/12/Arxiv.pdf#page=17)、[Woodin 2.7](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=29) 和 [Remark 4.4](https://imsarchives.nus.edu.sg/oldwww2/events/2019/logicss/files/woodin.pdf#page=33)。已有 `UltimateL_Intro_PointwiseFailure.trace_derives_failure` 从 trace equality 导出 pointwise capture 失败：若真有 Woodin 2.7(1) 的无条件推导，可直接接回原 4.4，不用重新做关于全体实数的序数定义或 Wadge 排序。但 2.7(1) 独立证明正是当前 4.4 上游缺口，不能将它作为已证来绕过。

`ISSUE30_MODEL_AUDIT.md` 已审定的同参 `GhMarkedSCSBasis` 已经是足够的弱目标。只须在原来的 $N=L(A,\mathbb R)$ 找到同一 x,f,g 下某个通过 GhFixedGoal 的 SCS 集 E′，不要求先回传原最小 E 的完整高标签剖面，也不要求一般尺度定理。审计确认这个接口可接入 `gh_separation_of_marked_scs_martin`。已通过的 `gh_steel_trang_real_hull` 保证小实数满射载体，不保证其编码是 SCS。

## 公开文献

- Goldberg–Hathaway, 2026 刊本 [On Σ²₁-uB absoluteness between V and HOD, Lemma 9.3–9.4](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/on-sigma-21mathrm-ub-absoluteness-between-v-and-hod/73AF96F001F9AD4ED80F10C2550205CF)：9.3 使用同一个 A-相对模型内的 basis/scale，得到供其 HOD 的合法小见证，从而反驳 rank-cut 中的 capture 失败。9.4 再取得 Woodin 2.7(1)。不能把 9.4 的结论当作新引理绕过 9.3 的关键输入。
- [Larson, An introduction to AD+, Theorem 3.16, PDF p.9](https://paulblarson.github.io/Tutorial_AD_plus.pdf#page=9)：直接给上述 SCS basis 的一般实参版本，只有陈述，导论明确说明笔记不展开后期的平稳塔/内模型证明。它是可靠文献引用，不是此处可逐行转写的完整证明。
- [Steel–Trang, AD+, Derived Models, and Σ₁-Reflection, pp.3–5](https://math.berkeley.edu/~steel/papers/AD%2Breflection.pdf#page=4) 最大 Suslin 情形：实满射 witness 已有上述独立 Lean 构造；其余关键引用 Steel 未出版 [5] 的逆 derived model 和 Zhu [6] Lemma 7。尚未取得这两项可逐行读的完整详细公开证明。
- [Steel, The Derived Model Theorem, Lemma 6.4, Corollary 6.8](https://math.berkeley.edu/~steel/papers/dm.pdf#page=34)：老 derived model 的真实 HC 谓词见证下降。现有 `fixed_of_steel68` 已把 literal x,f,g 接入；老模型中已有见证是额外前提，不能由原 N 中存在见证或同实数自动补齐。
- [Woodin 2026, The AD+ duality program, HOD conjecture and Ultimate-L conjecture](https://doi.org/10.1007/s11537-026-2541-4)，Theorem 5.9（印刷 p.188）给从可数**传递** AD⁺ 模型反构 new derived model，未给证明。该语义条件不能直接扩展至当前 Lean 的任意外部可数一阶模型；new model 也不是自动等于 old model。Theorems 3.49–3.50 陈述 scale/basis。

## refs@79c084f 的具体复用顺序

1. Case1：已证同一闭 chosen-assertion 沿真正有限 Woodin 尾不变，已证 chosen witness 在 matched symmetric collapse 与原 payoff 的精确投影一致；各种小探针的统一补树、原参数的 quotient/name 对齐也有实际 Lean 结果。文档 `docs/GH_STEEL_CASE1_FINITE_TAIL.md` 明确尚缺：对给定的 full-collapse 新 prefix real，构造进入**那个**实际 fresh prefix ground 的因子，不是任意另选 generic。完成后审计实际全小探针是否已满足及强/弱 Hom 表示转换，继而接 6.4。
2. Case2：`docs/STEEL_DMT_64_CASE_TWO.md` 对同一 C、所有实数参数的 blueprint 已有 Wadge 降到 Hom 的真实有限类型码，在所有 stretch 已有精确的序数前驱 cut（f6cf4d1）。尚缺全体 set 前驱的统一集合界/全文类坍缩、识别真正 marked C♯，及 Steel 6.4 后续 Claim2–4 的泛性/真实下降。不能把有限 arity blueprint 认成整个 C♯。
3. 即使两个老 DMT case 都完成，仍需对原最大 Suslin N 的真实 inverse representation 和 new-to-old/SCS witness transfer（Zhu Lemma7 的实际实例）。不要以第一阶完备性默许外部传递性。之后直接固定见证接口，不再转写完整 §7.2/7.3 的尺度复杂度。

推荐：如果确定采用有详细源的老 DMT 路线，首做 1 中实际指定 prefix 因子并完成可检验 seam。这比继续添加低秩辅助引理或尝试未知高标签比较结构更可靠。但在逆表示和 Zhu7 仍无证的情况下，不将这个局部里程碑报作整个 4.4 已完成。

## 新 anti-supercompact 文献不是无条件捷径

2026 Woodin 上述文章 [Theorems9.18–9.19 和 Question9.20，印刷 p.248](https://link.springer.com/content/pdf/10.1007/s11537-026-2541-4.pdf#page=84) 的新结果很有价值。9.18 是在 HOD 中可数完备的 ultrafilter 可延伸至 N；不是将任意 N 的测度自动下传 HOD。9.19 排除了 θ 本身为 N 的 cardinal 而 HOD^N 的 Vθ 截面满足 ZFC+存在超紧。9.20 恰指出封闭大模型中带超紧的 HOD rank-cut 必须在非 cardinal 高度。该结果不禁止一切 HOD rank-cut 中出现超紧。2017 Woodin Lemma7.15 的 Σ₂ 反射只能保证某个 rank-existence 被反射至 HOD L(A,R) 的截面内；一般存在超紧的整域句不因此在 Θ 高度成立，也无理由被反射的 rank-cut 高度是 N cardinal。故即使保留 Poveda 的超紧+实际 sealing，本次仍未找到这个新结果可直接闭合 3.8 的合法证明。

结论：以更弱的固定测试 SCS witness 为目标是正确缩减；但并未找到已出版且完全覆盖当前模型范围的简单独立证明。没有新增目标假设、sorry 或宣称新 Lean 结果。
