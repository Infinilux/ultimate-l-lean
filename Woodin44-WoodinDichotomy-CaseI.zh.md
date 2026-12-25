# Woodin 的实数等价关系二分定理：Case I 已闭合

来源：Chan–Jackson, *Cardinality of wellordered disjoint unions of quotients of smooth equivalence relations*, [Theorem 3.2，PDF 第 6–8 页](https://williamchan-math.github.io/papers/disjoint_union_smooth.pdf#page=6)。用于 Woodin 注 4.4 的 ②‑3。这里证明 Case I；不证明 Case II，不构造另一方负责的 ②‑2 的 Q，也不宣布全注 4.4 证完。

## 端点

`UltimateL_Woodin44CaseI.lean` 中的 `gh_cj_caseI_quotient_order`：

```lean
theorem gh_cj_caseI_quotient_order {w R Q p q C : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (eqv : Qt_equiv_d R Q) (quo : Qt_map_d R Q q C)
    (cover : GhCjCaseI Z R Q p) :
    ∃ O, M.IsSetCodedWellOrder J O C
```

M 是当前原模型 N（ZF）；AD 和 DC 是已有局部 AD⁺ 中的原模型条件；q:C 的规范商图由 ZF 构造。cover 恰是固定 Q 的 Case I 条件：对每个真实实数 d、同一个固定序数集参数 p 的实际相对构造类 L[p,d]（规范传递种子 T），以及该模型每个真实局部实数 a，存在该模型中的 OD[p] 集 A，a∈A，A⊆ℝ，且 A 的任意两个元素按原外层 Q 相等。由已有无穷 Borel 固定公式的同高模型实际判读桥识别局部与原 Q；本定理不假设任何原商良序、序数编号、统一上界、额外测度或者目标 Suslin 树。

## 构造

1. **真实局部程序。** 在实际 L 内选有限词空间、数对与三元有限前缀编号。对真实连续 f 构造实数码 c：每一位检查有限输入前缀 s 是否保证输出第 i 位为 a。在原模型中 c 的读出恰好为 f。读出一个数字只量化共享的有限对象；在任何包含输入及此码的传递内模型中，利用相同表逐数字产生原输出实数。不是从闭图单纯推断局部可求值；`gh_cj_eval_image` 已给出实际局部集合函数。序列解包同样严格保持。
2. **实际锥测度。** 复用仓库 `gh_martin_exists/maximal/complete/fine`，但用上述绝对响应表而非不知来源的计算关系。AD 决定由单实 d 生成的最小程序封闭 hull H 的最终奇偶博弈；DC 给可数交，细性保证任意指定原实数在几乎处处的 H 中。逐局部验证 H⊆L[p,d]。任意两个生成同一 H 的 d,d' 互为可构造实数，L[p,d]=L[p,d']（真实相对层包含关系），因此该局部模型的固定参数 p 的 OD 读出与选择生成元无关。不引入 Turing 机定义或外部标准 ω 的假设。这是文献 Turing cone 的等效替代，足以证明 Case I。
3. **实际最小码表。** 对每个 hull H、原商的实际类 c，搜索由 H 的生成元得到的 L[p,d] 中某个非空 OD[p] 集 A⊆c 的真实 ordinal-definition code，取全部这种码的最小序数。若不存在，则用 0 默认。标号并非 p 中参数 d 或原类 c 的名字。存在唯一性的第一阶公式已经严格相对化；原 ZF Replacement 构造全体 (H,c) 上的实际单值 ordinal table。对于任意 c≠b，从各类挑任一实数代表，只在证明这一对的测度一条件时使用。细测度令两个代表几乎处处同时在 H 中；Case I 保证两个类的码都真实存在。两个生成元的本地模型相同；若两码相等，由 OD ordinal evaluator 唯一性得到同一非空 A，同时包含在两个不同类中，矛盾。因此这两类在测度一的 H 上有不同码。
4. **同一原商上的良序。** 对 c,b 定义 c≺b 当且仅当在某个测度一集合 H 上其最小码严格小于 b 的最小码。第一阶 Separation 给内部关系，超滤的二分和前述不同码保证全序，有限交保证传递性。若某个真实非空子集无最小者，原 DC 产生严格下降序列；Replacement 得到该序列逐步严格下降的测度一集合序列，内部可数完备性给同一个 H 满足全部下降。其真实 ordinal 值域是一个非空原模型集合，Foundation 矛盾。无需选择函数的 ultrapower 代表，也没有利用宿主良基性假定。

这给出 Case I 的无额外测度/编号假设的实际 Lean 端点。后续 ②‑3 用此良序，或 Case II 的实数注入原商与同实数外模型良序矛盾，得到原商良序；再接已有的 β<Θᴺ 与精确剖面树重标、回传端点。Case II 由另一边负责。

## 验证范围

新增五个模块全部用 Lean 4.36.0、YesMetaZFC fdf328e5e071457225cbe981b98f7091b7e341b5 的已核验依赖，逐模块 `-DwarningAsError=true` 编译到真实 .olean：

- UltimateL_Woodin44ConeRankOrder
- UltimateL_Woodin44LocalClassRanks
- UltimateL_Woodin44ConstructibleResponses
- UltimateL_Woodin44ConstructibleHullMeasure
- UltimateL_Woodin44CaseI

最终端点 `#print axioms gh_cj_caseI_quotient_order` 仅列 `[propext, Classical.choice, Quot.sound]`。无 sorry/admit/新增公理。依赖原仓库既有细测度、原相对 Jensen 模型与 OD 程序、原规范商编码。此次是新增证明模块的严格本地核验，并非整个仓库的 CI 结果。
