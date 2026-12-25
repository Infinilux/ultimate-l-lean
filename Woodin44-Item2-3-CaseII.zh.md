# ②-3：固定 Q 的 Vopěnka 分支

来源：[Chan–Jackson，定理 3.2（Woodin），Case II](https://williamchan-math.github.io/papers/disjoint_union_smooth.pdf#page=6)。此处处理原模型中的固定等价关系；并未调用见证反射或一般尺度定理。

- 在真正的局部模型 L[S,d] 里，最小 OD[S] 序数码构成 I。原 N 中整个局部幂集 𝒫(I×I) 可数；不是从外部数模型，也不假设 HOD 的所有稠密族已枚举。
- 给定任何第二条件 q，`gh_cj_one_generic_all_points` 在 N 中给出一个通过 q、对整个 L[S,d] 泛的实际集合 H。对每个局部实数 a，其点滤子与这个同一 H 同时命中每个 HOD[S] 中的乘积稠密集。
- `gh_cj_hod_name_table` 给出属于 HOD[S] 的一张真实表：((n,m),c) 是表项当且仅当 c 是柱集 y(n)=m 的最小码。`gh_cj_point_digit_name` 证明在点滤子上判读该码得到的正是原实数的第 n 位。
- `gh_cj_actual_forces_packet` 使用项目已有的 `internal_realize` 和强迫真值定理：只要传递地面模型覆盖全部原序数，实际地面泛型集合属于原外模型，则接受条件强迫的固定一阶 L[P,u] 判读与外模型对同一名字取值的判读完全等价。包括泛型新实数，不要求外部良基，不假设一般真值绝对性。

未完成：把乘积序上的这张名字表、两个实数的打包、原 Q 及上述语义读在 HOD[S] 中接成同一条实际乘积强迫语句；在无 OD 齐性分量时导出不等价的强迫结论，并对每对不同分支同时满足的条件做原 N 内的完美集融合。这里还不能把 Case II、二分或注 4.4 标成完成。


### Case II：真实负方块已从 Case I 的否定推出

`gh_cj_caseII_negative_ground`：固定原 `Q` 的 ∞-Borel 包 `(p,φ)`。若恰好不满足 `gh_cj_caseI_quotient_order` 所用的局部 OD 齐次覆盖，原模型在某个真实 `L[p,d]` 内取出 OD 不覆盖集的代码 `u`。在其 `HOD[p]` 的真乘积强迫中，`(u,u)` **强迫原固定 Q 的双实数公式为假**。双方名字、局部偏序、查询和环境全部构造，并非假定负性。证明用同一个第二泛型检验任意左点，左名字还原该点，共享右名字不能区分两个真正 Q 不等价的点。另有 `gh_cj_generic_one_digit` 证明每个局部泛型对每个内部自然数唯一地确定一个实际数字。

这个端点仅给出 Case II 的负方块；还须在原模型内构造所有异枝两两乘积泛型、取出真正的 Baire 值并组装 `ℝ → ℝ/Q` 的单射，才是完整二分。无新增反射或标度公理。


### 已闭合：固定 Q 二分、类编号与原测试双树回传

* `gh_cj_caseII_quotient_injection` 从 Case I 覆盖的真正否定、固定 Q 交织图的 ∞-Borel 读式及原环境 AD、DC，构出原模型中的集合单射 ℝ→ℝ/Q。没有输入完美集、强迫负性、二分、类编号或树界。
* `gh_cj_fixed_Q_dichotomy` 合并 Sol 的 Case I 与上述 Case II。任意真实商，要么可良序，要么承接原 ℝ 的单射。这里的 Q 始终是原等价关系。
* `gh_cj_ADplus_fixed_equivalence` 在原模型把 Q 编为实数图，只对这个图使用 ∞-Borel 子句；不需要通用反射、标度或 Θ 正则。
* `gh_cj_item23_original_trees` 对②-2提供的**精确命名等价关系**作应用：实际取原模型中的小编号，并返回同一 E 及其补的普通序数树，公共标签严格低于 Θᴺ，原 x,f,g 的 GhFixedGoal 仍成立。此处不构造 Q；也不把更细 Q 自动当成外模型可良序的商。
* 本分支逐一严格编译，所列终点只用 Lean 标准的 propext、Classical.choice、Quot.sound。这里的 AD⁺输入明确拆为原模型 AD、DC 和“每个实集有一个序数集参数及普通公式在 L[P,u] 中逐点读取”的子句。`references@79c084f` 上的 `UltimateL_WoodinGHInfinitaryPure.lean` 定义更具体的 `GhLocalInfinityBorel`，其统一读式就是在那里明确定义的 `ghPureBooleanHit_m(P,u)`；该既有开发未批量导入本专题分支。


若协作者②-2提供的是**更细**的原生 Q 而不是命名轮廓的精确相等，使用 `gh_cj_item23_refining_Q_trees`：只要求两个有效名字在 Q-等价时轮廓相等，另需给出外模型中真实 ℝ/Q 的良序。它不要求从行相等反推 Q，也没有偷用“较细商自然可良序”。精确相等情形仍用 `gh_cj_item23_original_trees`，无需外加商良序。
