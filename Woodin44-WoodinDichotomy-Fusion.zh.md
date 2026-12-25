# Woodin 等价关系二分 Case II：实际乘积泛型族（已核验）

本模块对应 Chan–Jackson [Theorem 3.2](https://williamchan-math.github.io/papers/disjoint_union_smooth.pdf#page=6) 的 Case II 的二叉融合。它不证明原 Q 的负方块，也不假定目标商注入（原 Q 的负性和实数名字的接回由其他模块完成）。

## 精确端点

在原 N（ZF+DC，内部实际 ω 和全体 Baire 实数 R）中，给出全嵌入 e:L→N（所选同一高的本地 L[p,d]），本地实际普通偏序 (P,Q) 及给定真条件 u，实际本地乘积 (C,O)=(P×P,Q×Q)，本地 D=𝒫^L(C) 的实际集合。仅要求已有在 N 的 D 到 ω 的单射（由之前 actual local powersets countability 证明供应）。

`gh_cj_fusion_full_model`（`UltimateL_Woodin44FusionGeneric.lean`）的输出包含：

- 原 N 内一个真实 set function `K'`，定义域恰为所有原 Baire 实数，值域是实际 `𝒫(e(P))`。
- 若 `K'(x)=F`，则 `F⊆e(P)`、`e(u)∈F`，它是完整向上、向下有向的滤子；且 `Generic_d L P Q P (fun p => M.mem (e.map p) F)`，即对整个实际 L 的泛型而不只对一小部分稠密集合。
- 若 x≠y，F=K'(x)、H=K'(y)，则 `Generic_d L C O C (GhCjProductMember e F H)`。该成员关系逐字为存在真实本地 c,d 使 p=⟨c,d⟩ 且 e(c)∈F、e(d)∈H。另有实际命中每个本地全局稠密子集 A⊆C 的 `∃ p c d : L.Domain, p∈A ∧ p=⟨c,d⟩ ∧ e(c)∈F ∧ e(d)∈H` 端点。

这里不把环境里的 ω 当作外部标准 Nat，也没有额外要求 forcing 无原子。真正的 Q 负性在之后识别不同输入的泛型得出不同 Q 类；无需在融合本身预设滤子一定不同。

## 证明策略

1. 一层内部有限二进制前缀不用外部自然数或外部列表，而用模型真实有限集 n 的幂集 P(n)。另用 D 的真实自然码，将所有自然码小于下一层 m 的稠密子集取为一个内部有限集合。有限乘积给所有不同前缀对与这些稠密集合的有限需求集。
2. 对单个需求，利用积稠密性同时加强两个不同前缀的现有条件；此前的命中要求定义为当前两个条件分别加强了某个在该稠密集中的积条件，因此继续加强保持旧命中，即使稠密集并非开放。对真实内部有限需求集作 `ZF.finite_ind_l`，一次性实现全部需求。
3. 下一层复制相交于上一层 n 的旧父前缀条件，再施加上述有限加强。原模型 DC 给由所有实际有限表组成的原内部 ω 长序列。内部归纳保证每一步的层号确实为当前 n。并非在 Lean 的元层生成外部序列。
4. 把原 Baire 实数的整个函数图通过实际自然数配对编码为 ω 的子集（整个 ℝ 到 P(ω) 的单射已经证明）。沿真实前缀序列读取每个阶段的条件；其向上闭包是原模型的真实滤子。任意两个不同输入的代码有一个分离位，取超过分离位和指定稠密集自然码的阶段，得到真实积命中。Replacement 构造原模型完整 K' 图。
5. 在原模型中用分离式从同一较小 L 的幂集 D 提取真实全局稠密积集合（全嵌入保证条件及序关系完全读回）。若一个较小模型内集合 A 仅在条件 p 以下稠密，则在较小模型内部用 ZF Separation 将它与所有同 p 不相容的条件合并，得到全局稠密集合 B。含 p 的有向滤子不可能命中不相容项，故实际命中原 A。这给出真正的 `Generic_d`，不是只命中开放密集集合。对单坐标稠密集合形成第一坐标稠密的实际积集合，得到真正单坐标泛型。

## 验证

六个新增模块全部 Lean 4.36.0 + YesMetaZFC 固定 fdf328e5e071457225cbe981b98f7091b7e341b5 真实依赖，逐模块 -DwarningAsError=true 核验到 .olean：

- UltimateL_Woodin44FusionFinite
- UltimateL_Woodin44FusionStage
- UltimateL_Woodin44FusionMaster
- UltimateL_Woodin44FusionBranches
- UltimateL_Woodin44FusionFamily
- UltimateL_Woodin44FusionGeneric

`#print axioms gh_cj_fusion_full_model` 仅 [propext, Classical.choice, Quot.sound]，没有 sorry、admit、新公理。没有使用未经证明的外部有限融合、宿主选择构造原 N 的函数、目标树、见证反射或 Q 的额外特殊性质。这是完整融合及局部泛型性端点的严格局部检查，不宣称仓库全 CI 已过。Case II 的完整结论需与同一实际负方块、同一 real nice-name 解码、原 Q 的不同类以及实际商图接回。
