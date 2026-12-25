# Issue 30：从 S 真图表到 j(S) 全初段读数，保留真 β

续 `ISSUE30_VIRTUAL_READ.zh.md`。这是一般内部模型中的**局部比较**，不是小塔或共同扩张已经存在的断言。

## 入口和图表

`issue30_small_diagram`，涉及四个模型及一个共同模型 N（这里的 N 只作符号，不是原 Remark 4.4 模型）：

* W⊨ZF 是小地面，j:W→V 初等，V⊨ZF。M⊨ZF 是原 pointed 扩张，K⊨ZFC 是右侧 pointed 扩张。l:V→K 满成员。
* u:W→N、v:V→N、d:M→N、e:K→N 满成员，N⊨ZF，e∘l=v。**不要求 W⊆M，也不假设 j 是满成员映射。**
* 原 S 和 ξ 分别与 W 的 T 和 β 在 N 中相同，由同一 u 给出，不准把不同小地面上的数据拼成一份。两边实际输入 h,g 已在 N 相同。M 中 S 满足 typed、closed、fence，且 h 处有一份真实图表命中 ξ。
* N 内有一个函数图 J，在 W 的某个传递集合 X 中的每一序数 α 上，J(uα)=v(jα)。X 覆盖 W 的自然数、T 的节点和 β 的严格前驱。`issue30_large_support` 保证 X 可取；**J 的表示是独立前提**，小的集合编码初等映射在共同模型内应提供此图。没有从外部有一个抽象初等映射自动推出有这个内部图。T 或它的字母表不必小于 λ。

给出 V 的一个序数 δ，dξ=vδ，且 δ=jβ 或 δ∈jβ。对 K 中每个 η≤lδ，返回 M 中 α≤ξ，dα=eη，及一对实数 x,z，dx=ez；左边 S,h 真标签恰为 x，右边 l(jT),g 在 η 的新读法标签恰为 z。因此**从右侧任意较早的位置可回查左侧**。不要求 K 有该位置的实际可数图表，不把 β 换成 jβ。

## 证明的关键处

1. `issue30_common_naturals`：在 N 对 J 的对角作内部 ω 归纳，j 保零和后继推出每一内部自然数相同。不能用外部自然数归纳处理非标准模型。`issue30_common_subset/relation/family` 分别处理自然数子集、二元关系、以这种关系为值的自然数表，故五元节点的 x,A,R,F 不动。
2. `issue30_lift_of_elementary` 只把 W 中一个有限节点送进 j(T)，按 J 转移序数字母。整条新枝不要求属于 W。`issue30_lift_chart` 在 N 中逐项重组新序数词，利用目标节点域和单值性证得每个截断逐字相同；从而只改变投影见证，不改变自然数线序、标记或实数标签。
3. `issue30_true_ordinal`：若 v(jβ)∈uβ，写成 uα，α∈β；则 v(jα)∈uα。对 uβ 内满足 J(t)∈t 的非空集合取 ∈ 极小元 t。由 u 满成员，J(t) 又是严格更小的坏点，矛盾。于是 uβ≤v(jβ)；v 满成员给 δ。这里只用 J 在严格前驱上的表示，不假定外部良基，既不需要 β 固定也不需要右边先给同名序数。
4. `issue30_fence_pull` 将任一上方封锁关系用于下方非空子集的像，在下方重建**精确的**有限坏步关系。无须原封锁关系、其秩或其余额外边在像中。`issue30_typed_pull`、`issue30_closed_pull` 同步反拉有限条件。所以只要原 M 有一份旧栅栏，T 在 W 中即满足同一条件，初等性送 V，再送 K，无须在 W,V,K 另证所有新图表良基或初段可比。
5. 原 D 若对 S 有 `Issue30GoodTree` 和 DC，则 `issue30_tree_base` 加 `issue30_tree_base_image` 给 M 所用三项。比较用真上图表和 `issue30_virtual_capture`，不是假设原图表在另一个模型仍有见证。

## 保留的任务

共同模型、同一路径和同一个 j 的图需在真实小壳中提供，尤其不能由两份独立泛型推得。原 D 中具体的 Wilson/Martin 树及命中尚未由本批给出。跨地面对同一固定测试还须核旧实地址、较早旧集的重新分离与两边最小性；本批结论是每一位置标签，绝非两份幂集相等。原项目 N 的安放和 Steel 4.2 两项匹配仍缺。

续 `VirtualPsi`，统一前缀 `UltimateL_WoodinIssue30`，依次：LetterLift CommonNatural CommonPlate ElementaryLift TrueOrdinal FencePull TypedPull TreeBase ZipperLabel SmallDiagram。全部使用 Lean 4.36.0、`-DwarningAsError=true` 及各自的 `#print axioms`。
