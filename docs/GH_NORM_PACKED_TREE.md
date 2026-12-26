# 原严格比较集 T 在同一个 L(A,ℝ) 中的 Suslin 表示

以下按附件 references 分支的 4-1-1 记号。令 \(N=L(A,\mathbb R)\)，全程在 \(N\) 内工作。采用项目第③项的局部 \(\mathrm{AD}^+\) 和 DC。设 \(D\) 是原规范证书族，Good 按原测试及全局带符号 Wadge 最小性给出，\(T\) 是 GhNormPackedRank 指定的严格比较码。则

\[
N\models\exists\kappa<\Theta\ \exists S\subseteq(\omega\times\kappa)^{<\omega}
\quad(S\text{ 是树}\ \land\ p[S]=T).
\]

**依赖范围**　下文第一节和第三节的主要步骤已在所附 Lean 增量中核验。第二节用 Woodin 的尺度定理。若要求在本项目内独立重证见证反射，则不能把这个引用当作独立完成了 4-1-1③。下文给出可用文献定理的数学证明，并准确隔离形式化的剩余前提。

## 1　原 T 的双侧定义

记 \(p=(x,f,g)\)，\(\pi\) 为 f、g 给出的实数配对，\(\Phi(E;p)\) 为 GhFixedGoal 中原封不动的测试。合法性 \(V(H;p)\) 与读取 \(e(H,z;p)\) 分别使用 ghNormFinalValid、ghNormFinalEval。由 gh_norm_final_valid_exists、gh_norm_final_valid_sound、gh_norm_selected_all_real_agree 及 gh_norm_packed_eval_exact 可知

\[
(\exists H\subseteq\mathbb R)\,V(H;p),\qquad
V(H;p)\Longrightarrow
\forall z\in\mathbb R\ [z\in D\longleftrightarrow e(H,z;p)].
\]

新增 gh_packed_read_of_selected 保留了原构造中这个对所有输入同时成立的读法。H 可以随证书而变，但每份合法证书对每一个实数给出的答案相同。

令 \(E_r=\{z:\pi(r,z)\in D\}\)。写 \(B\leq_\pm C\) 表示 B 能连续归约到 C 或其补集。该关系可用连续函数的实数码、实数上的量词和 B、C 两个谓词表达。对固定 r，保留条件等价于

\[
\Phi(E_r;p)\ \land\
\forall Y\leq_\pm E_r\
       [\Phi(Y;p)\ \Rightarrow\ E_r\leq_\pm Y].
\]

由全局最小性立得此式。反过来，任取通过测试的 Y。若 \(E_r\not\leq_\pm Y\)，AD 的 Wadge 半线性给出 \(Y\leq_\pm E_r\)，代入即得矛盾。这里对 Y 的量化只需遍历带正负号的连续函数实数码，用实际原像代入测试。合法性检查覆盖总性、单值性、连续性。于是 Good 的判定可用关于 D 的有限实数量词公式完成。

任取 \(u=\pi(r,s)\)。它的实际列满足

\[
t\in B_u\ \longleftrightarrow\
r\in\mathrm{Good}\ \land\ \pi(r,\pi(\pi(t,f),s))\in D .
\]

特别地，不保留的 r 产生空列。对 \(c=\pi(u,v)\)，由原比较结构的 code、signed 两个字段，

\[
c\in T\ \longleftrightarrow\
B_u\leq_\pm B_v\ \land\ \neg(B_v\leq_\pm B_u).
\]

全部代入，得到关于 H 的实数量词公式 \(\Psi(H,c;p)\)。在 Lean 中还把连续码所需算术图与 H 配成一个集合，验证算术图，并存在量化七个算术名字与六个配对名字。令 \(V^*\) 表示这些共同检查，\(\Psi^*\) 表示检查后的严格比较。合法包存在，且所有合法包都给出同一个答案。因此对于实数 c，

\[
\begin{aligned}
c\in T &\iff \exists K\subseteq\mathbb R\ (V^*(K,c;p)\land\Psi^*(K,c;p)),\\
c\notin T &\iff \exists K\subseteq\mathbb R\ (V^*(K,c;p)\land\neg\Psi^*(K,c;p)).
\end{aligned}
\]

式中辅助实数名字的存在量词在合取式外。否定只作用于严格比较，不能用不合法的包作反侧证书。两边各仅需一个存在的实数集量词。因此 \(T\in\Delta^2_1(p)^N\)。未将 D、Good、成功行、秩函数、\(\zeta\) 或任意实数集当作自由参数。Lean 定理 PackedTree.delta 对任意满足一致读法的给定 T 成立，gh_norm_hard_packed_delta 将它接入原证书构造。

## 2　唯一的外部尺度输入

Woodin 定理在 \(\mathrm{AD}^+\) 下给出 \(\Sigma^2_1\) 的尺度性质。参看 [Steel, The Derived Model Theorem, Theorem 7.1(1)](https://math.berkeley.edu/~steel/papers/dm.pdf#page=38) 和 [Wilson, Universally Baire Sets and Generic Absoluteness, Theorem 1.6](https://webapps.math.uci.edu/~twilson/papers/generic-absoluteness.pdf#page=7)。若用无参数表述，将四元组 \((c,x,f,g)\) 编成一个实数，对正侧公式定义的统一集合用定理，再固定后三个坐标取连续切片。半尺度的极限性质在这个拉回下保留。

因此在 N 内存在 T 上的半尺度 \((\varphi_i:i<\omega)\)。这里只用到若 \(y_m\in T\) 收敛于 y，且每一固定坐标 \(\varphi_i(y_m)\) 最终恒定，则 \(y\in T\)。

[Steel–Trang, AD⁺, Derived Models, and Σ₁-Reflection, Theorems 1–2](https://math.berkeley.edu/~steel/papers/AD%2Breflection.pdf) 中尺度定理的推导用到了向 Suslin/co-Suslin 的反射。借该推导再去独立证明相关见证反射会循环。附件未将尺度定理注册为新公理。GhPackedDeltaScale 是对固定参数的双侧可定义集要求正侧半尺度的显式前提。实际应用仅用 T 这一例。

## 3　从半尺度构造内部普通树

在 N 内用替代取
\[
\lambda=\sup\bigl(\{1\}\cup\{\varphi_i(y)+1:y\in T,\ i<\omega\}\bigr).
\]
将一对等长序列逐项配成节点。令
\[
S=\{\emptyset\}\ \cup\
\{(y\upharpoonright m,\langle\varphi_i(y):i<m\rangle):y\in T,\ m<\omega\}.
\]

这是 N 中 \(\omega\times\lambda\) 上的树，截短节点仍用同一个 y 作见证。对每个 \(y\in T\)，序列 \(\langle\varphi_i(y):i<\omega\rangle\) 给出分支。

反过来，设 \((y,h)\in[S]^N\)。在 N 内用可数选择，对每个 \(m\ge1\) 取 \(y_m\in T\) 实现长度 m 的节点。则 \(y_m\to y\)，每个 i 满足 \(m>i\Rightarrow\varphi_i(y_m)=h(i)\)。由半尺度得 \(y\in T\)。于是 \(p[S]^N=T\)。当 T 为空时仅有根节点，同样成立。

若需字母表小于 Θ，把每个 \(\varphi_i\) 的实际值域按序压缩为序数 \(\alpha_i\)，各坐标的最终恒定性不变。非空情形下 \(\omega\times\mathbb R\) 可满射到 \(\sup_i\alpha_i\)，把 T 以外的输入送往 0 即可，所以这个上确界小于 Θ。空集可用字母表 1。对应代码调用 gh_semiscale_to_small_tree。整条证明没有取外部树与 N 的交，也没有使用跨模型分支绝对性。

## 4　对原困难分支的影响

在 GhSlidingHard 假设下，若 \(T\in U\)，就在原 U 中用有界分离从 T 解出
\[
\{(u,v)\in\mathbb R^2:\pi(u,v)\in T\}.
\]
它正是原满射秩函数到 \(\zeta\) 的严格比较。gh_sliding_hard_lengths 迫使 \(\zeta<\zeta\)，矛盾。新增 gh_norm_hard_packed_outside 因此给出 \(T\notin U\)。而这个分支又要求所有内部普通树的投影在 U 中，故原 T 的一棵正树已足以排除该分支。gh_norm_hard_packed_tree_absurd 检查了这个推论。这里的反证不表示一般模型中 T 没有树。
