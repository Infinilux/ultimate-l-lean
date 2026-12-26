# Woodin 注 4.4：4-1-1① 的证书读法一致性

本记录对应 [规范键](../src/References/Woodin/UltimateL_WoodinGHNormCertificateKey.lean) 与 [逐点读法](../src/References/Woodin/UltimateL_WoodinGHNormCertificateRead.lean)。它证明两份**真实且满足最小性检验**的证书读同一个候选族，不宣称原 4.4 或整个 4-1-1① 已完成。

1. **主证书窗口。** 比较主证书 H，不把辅助比较表 J 混进度数。同一候选谓词下，若 H′ 可有符号连续归约到 H，就有一个实际实数把 H′ 编为 H 的连续原像（允许取补）。规范性要求对这个真实候选也有反向归约。AD 给两份主证书至少一个方向，故两份主证书度数相等，所有同度候选的内部窗口相等。不同 H 的具体连续码不必相同。
2. **字典序。** 在共同窗口内，两个局部最小性检验排除了任一真键较小。先由有符号 Wadge 比较得到种子生成元 B、B′ 同度，再用内部序数三分性得到真实阶段 β = β′ 与真实标记 t = t′。由连续归约传递性得到两个下闭集相等；库中的 `Seed.unique` 与相对 Jensen 层唯一性给出两个实际种子、两个实际层分别相等。
3. **同一公式。** 读取固定三槽公式 χ(z,r,t)，按 [真实成员图](../src/References/Woodin/UltimateL_WoodinGHNormCertificateDiagram.lean) 读出指定 Jensen 层内的真值。不同名字、不同外壳和不同主证书均可。逐点一致不依赖先选一个成功图，原 x、f、g 仍用于合法性与配对，而不是添入一份证书或一张图作为定义的自由参数。

**尚待接入：** 将完整的原参数实数模板编译为实际候选谓词，验证其通过者给出 `GhNormCanonicalFrame` 的两个局部最小性检验和真实坍塌名字；另外仍需建立一份通过模板的规范证书。这里没有假设候选族一致，也没有推出实际比较集有 Suslin 树。
## 连续原像的实数化检验

[实际算术图](../src/References/Woodin/UltimateL_WoodinGHNormArithmeticDiagram.lean) 给出真实基、全体实数 R 与实际命名。有限基的载体可数；并入以 R 为根的传递壳后仍有 R 到载体的真实满射。对实码的定义检查有三个部分：总性、单值性和连续性。闭图本身不算连续性证明。

[具体解析器](../src/References/Woodin/UltimateL_WoodinGHNormConcreteParser.lean) 和 [主证书最小性公式](../src/References/Woodin/UltimateL_WoodinGHNormMainCheck.lean) 把这个检查接进实数模板。每个真实的有符号连续原像有代码。读原像时只有主证书那一列改变，固定算术图保留。最小性检查对每一个原始合法的有符号原像，从实数码读出一条反向归约。这一层的精确性已经证明，不需要把算术帮助图并进主证书的 Wadge 度数。

余下仍包括真实算术帮助图和完整原始合法谓词的最终绑定、不同候选的真实阶段及标记序数比较，以及把全部检查接进同一个正负定义；这里没有声明整个原证书谓词已编译。