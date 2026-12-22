# Poveda 的 Ultimate-L 论文：Lean 4 形式化

目标：形式化 Alejandro Poveda 的 *The Failure of the Ultimate-L Conjecture*，
从定态塔的基本工具开始，逐步证明技术定理 2.1，再校对 Tower Sealing 和结论的推导。

这是一份起步仓库，不是论文主定理的形式化证明。

- Lean：`4.36.0`。
- [YesMetaZFC 固定版本](https://github.com/lanxinge/YesMetaZFC/tree/fdf328e5e071457225cbe981b98f7091b7e341b5)。
- `UltimateL.lean`：复用两种定态塔、可数塔良基性及捕获条件的上游声明。不是对 Poveda 的新力迫的实现。

## 构建

```sh
lake update
lake --wfail build
```

## 待完成

1. 原样定义论文 §2 的 `X(A*)` 边条件力迫，证明所需闭包、投影与捕获性质。
2. 证明覆盖引理 2.12；构造从 `X*` 得到的局部泛型，并与上游定态塔表示对齐。
3. 证明引理 2.17 的泛型超幂因子映射及所需满射性，分别核对全塔与可数塔。
4. 证明定理 2.1 中的反射和比较结论，再完成 Tower Sealing 与 Ultimate-L 推论。

## 第一批核验快照

18 个 Lean 源码模块已与固定的 YesMetaZFC 版本一起通过 Lean 4.36.0 的
`lake --wfail build`。它们覆盖定态塔预备结果、条件式闭性与覆盖、
局部泛型、超幂分解、树保持与内模型超紧性传递。
部分结果明确以额外接口或假设为前提；不要将这些模块计为主定理
或论文全部原编号命题的完整形式化。
