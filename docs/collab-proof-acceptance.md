# 证明交付验收（2026-12-22 快照）

基线：[`main@0b73ea9`](https://github.com/Infinilux/ultimate-l-lean/commit/0b73ea9aed56698bf95e758e1e0edb167684d445)。其 [Lean CI #7](https://github.com/Infinilux/ultimate-l-lean/actions/runs/51021283815) 的默认库、ExternalProofs、接口与公理检查均通过；该结论只适用于这个 SHA。

## 先排除重复工作

- [轨道递归](../UltimateL_SteelOrbitRecursion.lean)中的 `Measure.orbitIter_exists` 已覆盖模型自身 ω 上的 `n ↦ pⁿ`；[内部有限轨道词族](../UltimateL_SteelInternalOrbit.lean)由 `Measure.internal_orbit_family_exists` 构造。不要按旧交接说明从头重写；这两个引理不等于 `GroundSound`。
- 核对时，`codex/ground-sound-downstream@41f9a67` 较该基线领先 11 个提交、落后 0 个，涉及支持树、拒绝见证与重编码补树；`deepseek/countable-steel@a14296f` 领先 8 个、落后 5 个。未查到开放 PR；对这两个分支头按 push、pull_request 和 workflow_dispatch 查询均未返回 Actions 运行。未查到运行不代表构建失败，也不能用 main 的绿色结果代替分支验证。

## 验收后续补丁

1. 从当前 main 的精确 SHA 开始，先与活跃分支比较。把新增模块接进实际构建的目标；给关键定理加 `#check` 和 `#print axioms`，再用一个与原目标类型一致的 `example` 调用它。
2. 执行：

   ```sh
   lake update
   lake --wfail build
   lake --wfail build ExternalProofs
   lake env lean -DwarningAsError=true CheckExternal.lean
   ```

3. `#print axioms` 只输出依赖，不会自动按白名单拒绝。逐项检查公理输出与定理签名，区分公理依赖和 `GroundSound`、`ExtensionRepresentation`、`CodedDescent` 等显式前提。带前提的桥接引理通过检查，不代表相应前提已构造。记录精确 SHA 和运行链接。

[验收入口](../CheckExternal.lean) · [工作流](../.github/workflows/lean-ci.yml)
