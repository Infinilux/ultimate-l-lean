# Issue #30：固定 SCS 基础的独立下游验收

这里保存的是**已通过 Lean 的条件接口**及其精确源码闭包，不是固定 SCS 基础本身的证明，也不是整个专题分支的合并。

## 实际验收结果

- Lean 4.36.0，`-DwarningAsError=true`；YesMetaZFC 固定在 `fdf328e5e071457225cbe981b98f7091b7e341b5`。
- 1,545/1,545 个闭包模块严格通过：第 2 轮复用了 317 个已严格核验且依赖相同的编译结果，其他 1,228 个在该轮重新编译；[实际日志](replay-verified.log)。
- [Issue30CombinedAudit](Issue30CombinedAudit.lean) 实际组合原主线的 `WeakCollapse.trace_tests`、`gh_martin_relative_scs` 和 `gh_separation_of_marked_scs_martin`，只保留一个数学输入 `GhTraced (... GhMarkedSCSBasis ...)`，输出 `Cor38`、任意 universe 的 `¬ Candidate`，及保留 `Consistent conjectureTheory` 前提的 §3.9 不可证性结论。[实际公理日志](combined-audit-verified.log)。
- [CheckExternalIssue30](CheckExternalIssue30.lean) 独立检查五个实际接口的类型、公理，白名单只有 `propext`、`Classical.choice`、`Quot.sound`；两份检查入口在同一精确闭包上重新运行均 exit 0。[五接口实际日志](check-external-verified.log)。

## 为什么不直接覆盖专题分支

验收用的是两个原始 Git 提交：

| 来源 | 提交 | 模块数 |
|---|---|---:|
| main | [440606c09e73d0a3408f85933baaeb50603e1e02](https://github.com/Infinilux/ultimate-l-lean/tree/440606c09e73d0a3408f85933baaeb50603e1e02) | 466 |
| 专题 | [50cd8fe88d7aa700987ff3c4eade117d0453baf5](https://github.com/Infinilux/ultimate-l-lean/tree/50cd8fe88d7aa700987ff3c4eade117d0453baf5) | 1079 |

不需要 references 独有文件。两份共同源码保留专题版本：`UltimateL_CaptureSeed` 的 `FineSeedWithImages`、`UltimateL_BoundedHits` 的 `bounded_hits_of_chain`。它们保留旧接口并补充新结果，因此避免第一轮主线优先选择导致的实际未知标识符错误。

直接移植还需在专题中新增 71 个主线模块、置换 10 个不同版本的共享模块并登记入口。由于专题闭包外的其他备用路线尚未重新验证，这一提交不改共享源码、不改主 `lakefile.toml` 或全库 `CheckExternal.lean`。独立脚本从两个提交的真实 blob 取源，复验刚才的同一闭包；不会读取当前分支的混合版本冒充已验源码，也不会将未核验的备用路线计为通过。

## 复现

在有仓库授权的正常 Git checkout 内，首先保证上述两个提交在本地历史中（浅克隆需补齐）。工具不会自行取凭证、访问网络、修改 checkout 或 push。按仓库固定版本准备 Lean 4.36.0 和已编译的 YesMetaZFC。然后运行：

```sh
python3 scripts/check_issue30.py
```

脚本默认使用 checkout 的 `.lake/packages/YesMetaZFC`，校验依赖 commit，再从 `.lake/build/lib/lean` 读其已构建库。如果使用与该固定提交对应的官方预编译缓存，可显式提供其 `lib/lean` 目录，调用者需确保缓存的实际版本：

```sh
python3 scripts/check_issue30.py --deps /path/to/pinned/YesMetaZFC/lib/lean --jobs 2
```

脚本**默认不复用项目的任何 .olean**：它将核对 [七份 manifest](manifest/) 中每个 Git 提交/路径、blob SHA 和全部项目内 import，确认闭包恰为四个实际根的传递依赖，在新临时目录拓扑编译并执行两份验收。可用 `--output` 指定一个尚不存在的目录；低内存机器可降低 `--jobs`。完整首次冷编译耗时较长。编译失败即非零退出，日志在输出目录的 `logs` 中。

`--stage-only` 只检查源码，不代表 Lean 已证明。可在拥有先前同一固定闭包的 .olean 时用 `--source-dir` 与 `--existing-oleans` 另作 leaf audit，但这不代替冷编译。发布前另运行了该模式，全部源码 SHA 和两份检查入口均通过。

**仍待证明：** 在 `GhTraced` 的同一原模型和原 `x,f,g` 上，从真实可行见证推出存在满足原测试的 Suslin/co-Suslin 见证（`GhMarkedSCSBasis`）。没有把这个未证明输入写作全局公理。Issue #30 上游仍开放；不能据此宣布注 4.4 的完整 AC 结论或整个论文无条件形式化完毕。
