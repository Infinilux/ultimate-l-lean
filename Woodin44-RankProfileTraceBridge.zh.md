# Woodin 注 4.4 正面路线①：同一原模型和已知的源树入口

**严格核验的同模型接口。** [`UltimateL_WoodinRankProfileOriginalModel.lean`](src/References/Woodin/UltimateL_WoodinRankProfileOriginalModel.lean) 的
`gh_rank_profile_same_original_model` 以原种子、外层种子和 A ∈ D 为输入。
它在 D 里重新构造 TC({A, ℝ})，证明展开后正是原种子，
并构造 N 到 D 内部该 Jensen 类的双射。这个双射逐集合保持原值，保持成员关系，
并把原实数对象送到同一个实数对象。因此固定的 (x, f, g, E) 没有被换成另一个模型或另一个见证。
该引理用钉住的 Lean 4.36.0 严格检查，只依赖
`propext`、`Classical.choice` 和 `Quot.sound`。没有重证 24f98c1 的回传。

## ①：实际 trace 专门化已通过 Lean

[`gh_trace_leftmost_profile_cover`](src/References/Woodin/UltimateL_Woodin44TraceProfileTree.lean)
接入同一个 `gh_trace_common_ad_scale_cover`，并返回实际的 `D=L(Γ,ℝ)`、AD、同实数全映射、
逐集合不变的原 `E`、恒等连续归约、原正树的真实左枝核心、剖面列序数 `α` 与投影恰好为原 `E` 的普通新树。
同模型接口逐集合保留原参数；这一步没有改写固定测试。

目标分支 `GHTraceScaleJoin` 的 **774/774** 原有项目依赖按精确 Git blob 重放；
新专门化在 Lean 4.36.0 的 warnings-as-errors 检查中退出 0，公理审计只有 `propext`、`Classical.choice`、`Quot.sound`。
`source` 是既有 trace 入口的逐项 UB 标度输入，可由下列 `references@79c084f` 已证明的 `gh_ub_scale` 提供；
未把那 73 项 references-only 源文件合并到此分支，也未声称其混合依赖已重跑。

② 仍需界实际选定源的剖面列，或者从统一分类直接重标。不能对任意同投影原树声称此界；
仓库的[源依赖记录](Woodin44-ProfileSourceDependence.zh.md)给出一个有明确额外条件的坏源例。

## 真实 trace/UB 源树的两个模块边界

1. 目标分支上的 `UltimateL_WoodinGHTraceScaleJoin` 中
   `gh_trace_common_ad_scale_cover` 以实际 `Trace`、`TopGamma` 和 UB 种子为输入，
   取同一个 D = L(Γ, ℝ)。结论有 D ⊨ AD、
   全且逐集合恒等的 N → D、同一个真实实数对象，
   以及对原 E 精确的普通序数树。该引理的
   `source` 参数要求 ambient UB 集具有 `GhIndividuallyUBScale`，
   不要求该旧树的字母表小于原 Θᴺ。
   对单个固定 E，也可在同一个 D 内用 `gh_trace_suslin_of_ub_scale`。
2. 这个 `source` 的已证实现是
   [`gh_ub_scale`，references@79c084f](https://github.com/Infinilux/ultimate-l-lean/blob/79c084f9df3ff5845f623b4f91df620f3caba0c9/src/References/Woodin/UltimateL_WoodinGHTracedScaleSource.lean)。
   它用的是同一个 ambient ZFC 的 `count`、真类 Woodin `pc`、实际 Baire `real`、
   `sub` 与 `ub`，给出所需的 `GhIndividuallyUBScale`。
   即 `fun B sub ub => gh_ub_scale C count pc real sub ub`，不调用未形式化的 Σ₁ 反射，
   不要求目标秩剖面树，也不要求标签上界。此实现位于指定的 references 提交；
   不能把目标分支尚未带入的模块说成已合并或已在目标分支重新核验。

## 交给②的数据

候选 B 是 D 里字面同一个 E，连续归约就是实数上的恒等映射。
新的普通树只写每个有限实数前缀处、实际负实数截面秩剖面的局部类号。
相邻节点可以来自不同原来枝；唯一跨层检验是对仍匹配的负实数秩严格下降。
由原枝的实际局部类号给正向，负向由模型内实际秩值集的 Foundation 给出。
详见 [秩剖面树](Woodin44-RankProfileTree.zh.md) 和
`gh_rank_profile_tree_from_source`、`gh_rank_profile_source_tables`。
②要界的是该实际编号的值域序数 α（每个固定实数前缀的剖面列序型之并），
证明 α < Θᴺ。旧树字母表、原树所有标签的并与读取出来的秩值范围 η
均不是新树的字母表，毋须界它们。这里不声称这个严格界已证。

## 依赖清单（未批量导入）

按目标分支基线 `95383aad751852f8b9732013c6b9d98dfac566e5` 的源码优先，
缺失项取 `references@79c084f9df3ff5845f623b4f91df620f3caba0c9`：
目标内 `GHTraceScaleJoin` 的精确导入闭包有 774 个项目模块；
加上已证的 `gh_ub_scale` 入口，共 1,527 个，其中以下 73 个只有 pinned references 才有。
这是源码依赖核对列表，不表示混合分支已编译。没有向目标分支批量复制这些文件。

- `src/References/Woodin/UltimateL_WoodinGHInfinitaryCompare.lean` · `3351d2160fabd7f8a229c87c58fe05d380f6c1eb`
- `src/References/Woodin/UltimateL_WoodinGHInfinitaryCompression.lean` · `665a517fe2dbb4905983a0bd515d495d177cdc70`
- `src/References/Woodin/UltimateL_WoodinGHInfinitaryCut.lean` · `341f4ceba6bff45aad1d9b7a8663e8005c5ec245`
- `src/References/Woodin/UltimateL_WoodinGHInfinitaryFields.lean` · `ea13e9bb3ec1c70d07536ff5a06d2e115b300a8f`
- `src/References/Woodin/UltimateL_WoodinGHInfinitaryHeight.lean` · `6ae0ec82394a54e458f0460e1dfedd6152cc8edb`
- `src/References/Woodin/UltimateL_WoodinGHInfinitaryIndex.lean` · `a486caffc91e4382f5c70110695c693488513d96`
- `src/References/Woodin/UltimateL_WoodinGHInfinitaryLocal.lean` · `758b9a1c7f5240053da504616112c7f2795793c1`
- `src/References/Woodin/UltimateL_WoodinGHInfinitaryNames.lean` · `fb5f07e6dfc51e552eaa373813cfbe97469e3442`
- `src/References/Woodin/UltimateL_WoodinGHInfinitaryNetwork.lean` · `314d0cd1c2592048720dc5098e92c238ffda2f73`
- `src/References/Woodin/UltimateL_WoodinGHInfinitaryPayload.lean` · `59d92ce60eafac1e4177d9cf6469e4b3e66c6483`
- `src/References/Woodin/UltimateL_WoodinGHInfinitaryPrefix.lean` · `a1e486c33eac5dec87f8248ee992d16c30ca0b3c`
- `src/References/Woodin/UltimateL_WoodinGHInfinitaryPure.lean` · `db2467bc1b3c48b2958b2dfee1a805171bf1efb9`
- `src/References/Woodin/UltimateL_WoodinGHInfinitaryRead.lean` · `717003479c7dec0abbacb8d5f88b6deddb2299a5`
- `src/References/Woodin/UltimateL_WoodinGHInfinitaryRelabel.lean` · `6209944350ff620aca7d58b105156494007c1424`
- `src/References/Woodin/UltimateL_WoodinGHInfinitarySources.lean` · `4ab314109f989c8eab0eb8219a567401eed37c9e`
- `src/References/Woodin/UltimateL_WoodinGHInfinitarySurvival.lean` · `478701ab8ef9c1385de12a2a221ad60ee4e7c554`
- `src/References/Woodin/UltimateL_WoodinGHInfinitaryTrace.lean` · `9b7e10434982f9bfe5f69c30a1eda1c02170bdd8`
- `src/References/Woodin/UltimateL_WoodinGHInfinitaryTree.lean` · `52a8bc62fd933ef5feb32b71b35eb7d52fc3893b`
- `src/References/Woodin/UltimateL_WoodinGHInfinitaryTuple.lean` · `b9ca28c36c7cb3f931ec60f9ab38e2fb59bba650`
- `src/References/Woodin/UltimateL_WoodinGHLocalADPlus.lean` · `9c2956968964f1c3fb4b8a9a1c42ff941c5bfe13`
- `src/References/Woodin/UltimateL_WoodinGHOrdinalGameArena.lean` · `b5b6f38f3337bb99b0001237c53d830797b8104a`
- `src/References/Woodin/UltimateL_WoodinGHOrdinalGameBallot.lean` · `76e9756541d4ec6fe1989562799d25d5f3b07dac`
- `src/References/Woodin/UltimateL_WoodinGHOrdinalGameDetermined.lean` · `b6a3e5737da07ff63e618f0394cb8f48da8bb83b`
- `src/References/Woodin/UltimateL_WoodinGHOrdinalGameGuide.lean` · `82de294ff8accfa61d5e02c8536c8ddbea7e1d77`
- `src/References/Woodin/UltimateL_WoodinGHOrdinalGameLift.lean` · `2d8218452cec9c7904e91f39ed2903372889d14d`
- `src/References/Woodin/UltimateL_WoodinGHOrdinalGamePolicy.lean` · `4fa6b4e045e070b776b7d5b1b7ccb358d49dbf18`
- `src/References/Woodin/UltimateL_WoodinGHOrdinalGameProjection.lean` · `1534c3be6f89cff4e460b0714472f08450b954f4`
- `src/References/Woodin/UltimateL_WoodinGHOrdinalGameRank.lean` · `d3a730d45be2b3c32d5115afc10f30ce64dfa9f3`
- `src/References/Woodin/UltimateL_WoodinGHOrdinalGameSafety.lean` · `314a6d62dec76c86083229c74bb4389831968b84`
- `src/References/Woodin/UltimateL_WoodinGHOrdinalGameSchedule.lean` · `7acce4564bc6cda28bd71fb4eb03bf0d71ca7451`
- `src/References/Woodin/UltimateL_WoodinGHOrdinalGameSecond.lean` · `d5927fdc33f050ada4b46f0e2495e5d06bebae69`
- `src/References/Woodin/UltimateL_WoodinGHOrdinalGameThread.lean` · `cb883b645d247fec6b28f32981d6ab4dcc51de74`
- `src/References/Woodin/UltimateL_WoodinGHTraceDC.lean` · `74a6b21e96148ad4e48a38700a82ce48a915c0fe`
- `src/References/Woodin/UltimateL_WoodinGHTraceDCDecoder.lean` · `4446d1233470162b17c72ac64c5cfe446d75e035`
- `src/References/Woodin/UltimateL_WoodinGHTraceDCPath.lean` · `3b47ff482814043f023909d66e52a7b37ceb403c`
- `src/References/Woodin/UltimateL_WoodinGHTraceDCReplay.lean` · `eb2ef8b1daebc0788d222dcb5ef61b38977e0420`
- `src/References/Woodin/UltimateL_WoodinGHTracedRankSource.lean` · `665319410fba2cb2d86ffe352844ec340c20eff7`
- `src/References/Woodin/UltimateL_WoodinGHTracedScaleSource.lean` · `d6d12c0a510f0c19628baf8132689642ee899ce7`
- `src/References/Woodin/UltimateL_WoodinGHTraceOmega.lean` · `3a590c3de7d64803f79b80177c3fb911abfd9f52`
- `src/References/Woodin/UltimateL_WoodinGHTraceOmegaCover.lean` · `39a35d52cdd7be130a126845695b08fa7ef93a1f`
- `src/References/Woodin/UltimateL_WoodinGHTraceOmegaSeed.lean` · `19889809bfff88090ea99a45a18296b59722420a`
- `src/References/Woodin/UltimateL_WoodinGHTraceOmegaWords.lean` · `f657effd4be5a246715d56f37453f4a31d240e0b`
- `src/References/Woodin/UltimateL_WoodinGHUBAlignedFunctions.lean` · `3c411ff8285a0afc1041a18f2f871be71e785352`
- `src/References/Woodin/UltimateL_WoodinGHUBAlignedOrder.lean` · `b046092b75b8c39827418159de5e8e4ef4b922cc`
- `src/References/Woodin/UltimateL_WoodinGHUBCommonDomain.lean` · `a9e1322e532f05bc2cd49b89250f776563a4f5d7`
- `src/References/Woodin/UltimateL_WoodinGHUBCompareTransport.lean` · `ee23fded32dff7405ee58ad5347a5bf8cbfc75cf`
- `src/References/Woodin/UltimateL_WoodinGHUBDecisionOpen.lean` · `e9372faf7e42bb4f3601231effac39d11c2ffb9c`
- `src/References/Woodin/UltimateL_WoodinGHUBFixedPresentation.lean` · `6bd5cd0b160cca3a9f92e6e7917be5254c42ac8a`
- `src/References/Woodin/UltimateL_WoodinGHUBFixedScale.lean` · `242d25a3305412d79f8426d47476c12546237645`
- `src/References/Woodin/UltimateL_WoodinGHUBGroundSelection.lean` · `a5bf692ec6a23514397504df6fd39467318a2f56`
- `src/References/Woodin/UltimateL_WoodinGHUBLabelBound.lean` · `ad1d2b34d68d378f3a99d6df76a65355fe02a932`
- `src/References/Woodin/UltimateL_WoodinGHUBLabelRelation.lean` · `f6c8d2bcbd2ad85a3711a22112f45dea11c83342`
- `src/References/Woodin/UltimateL_WoodinGHUBMeetingArena.lean` · `20bc236fa5552ef713db42085c861e69c6cf0bc3`
- `src/References/Woodin/UltimateL_WoodinGHUBMeetingHull.lean` · `4f3a741676583be9947a17a18055b959f9d0a3b4`
- `src/References/Woodin/UltimateL_WoodinGHUBMeetingSeed.lean` · `4e639081c16869512a5730f2721fbc779b84ef94`
- `src/References/Woodin/UltimateL_WoodinGHUBMeetingSlots.lean` · `7a571d8e4833e5efeac0c4ef779bbad0b6000f43`
- `src/References/Woodin/UltimateL_WoodinGHUBMeetingStationary.lean` · `2c61f59cd1944678d80b533d6b849c199a953890`
- `src/References/Woodin/UltimateL_WoodinGHUBMeetingThread.lean` · `353b3e60891a9c3b82958b133e4b7da7d7be7150`
- `src/References/Woodin/UltimateL_WoodinGHUBMSBuild.lean` · `05ecf72f7fe66ca5dc40b7b81ebcaed691205777`
- `src/References/Woodin/UltimateL_WoodinGHUBMSChecks.lean` · `26369d45fdd8cee37ab77cfc0ec9b1c9557dba1d`
- `src/References/Woodin/UltimateL_WoodinGHUBMSFiniteTree.lean` · `55ce49df0ab4c0556e129b9628c720dec779cea0`
- `src/References/Woodin/UltimateL_WoodinGHUBMSHeight.lean` · `f2279b73476cedbb05ecf94802a50fdfc5b1bdf6`
- `src/References/Woodin/UltimateL_WoodinGHUBMSRKTree.lean` · `043aa6835b7b28fe2e6cde16cc40f387d69d03bd`
- `src/References/Woodin/UltimateL_WoodinGHUBOldGeneric.lean` · `3de220f1540b653591cf133f23d0409ecc37acbe`
- `src/References/Woodin/UltimateL_WoodinGHUBQuotientFixed.lean` · `8ab78e35f3c3032d318045e5974f0942c153420d`
- `src/References/Woodin/UltimateL_WoodinGHUBRepresentativeRows.lean` · `b64852fe69699a52fd2959ff0e4b98380c97d75e`
- `src/References/Woodin/UltimateL_WoodinGHUBRKAlignment.lean` · `3118641a306c75f21afd8a7ab8cd0a831e92d6c7`
- `src/References/Woodin/UltimateL_WoodinGHUBRKLabels.lean` · `954649a574bb25d536b840f3b660b9c3621e1362`
- `src/References/Woodin/UltimateL_WoodinGHUBSelectedPoint.lean` · `84a08d9d81790f8806c66b4a1f47cdd20ed59ddf`
- `src/References/Woodin/UltimateL_WoodinGHUBTopologyCut.lean` · `9536f530a9c2ff3bacafe3af222e8d7f1563210f`
- `src/References/Woodin/UltimateL_WoodinGHUBTowerAgreement.lean` · `67b6d8cb304f128767ea1ad29b06b209b6a2e594`
- `src/References/Woodin/UltimateL_WoodinGHUBTowerCertificate.lean` · `22aebf98d6be757b759f2f399332b38fd8f46c78`
- `src/References/Woodin/UltimateL_WoodinGHUBTowerTranspose.lean` · `57fcd721e98f67ee878516ee08532f69a0d2b135`
