# Woodin 4-1-1①: actual passing row

**Verified endpoint.** `gh_norm_hard_packed_passing` constructs a single real oracle satisfying the exact `GhNormCertPassingRow` interface. The inputs are the fixed test `x,f,g`, the actual `GhSlidingHard` case, the explicit `GhNormThetaZero` hypothesis and an original generator for the ambient model. The conclusion uses the original fixed witness's genuine global signed Wadge minimality in the ambient model, not a new minimum inside a countable hull. This is the passing-row half of certificate existence, not the whole of Remark 4.4.

- The contributor's `gh_norm_hard_fixed_od_real` and `gh_norm_real_named_reflection` are reused from the verified A1/A2 archive at `51c8d46e`. The conditional certificate interfaces come from `ea1c1272`; the new construction does not assume the interface it proves.
- `gh_norm_actual_generator_seed`: start with an original generator (not assumed to be the successful graph); its signed Wadge cone yields a real-named seed for the very same ambient model.
- `gh_norm_hard_certificate_window`: reflect the *fixed* ordinal-definition formula in a true Jensen stage with a native recursion certificate. Compile its stage read with the common interpreter from `588268d`. It reads the same original witness on **all** real inputs.
- `gh_norm_external_eval_on_pair`: tag the raw diagram in one lane, and the unique pair of local stage and ordinal names in another. The external code remains the pair of the original real row and the real input; renaming local objects does not change it. Neither the original real set nor the certificate is a free argument of the four-slot template.

**Not proved here.** A passing oracle need not be a canonical legal oracle. One must still (i) choose a suitable least legal main graph and genuine key within its signed degree window; (ii) verify the same three-real legality template on the chosen oracle and for arbitrary competitors and match it to the extensional-agreement theorem. No whole-paper conclusion or Suslin tree follows from this commit alone.

**Checks.** Lean 4.36.0 with warnings treated as errors, on the integrated new modules. The final theorem's axiom audit gives only `propext`, `Classical.choice`, and `Quot.sound`. No new axiom or placeholder was introduced. GitHub CI for the whole repository is a separate check.

## Canonical semantic selection

The fixed first-order class `GhNormActualRaw` binds all candidate data. It requires a genuine passing row among all ambient fixed tests, the signed downset of B (not necessarily E), its full seed, a true Jensen stage with a native recursion certificate, and a transitive real-named diagram with literal real anchors and exact metadata lanes. `gh_norm_hard_actual_raw` constructs such a packet directly from the hard branch and the displayed original assumptions.

`gh_norm_actual_raw_minimum` uses Separation twice (least main signed degree and least generator signed degree over the **entire** chosen main degree) and internal ordinal minimization twice (stage, tag). A single resulting packet attains all four minima and retains a globally passing row. No assumed least chart and no external well-foundedness of the model ordinals is used. `gh_norm_hard_selected_passing` supplies the resulting H. `gh_norm_selected_all_real_agree` proves pointwise agreement on **every** real code across selected main certificates, not just those coding a particular row.

Still open: a fixed three-real *syntactic* legality check with the required soundness and coverage for these actual packets. First-order definability in the ambient set theory is not the required real template. Therefore neither full 4-1-1(1) nor Remark 4.4 is asserted by these semantic results.

The first two syntax components are checked. `gh_norm_raw_chart_test_exact` uses only the raw oracle and the literal real parameters f,g. It recognizes an actual transitive collapsed chart with the fixed real names; a merely well-founded quotient or arbitrary alternative names do not suffice. `gh_norm_flat_seed_exact` is a bounded test for the full seed of a family of real sets; it recognizes the ambient transitive closure even in weak transitive named charts, rather than assuming that their internally computed transitive closures are correct. These are components, not a complete validity formula.

## Named parser

`ghNormShapeAt` is one finite real template for the actual native chart and Jensen metadata at ten real names: R, B, P, S, stage, D, tag, and the three recursion witnesses. The marked D and tag use the actual oracle labels rather than newly interchangeable literal names. `gh_norm_shape_at_exact` proves its semantics. `gh_norm_raw_key_named_iff` matches the exact intrinsic key to this finite shape, the exact signed cone and the original passing row. `gh_norm_covers_cone_exact` checks both directions of cone coverage through real codes and names, universally on literal real inputs; its remaining inputs are concrete bit decoders. The global three-free-real validator and uncountable-key comparison are separate tasks.


## Concrete raw legality and main-degree minimality

`gh_norm_concrete_raw_at` evaluates one actual finite real formula on the combined main/arithmetic packet. The ten names select R, B, P, S, the stage, the stage model, the frontier, and the three Jensen recursion witnesses. The check enforces the full ambient signed Wadge cone, not merely coverage of the rows already present, as well as a globally minimal passing row for the original fixed test. The two distinguished names agree with H's tag, including when some sets have multiple names.

`gh_norm_raw_exists_exact` hides all ten names via ordinary finite real quantification. It proves equivalence with **the same** intrinsic eligible family used by canonical minimization. `gh_norm_raw_main_minimum_exact` plugs that concrete formula into the native signed pullback checker and gives precisely its real-coded minimum-main clause. The arithmetic diagram is shared and unchanged in all pullbacks; only H's degree is minimized. Neither theorem asserts that a failing candidate passes, that the lexicographic stage/tag comparison is done, or that Remark 4.4 is proved.

Strict Lean 4.36.0 targeted checks for this batch are in [the audit](../verification/GH_NORM_RAW_SYNTAX.log).


## Hard-branch realization and exact downstream archive endpoint

`gh_norm_hard_checked_main_stage` starts with the actual θ₀=Θ hard-branch hypotheses. It constructs the arithmetic basis and its real-named chart, obtains a genuinely canonically selected H with a globally minimal original passing row, and checks the concrete raw and minimum-main formula in their actual two-lane packet. Its output has only the original three slots x,f,g; even the seven arithmetic names are existentially bound. An arbitrary invalid helper is not certified by this one-way construction. For a complete canonical-validity characterization the checked ordinal comparison, all key-minimum tests and helper admissibility still must be combined.

The five unchanged archive sources needed to expose `gh_norm_canonical_packed_of_trace` are now normal imported modules: `GHNormNativeColumn`, `GHNormMinimumNative`, `GHNormKeptLabels`, `GHNormPackedComparison`, and `GHNormCanonicalTrace`. They come verbatim from the collaborator's [conditional archive](https://github.com/Infinilux/ultimate-l-lean/blob/ea1c12721b36376399c8cd66425a963bc5deeed5/Woodin44-4-1-1-Lemmas1-2-Conditional-Lean.zip). That downstream endpoint explicitly requires both existence of an admitted passing certificate and agreement of every pair of valid certificates; importing it is not discharging those hypotheses.


## Concrete all-rival minimum-key test

`ghNormKeyMinimumAt` binds a genuine signed pullback code and ten rival object names. It tests the reverse reduction in the main degree window, interprets the very same raw certificate test in the rival's own pulled-back graph, compares the actual generators in both signed directions, then compares the two actual stage/tag ordinal keys through the shared validated ordinal diagram. The root identity lane is pinned. `gh_norm_key_minimum_at_exact` proves equivalence to the original `GhNormCanonicalFrame.minimum_key` statement, including arbitrary alternative presentations of the very same H. An arbitrary assigned earlier-key callback is not a hypothesis of this endpoint. This still requires the outer validator to supply the checked helpers, identity and a genuinely parsed root tuple.


## Completed hard-branch construction of the canonical family and comparison (① and ②)

The actual terminal is **`gh_norm_fixed_packed_of_trace`**. In the original countable relative trace model, from its UB seed and the explicit original hard branch with θ₀=Θ, it constructs the canonical real family D, a kept globally least successful row E′, the set of good labels, and an actual strict prewellordering comparison code T of the **input's original first omitted Wadge rank ζ**. It does not assume valid/eval templates, a passing row, an auxiliary ordinal diagram, a preselected arithmetic basis, an internally supplied generator, or that the chosen E′ equals the original E. The internal generator is rebuilt from the very same outer seed. `gh_norm_hard_fixed_packed` is the corresponding theorem for an arbitrary model with the intrinsic hard data and an explicit real-set generator.

The rank equality is substantive: `gh_norm_fixed_minimum_rank_unique` places two least successful graphs in one native ranking and transports between rankings. Strict inequality in either direction would contradict their actual two signed reductions. The packed strict comparison is unique for **fixed D** across all alternate label/rank presentations, including ranks denoted by different ordinal names.

**Scope:** no positive tree, membership of T in the old U, or contradiction for ③ is claimed here. Nor does this prove θ₀=Θ, the hard hypothesis in every model, or all of Remark 4.4. Strict checks: [combined endpoint audit](../verification/GH_NORM_HARD_FIXED_PACKED.log).
