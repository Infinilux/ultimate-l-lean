> 历史记录，保留当时的判断。当前证明范围见[证明路线](../PROOF_MAP.md)。

# UltimateL Countable Steel — v7 Source-Level Formalization Update

> **Verification Notice**: This archive was assembled in an environment without `lean` / `lake` installed. All 9 static patches and 10 new Lean 4.36.0 modules are **source-level and uncompiled**. Before marking them kernel-verified, run:
> ```bash
> lake --wfail build UltimateL ExternalProofs
> lake env lean -DwarningAsError=true CheckExternal.lean
> ```

## 1. Nine Static Compilation Fixes to v5/v6 Modules
1. `UltimateL_SteelOrbitAlgebra.lean:23`: replaced undefined `Set alpha` (no Mathlib) with `(alpha -> Prop) -> Prop`.
2. `UltimateL_SteelOrbitAlgebra.lean:115`: added `universe u` and `variable {M : Structure.{u}}` before `RQNodeData.chain_step_ed_pushforward` and `chain_iterated_ed_pushforward`.
3. `UltimateL_SteelOrbitAlgebra.lean:143`: replaced ASCII `/\` with Unicode `∧`.
4. `UltimateL_SteelRQAdapter.lean:146,175`: removed invalid named argument `(Z := Z)` from `RQOrbitPoolData`.
5. `UltimateL_SteelRQAdapter.lean:224`: changed `(d.badBranch_iff_descent x)` to `(d.badBranch_iff_descent (x := x))`.
6. `UltimateL_SteelRQAdapter.lean:185-189`: fixed `Rq_measure_pool_d` construction (upstream `YesMetaZFC` commit `fdf328e5...` requires 6 fields including `FilterZF.Cc_d ω X U`) by adding `(wκ : M.mem ω κ)` and using `completePool.countably_complete_l wκ`.
7. `UltimateL_SteelRQProjection.lean:106,111,123,127,131`: renamed Lean 4 reserved keyword binder `prefix` to `hprefix`.
8. `UltimateL_SteelGroundSound.lean:33,71`: replaced ASCII `<->` with Unicode `↔`.
9. `UltimateL.lean`: removed 5 cross-library imports of `ExternalProofs` modules (`UltimateL_SteelBoth`, `UltimateL_WoodinCut`, `UltimateL_SteelRQProjection`, `UltimateL_SteelOrbitAlgebra`, `UltimateL_SteelGroundSound`); added explicit `import UltimateL_SteelGroundSound` in `CheckExternal.lean`.

## 2. Ten New `sorry`-Free v7 Modules (Registered in `ExternalProofs`)
1. `UltimateL_SteelOrbitRecursion.lean`: Internal `ω` orbit recursion (`n ↦ p^n` as a single graph `H : ω → X^X` over possibly nonstandard `ω`, plus commutativity `orbitIter_comm`).
2. `UltimateL_SteelInternalOrbit.lean`: Internal finite orbit word map `W(n) : X → X^n` via `w_{m+1}(x) = w_m(p(x)) ∪ {(m, x)}` using `ZF.recursiveSequence_exists`, proving `internal_orbit_prefix_eq`, `internal_orbit_measure_prefix_ed_push`, and `internal_orbit_measure_prefix_rq_project`.
3. `UltimateL_SteelOrbitPool.lean`: `BoundedOrbitFamily`, `pool_small_of_surjection`, `rq_bad_candidate_cardinality_setup`, `BoundedOrbitFamily.toBadCandidateLabels`, and `exists_rq_kappa_budget`.
4. `UltimateL_SteelLabelTower.lean`: `InternalLabelMaps` and `InternalRealTower` (`buildRealTower`, `step_succ`, `labelTower_step`, `tower_projects`, `tower_ed_pushforward`) over possibly nonstandard `w`.
5. `UltimateL_SteelExtRep.lean`: `completeOn_pushforward`, `projects_of_intertwine`, `tagged_layer_support_exists` (`X = ⋃_{k ∈ w} ({k} × Z₀^k)` with prefix-restriction map `p : X → X`), `labels_exists_of_isOmega`, `labels_exists_in_tower`, and `normalized_of_leveled_system`.
6. `UltimateL_SteelCofinalHelpers.lean`: `map_id_of_baire`, `reduces_refl`, `reduces_congr`, `prefix_modulus`, `reduces_trans`, `FlipReduces`, `ub_compl`, `ground_compl`, and `ground_cofinal_of_either`.
7. `UltimateL_SteelHomogeneousBridge.lean`: `CommonBranch`, `not_descent_of_commonBranch`, `not_badBranch_of_commonBranch` (under `WellFounded M.mem`), plus `RangePairsOn`, `CoverDominates`, `rangePairs_of_dominates`, `CountableTowerTreeSelectionOn`, `countable_steel_of_selection_on`.
8. `UltimateL_SteelWFBridge.lean`: `WFMatching`, `WFWeak`, `WFComparison.ofSteel`, `theorem37_wf_of_steel`, `TraceTests.toWFComparison`, `cor38_of_traceTests`, `cor39_of_traceTests`.
9. `UltimateL_WoodinCodedHelpers.lean`: `trim_surjection_to_subset`, `surjection_to_rank_height`, `LocalTreeUB`, `LocalTreeBaire`, `localTreeUB_of_localTreeBaire`, `cut_surjection_up`, `coded_level_down_of_transitive`, `capture_from_coded_transitive_level`, `levelODAt_of_definable_ordinal`, `levelODAt_of_ja_ordinal`, and `codedWitness_of_level_surjection`.
10. `UltimateL_WoodinDescentEndToEnd.lean`: `no_obstruction_of_coded_descent`, `woodinPointwise_of_coded_descent`, `pointwise_of_coded_descent_factored`, `gap_not_constructible`, `cor38_of_coded_descent`, `cor39_of_coded_descent`.

## 3. Remaining Open Mathematical Obligations
- **GroundSound (`GroundTreeBaire`)**: (a) instantiate `BoundedOrbitFamily.OrbitSpec` as a concrete `set_predicate` binding `UltimateL_SteelInternalOrbit` + `UltimateL_SteelLabelTower` to construct `U_t` via `obtainₛ`; (b) prove `¬ Descent ↔ Td_measured_projection_d` and ground tree `T₀` representation; (c) complete alphabet unification onto a single ordinal `H` and first-orderize `rq_forcing_complements_l` inside `forces_of_countable_generics_l`.
- **ExtensionRepresentation / CountableTowerTreeSelection / GroundCofinal**: construct the `T`-complete homogeneous measure system in `M[J]` for an arbitrary `A ∈ (Γ∞)^{M[J]}` from the proper class of Woodin cardinals (`c.pc`), or prove `CoverDominates` + `RangePairsOn` / `GroundCofinalEither`.
- **Woodin §2.7(1) (`CodedDescent`)**: construct `(B, T, β, Y, f)` with local UB certificates and `LevelODAt` inside `H = HOD^{L(A, ℝ)}` without external well-foundedness or standard `ω`.
- **Arbitrary-Model Bridge (`TraceTests.{0}`)**: `WFSteel` + `WFMatching` + `WFWeak` discharges `theorem34_wf` and `theorem37_wf` on well-founded countable models, whereas `cor38_of_pointwise` / `cor39_of_pointwise` require `TraceTests.{0}` on arbitrary countable models of ZFC.
