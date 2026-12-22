import UltimateL_TdTowerBuild
import UltimateL_TdSections
import UltimateL_TdComplete
import UltimateL_SteelMeasuredSound
import UltimateL_SteelForcingLift

/-!
# Downstream `GroundSound` / `GroundTreeBaire` / `GroundMeasuredBridge` chain

Connects the Focus Sprint modules:
- `UltimateL_TdTowerBuild` (`InternalRealTower.buildTdTower`),
- `UltimateL_TdSections` (`InternalRealTower.sections_of_base_measure_one`),
- `UltimateL_TdComplete` (`DescRepsToSteelBridge`, `rq_measure_tower_of_complete_pool`,
  `rq_thread_complete_of_mem_A`),
- `UltimateL_SteelMeasuredSound` (`groundSound_of_pool_and_measured_bridge`,
  `sound_of_measured_complement_lift`), and
- `UltimateL_SteelForcingLift` (`unify_ground_pair_exact`,
  `qComplements_of_empty_or_checked`),

assuming the two remaining isolated bridge lemmas (`base_hit` and
`DescRepsToSteelBridge`) as explicit named fields in minimal `Prop`-valued
hypothesis bundles (zero `sorry`, zero new axioms).

Main verified theorems:
1. `TowerCompletionHyp.toMeasuredProjection`:
   `InternalRealTower.buildTdTower` + `base_hit` + `DescRepsToSteelBridge`
   → `Td_measured_projection_d ω d.X Q D U_t x`.
2. `TowerCompletionHyp.toProjectionBranch`:
   extends (1) via `Td_measured_projection_d.branch_l` → `Tp_projection_d`.
3. `groundSound_of_downstream_data`:
   `DownstreamGroundSoundData.{u}` → `GroundSound.{u}`.
4. `groundTreeBaire_of_downstream_data`:
   `DownstreamGroundSoundData.{u}` → `GroundTreeBaire.{u}`.
5. `groundMeasuredBridge_of_downstream_data`:
   `DownstreamGroundSoundData.{u}` → `GroundMeasuredBridge.{u}`.
6. `ground_chain_of_downstream_data`:
   `DownstreamGroundSoundData.{u}` →
   `GroundSound.{u} ∧ GroundTreeBaire.{u} ∧ GroundMeasuredBridge.{u}`.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open UltimateL.Intro

universe u
variable {M : Structure.{u}}

section SingleRealChain

/-- Minimal per-real bridge bundle isolating the two remaining lemmas:
1. `base_hit`: base measure-one hit condition feeding
   `InternalRealTower.sections_of_base_measure_one`, and
2. `desc_bridge`: `DescRepsToSteelBridge` feeding `rq_thread_complete_of_mem_A`.

Every other ingredient (`N : ω → U_t`, pointwise `Ed_push_d` spec,
`Td_coherent_tower_d`, `Rq_complete_pool_d`, `Rq_measure_tower_d`) is
constructed automatically from `tw.buildTdTower`. -/
structure TowerCompletionHyp
    (Z : M.Models ZF)
    {ω R A κ x Q D : M.Domain}
    (hw : M.IsOmega ω)
    (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω R)
    (d : RQNodeData (M := M) ω R A κ)
    (m : InternalLabelMaps (M := M) d)
    (hx : M.mem x R)
    (tw : InternalRealTower (M := M) d m x) where
  oκ : M.IsOrdinal κ
  wκ : M.mem ω κ
  θ : M.Domain
  H_words : M.Domain
  space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω d.X H_words
  oθ : M.IsOrdinal θ
  size_bound : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) θ H_words
  /-- Bridge Lemma 1 (`base_hit`): for every internal `n ∈ ω`, `s = x ↾ n`, and
  `μ = towerGraph(n)`, there is a `μ`-measure-one set whose orbit image is
  covered by `D`-tagged words zipped with `s`. -/
  base_hit : ∀ U_t N,
    Fn0_d (M := M) ω U_t N →
    Td_coherent_tower_d d.X N →
    ∀ n s μ,
      M.mem n ω →
      Rd_entry_d n s tw.prefixGraph →
      Rd_entry_d n μ tw.towerGraph →
      ∃ U Xn gn R_hit,
        Rd_entry_d n U N ∧
        Rq_words_d n d.X Xn ∧
        Fn0_d d.X Xn gn ∧
        Ed_push_d d.X Xn μ gn U ∧
        M.mem R_hit μ ∧
        ∀ a, M.mem a R_hit →
          ∀ v, Rd_entry_d a v gn →
            ∃ q, M.mem q D ∧ Fn0_d n Q q ∧ Td_zip_d s v q
  /-- Level alignment for the constructed pool measure sequence `N`. -/
  aligned : ∀ U_t N,
    Fn0_d (M := M) ω U_t N →
    Td_coherent_tower_d d.X N →
    ∀ n U X m', Rd_entry_d n U N → Rq_words_d m' d.X X →
      FilterZF.Maximal_d (ℳ := M) X U → m' = n
  /-- Bridge Lemma 2 (`DescRepsToSteelBridge`): any descending ordinal-valued
  function sequence `Rq_desc_reps_d` on `N` yields a Steel `Descent` witness
  on `d.measures`. -/
  desc_bridge : ∀ U_t N,
    Fn0_d (M := M) ω U_t N →
    Td_coherent_tower_d d.X N →
    DescRepsToSteelBridge (M := M) (ω := ω) (P := d.X) (θ := θ) (N := N) d x

/-- Assemble `Td_measured_projection_d ω d.X Q D U_t x` directly from
`InternalRealTower.buildTdTower`, `base_hit`, and `DescRepsToSteelBridge`. -/
theorem TowerCompletionHyp.toMeasuredProjection
    (Z : M.Models ZF) (CM : M.Models ZFC)
    {ω R A κ x Q D : M.Domain}
    {hw : M.IsOmega ω}
    {real : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω R}
    {d : RQNodeData (M := M) ω R A κ}
    {m : InternalLabelMaps (M := M) d}
    {hx : M.mem x R}
    {tw : InternalRealTower (M := M) d m x}
    (hyp : TowerCompletionHyp Z hw real d m hx tw (Q := Q) (D := D))
    (hA : M.mem x A) :
    ∃ U_t,
      RQOrbitPoolData (M := M) (ω := ω) (P := d.X) (U_t := U_t) d ∧
      Td_measured_projection_d ω d.X Q D U_t x := by
  obtain ⟨_, _, _, U_t, _, _, N, _, _, _, _, _, _, _, _, _, _, _, hN, _, _, coh, pool⟩ :=
    tw.buildTdTower Z hw real d m hx
  have complete_pool : Rq_complete_pool_d ω d.X κ U_t :=
    RQOrbitPoolData.toCompletePool (M := M) Z d hyp.oκ pool
  have tower : Rq_measure_tower_d ω d.X U_t N :=
    rq_measure_tower_of_complete_pool hN coh complete_pool hyp.wκ (hyp.aligned U_t N hN coh)
  have sections : ∀ n, M.mem n ω → ∃ E, Td_section_test_d ω d.X Q D x N n E :=
    tw.sections_of_base_measure_one Z hN (hyp.base_hit U_t N hN coh)
  have complete :=
    rq_thread_complete_of_mem_A Z CM hw hyp.space hyp.oθ hyp.size_bound tower d
      (hyp.desc_bridge U_t N hN coh) hx hA
  exact ⟨U_t, pool, N, hN, sections, coh, complete⟩

/-- End-to-end positive projection branch from `TowerCompletionHyp` via
`Td_measured_projection_d.branch_l`. -/
theorem TowerCompletionHyp.toProjectionBranch
    (Z : M.Models ZF) (CM : M.Models ZFC)
    {ω R A κ x Q F D : M.Domain}
    {hw : M.IsOmega ω}
    {real : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω R}
    {d : RQNodeData (M := M) ω R A κ}
    {m : InternalLabelMaps (M := M) d}
    {hx : M.mem x R}
    {tw : InternalRealTower (M := M) d m x}
    (hyp : TowerCompletionHyp Z hw real d m hx tw (Q := Q) (D := D))
    (pair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Q ω d.X)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω Q F)
    (fx : Fn0_d ω ω x)
    (hA : M.mem x A) :
    ∃ U_t,
      RQOrbitPoolData (M := M) (ω := ω) (P := d.X) (U_t := U_t) d ∧
      Tp_projection_d (kp_pair_l (ZF.modelsKP Z)) ω ω Q F D x := by
  obtain ⟨U_t, pool, meas⟩ := hyp.toMeasuredProjection Z CM hA
  exact ⟨U_t, pool, Td_measured_projection_d.branch_l Z CM meas hw pair words fx⟩

end SingleRealChain

section GlobalGroundSoundChain

/-- Minimal global hypothesis bundle parametrizing the downstream
`GroundSound` → `GroundTreeBaire` → `GroundMeasuredBridge` chain.

Bundles the two remaining isolated bridge lemmas (`base_hit` and
`DescRepsToSteelBridge` via `measured_iff` / `TowerCompletionHyp`) together
with the ground-pool cardinality data and forcing-side `ForcesChecked`
certificate for `QComplements`. -/
structure DownstreamGroundSoundData : Prop where
  build : ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ R,
    Baire_d (pairs c.C) c.w R →
    ∀ A, c.M.MemberSubset A R →
      (∀ T, Nonempty (RQNodeData (M := c.M) c.w R A T)) →
      ∀ B U, Cond_order_d c.M B U B →
        ∃ (κ P U_t W τ Q_tree Y_tree T₀ : c.M.Domain),
          c.M.IsOrdinal κ ∧ c.M.mem c.w κ ∧
          c.M.CardinalLessOrEqual (pairs c.C) U_t c.w ∧
          c.M.IsPowerSetOf W c.w ∧
          c.M.CardinalLessOrEqual (pairs c.C) W τ ∧
          c.M.mem τ κ ∧
          ∃ (d : RQNodeData (M := c.M) c.w R A κ),
            RQOrbitPoolData (M := c.M) (ω := c.w) (P := P) (U_t := U_t) d ∧
            (∀ x, Fn0_d c.w c.w x →
              (c.M.mem x A ↔ Td_measured_projection_d c.w P Q_tree T₀ U_t x)) ∧
            (∀ x, Fn0_d c.w c.w x →
              (Tp_projection_d (pairs c.C) c.w c.w Q_tree Y_tree T₀ x ↔ c.M.mem x A)) ∧
            ∀ (gc : RQGroundComplement (ZFC.models_zf_l c.C) c.w R A κ P U_t Q_tree Y_tree T₀)
              (H Y F ι₀ ι₁ : c.M.Domain),
              c.M.IsOrdinal H →
              c.M.IsCartesianProduct (pairs c.C) Y c.w H →
              Fseq_space_d (pairs c.C) c.w Y F →
              c.M.IsSetInjectionFromTo (pairs c.C) ι₀ P H →
              c.M.IsSetInjectionFromTo (pairs c.C) ι₁ gc.Λ H →
                ∃ (pair₀ : c.M.IsCartesianProduct (pairs c.C) Q_tree c.w P)
                  (pair₁ : c.M.IsCartesianProduct (pairs c.C) gc.H_tree c.w gc.Λ)
                  (space₀ : Fseq_space_d (pairs c.C) c.w Q_tree Y_tree)
                  (space₁ : Fseq_space_d (pairs c.C) c.w gc.H_tree gc.R₀)
                  (tree₀ : Tree_d Y_tree T₀)
                  (tree₁ : Tree_d gc.R₀ gc.T₁),
                  let _ := pair₀; let _ := pair₁; let _ := space₀; let _ := space₁
                  let _ := tree₀; let _ := tree₁
                  ∀ (H' Y' F' T₀' T₁' : c.M.Domain),
                    GroundPair (ZFC.models_zf_l c.C) c.w R A H' Y' F' T₀' T₁' →
                    ((∃ b, c.M.mem b B) →
                      ForcesChecked B U complement_m (fun i => [c.w, Y', F', T₀', T₁'].get i))

/-- Derive `GroundSound.{u}` from `DownstreamGroundSoundData.{u}` by combining
`groundSound_of_pool_and_measured_bridge`, `unify_ground_pair_exact`, and
`qComplements_of_empty_or_checked`. -/
theorem groundSound_of_downstream_data
    (data : DownstreamGroundSoundData.{u}) :
    GroundSound.{u} := by
  apply groundSound_of_pool_and_measured_bridge
  intro c wf R real A sub hnode B U ord
  obtain ⟨κ, P, U_t, W, τ, Q_tree, Y_tree, T₀, oκ, wκ, small, power, size, τκ,
    d, pool, measured_iff, proj₀_iff, liftPair⟩ := data.build c wf R real A sub hnode B U ord
  refine ⟨κ, P, U_t, W, τ, Q_tree, Y_tree, T₀, oκ, wκ, small, power, size, τκ,
    d, pool, measured_iff, proj₀_iff, ?_⟩
  intro gc H Y F ι₀ ι₁ oH pair space hι₀ hι₁
  obtain ⟨pair₀, pair₁, space₀, space₁, tree₀, tree₁, q_checked⟩ :=
    liftPair gc H Y F ι₀ ι₁ oH pair space hι₀ hι₁
  obtain ⟨e₀, he₀⟩ := exists_coord_inj (ZFC.models_zf_l c.C) pair₀ pair hι₀
  obtain ⟨e₁, he₁⟩ := exists_coord_inj (ZFC.models_zf_l c.C) pair₁ pair hι₁
  obtain ⟨T₀', _tree₀', _nodes₀', p₀'⟩ :=
    recode_tree_of_inj (ZFC.models_zf_l c.C) real.1 he₀ space₀ space tree₀
  obtain ⟨T₁', _tree₁', _nodes₁', p₁'⟩ :=
    recode_tree_of_inj (ZFC.models_zf_l c.C) real.1 he₁ space₁ space tree₁
  have gp : GroundPair (ZFC.models_zf_l c.C) c.w R A H Y F T₀' T₁' :=
    ⟨real, pair, space, _tree₀', _tree₁', fun x fx =>
      ⟨(p₀' x).trans (gc.proj₀ x fx), (p₁' x).trans (gc.proj₁ x fx)⟩⟩
  exact ⟨T₀', T₁', gp, qComplements_of_empty_or_checked (q_checked H Y F T₀' T₁' gp)⟩

/-- Derive `GroundMeasuredBridge.{u}` directly from `DownstreamGroundSoundData.{u}`. -/
theorem groundMeasuredBridge_of_downstream_data
    (data : DownstreamGroundSoundData.{u}) :
    GroundMeasuredBridge.{u} :=
  (groundMeasuredBridge_iff_groundSound.{u}).mpr (groundSound_of_downstream_data data)

/-- Derive `GroundTreeBaire.{u}` directly from `DownstreamGroundSoundData.{u}`. -/
theorem groundTreeBaire_of_downstream_data
    (data : DownstreamGroundSoundData.{u}) :
    GroundTreeBaire.{u} :=
  (groundMeasuredBridge_iff_groundTreeBaire.{u}).mp (groundMeasuredBridge_of_downstream_data data)

/-- Full downstream equivalence chain in one theorem:
`GroundSound.{u} ∧ GroundTreeBaire.{u} ∧ GroundMeasuredBridge.{u}`. -/
theorem ground_chain_of_downstream_data
    (data : DownstreamGroundSoundData.{u}) :
    GroundSound.{u} ∧ GroundTreeBaire.{u} ∧ GroundMeasuredBridge.{u} :=
  let gs := groundSound_of_downstream_data data
  let gmb := (groundMeasuredBridge_iff_groundSound.{u}).mpr gs
  let gtb := (groundMeasuredBridge_iff_groundTreeBaire.{u}).mp gmb
  ⟨gs, gtb, gmb⟩

end GlobalGroundSoundChain

end UltimateL.Sealing.Measure
