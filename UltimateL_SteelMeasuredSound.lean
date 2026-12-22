import UltimateL_SteelMeasuredBridge
import UltimateL_SteelRQComplement

/-!
# Conditional `GroundSound` combining `RQOrbitPoolData`, `RQGroundComplement`, and `GroundMeasuredBridge`

This module imports `UltimateL_SteelMeasuredBridge` and
`UltimateL_SteelRQComplement` to combine:
- `RQNodeData` / `RQOrbitPoolData` (one-point measures and finite-word orbit pushforwards),
- `RQGroundComplement` (uniform ground complementing trees `(T₀, T₁)`), and
- `GroundMeasuredBridge` (`GroundTreeBaire` reformulated with extracted `RQNodeData`),

into single conditional `Sound` and `GroundSound` theorems with minimal
remaining hypotheses.

No new axioms, no `sorry`, and no unverified assumptions are introduced.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open UltimateL.Intro

universe u
variable {M : Structure.{u}}

section ComplementDescentBridge

/-- On any real `x` covered by `Baire_d w R`, a ground `RQGroundComplement`
witness together with `RQNodeData` identifies `T₀`'s projection with the
absence of an ordinal `Descent` certificate. -/
theorem RQGroundComplement.proj₀_iff_no_descent
    (Z : M.Models ZF)
    {w R A κ P U_t Q_tree Y_tree T₀ x : M.Domain}
    (gc : RQGroundComplement Z w R A κ P U_t Q_tree Y_tree T₀)
    (d : RQNodeData (M := M) w R A κ)
    (hx : M.mem x R) (fx : Fn0_d w w x) :
    Tp_projection_d (kp_pair_l (ZF.modelsKP Z)) w w Q_tree Y_tree T₀ x ↔
      ¬ Descent (M := M) w d.X
        (fun n : NodeIndex (M := M) w => n.1) d.measures
        (fun n m => Step (M := M) d.Q x n.1 m.1)
        (fun _ _ => d.p) :=
  (gc.proj₀ x fx).trans (d.mem_iff_no_descent hx)

/-- Dual form: `T₁`'s projection is equivalent to the existence of a global
ordinal `Descent` certificate. -/
theorem RQGroundComplement.proj₁_iff_descent
    (Z : M.Models ZF)
    {w R A κ P U_t Q_tree Y_tree T₀ x : M.Domain}
    (gc : RQGroundComplement Z w R A κ P U_t Q_tree Y_tree T₀)
    (d : RQNodeData (M := M) w R A κ)
    (hx : M.mem x R) (fx : Fn0_d w w x) :
    Tp_projection_d (kp_pair_l (ZF.modelsKP Z)) w w gc.H_tree gc.R₀ gc.T₁ x ↔
      Descent (M := M) w d.X
        (fun n : NodeIndex (M := M) w => n.1) d.measures
        (fun n m => Step (M := M) d.Q x n.1 m.1)
        (fun _ _ => d.p) := by
  refine (gc.proj₁ x fx).trans ?_
  rw [d.mem_iff_no_descent hx, Classical.not_not]

/-- A real in the complement tree `T₁` yields the canonical RQ quotient charts
and bad-candidate descent labels via `RQOrbitPoolData.badCandidateLabels_of_descent`. -/
theorem RQGroundComplement.badCandidateLabels_of_proj₁
    (Z : M.Models ZF)
    (CM : M.Models ZFC)
    {w R A κ P U_t W τ Y H θ Q_tree Y_tree T₀ x : M.Domain}
    (gc : RQGroundComplement Z w R A κ P U_t Q_tree Y_tree T₀)
    (d : RQNodeData (M := M) w R A κ) (oκ : M.IsOrdinal κ)
    (hw : M.IsOmega w)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) U_t w)
    (power : M.IsPowerSetOf W w)
    (size : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) W τ)
    (τκ : M.mem τ κ)
    (pair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Y U_t P)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) w Y H)
    (oθ : M.IsOrdinal θ) (ne : ∃ z, M.mem z θ)
    (bound : ¬ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) θ H)
    (wκ : M.mem w κ)
    (pool : RQOrbitPoolData (M := M) (ω := w) (P := P) (U_t := U_t) d)
    (hx : M.mem x R) (fx : Fn0_d w w x)
    (agree : M.mem x A ↔ Td_measured_projection_d w P Q_tree T₀ U_t x)
    (inT₁ : Tp_projection_d (kp_pair_l (ZF.modelsKP Z)) w w gc.H_tree gc.R₀ gc.T₁ x) :
    ∃ C J K₀ S A',
      Rq_pool_quotients_d Z w P θ U_t C J ∧
      (∀ t, M.mem t K₀ ↔
        (∃ m, M.mem m w ∧ Fn0_d m U_t t) ∧
          Rq_candidate_d w P Q_tree T₀ x t ∧ ∃ v, M.mem v t) ∧
      Rq_common_labels_d U_t θ K₀ J S A' :=
  pool.badCandidateLabels_of_descent (M := M) Z CM d oκ hw small power size τκ pair space oθ ne
    bound wκ hx agree ((gc.proj₁_iff_descent Z d hx fx).mp inT₁)

end ComplementDescentBridge

section ConditionalGroundSound

/-- Minimal per-forcing bundle combining `RQOrbitPoolData`,
`RQGroundComplement`, and the common-alphabet `GroundPair` / `QComplements`
certificate needed by `TreeBaire`. -/
structure MeasuredComplementLift
    (CM : M.Models ZFC)
    (w R A B U : M.Domain) where
  κ : M.Domain
  P : M.Domain
  U_t : M.Domain
  Q_tree : M.Domain
  Y_tree : M.Domain
  T₀ : M.Domain
  oκ : M.IsOrdinal κ
  wκ : M.mem w κ
  node : RQNodeData (M := M) w R A κ
  pool : RQOrbitPoolData (M := M) (ω := w) (P := P) (U_t := U_t) node
  gc : RQGroundComplement (ZFC.models_zf_l CM) w R A κ P U_t Q_tree Y_tree T₀
  H : M.Domain
  Y : M.Domain
  F : M.Domain
  T₀' : M.Domain
  T₁' : M.Domain
  oH : M.IsOrdinal H
  groundPair : GroundPair (ZFC.models_zf_l CM) w R A H Y F T₀' T₁'
  qComplements : QComplements (M := M) B U w Y F T₀' T₁'

/-- Derive `Sound w R` from `RQNodeData`, `RQOrbitPoolData`, and
`RQGroundComplement` lifted to `GroundPair` and `QComplements` for every
forcing poset `(B, U)`. -/
theorem sound_of_measured_complement_lift
    (CM : M.Models ZFC) {w R : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w R)
    (lift : ∀ A, M.MemberSubset A R →
      (∀ T, Nonempty (RQNodeData (M := M) w R A T)) →
      ∀ B U, Cond_order_d M B U B →
        Nonempty (MeasuredComplementLift CM w R A B U)) :
    Sound (M := M) w R := by
  refine sound_of_rqNodeTreeBaire (M := M) CM real (fun A sub hnode B U ord => ?_)
  obtain ⟨w'⟩ := lift A sub hnode B U ord
  exact ⟨w'.H, w'.Y, w'.F, w'.T₀', w'.T₁', w'.oH, w'.groundPair, w'.qComplements⟩

/-- Single conditional `GroundSound` theorem combining
`RQOrbitPoolData`, `RQGroundComplement`, and `GroundMeasuredBridge`. -/
theorem groundSound_of_measured_complement_lift
    (lift : ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ R,
      Baire_d (pairs c.C) c.w R →
      ∀ A, c.M.MemberSubset A R →
        (∀ T, Nonempty (RQNodeData (M := c.M) c.w R A T)) →
        ∀ B U, Cond_order_d c.M B U B →
          Nonempty (MeasuredComplementLift c.C c.w R A B U)) :
    GroundSound.{u} := by
  apply groundSound_of_measuredBridge
  intro c wf R real A sub _ hnode B U ord
  obtain ⟨w'⟩ := lift c wf R real A sub hnode B U ord
  exact ⟨w'.H, w'.Y, w'.F, w'.T₀', w'.T₁', w'.oH, w'.groundPair, w'.qComplements⟩

/-- Streamlined conditional `GroundSound` theorem that builds
`RQGroundComplement` internally via `rq_ground_complement_of_pool` and
`exists_common_ordinal_alphabet`, leaving only the `RQOrbitPoolData`,
`measured_iff`, `proj₀_iff`, and the lifted `GroundPair` / `QComplements`
obligations. -/
theorem groundSound_of_pool_and_measured_bridge
    (build : ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ R,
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
                  ∃ T₀' T₁',
                    GroundPair (ZFC.models_zf_l c.C) c.w R A H Y F T₀' T₁' ∧
                    QComplements (M := c.M) B U c.w Y F T₀' T₁') :
    GroundSound.{u} := by
  apply groundSound_of_measured_complement_lift
  intro c wf R real A sub hnode B U ord
  obtain ⟨κ, P, U_t, W, τ, Q_tree, Y_tree, T₀, oκ, wκ, small, power, size, τκ,
    d, pool, measured_iff, proj₀_iff, liftPair⟩ := build c wf R real A sub hnode B U ord
  obtain ⟨gc⟩ := rq_ground_complement_of_pool c.C real d oκ wκ small power size τκ
    pool measured_iff proj₀_iff
  obtain ⟨H, Y, F, ι₀, ι₁, oH, pair, space, hι₀, hι₁⟩ :=
    exists_common_ordinal_alphabet c.C real.1 gc.oΛ
  obtain ⟨T₀', T₁', gp, qc⟩ := liftPair gc H Y F ι₀ ι₁ oH pair space hι₀ hι₁
  exact ⟨{
    κ := κ, P := P, U_t := U_t, Q_tree := Q_tree, Y_tree := Y_tree, T₀ := T₀,
    oκ := oκ, wκ := wκ, node := d, pool := pool, gc := gc,
    H := H, Y := Y, F := F, T₀' := T₀', T₁' := T₁',
    oH := oH, groundPair := gp, qComplements := qc
  }⟩

end ConditionalGroundSound

end UltimateL.Sealing.Measure
