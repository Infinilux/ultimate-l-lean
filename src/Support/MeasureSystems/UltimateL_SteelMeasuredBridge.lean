import UltimateL_SteelRQAdapter
import UltimateL_SteelRQProjection
import UltimateL_SteelGroundSound

/-!
# Measured-projection bridge between `RQNodeData`, `RQOrbitPoolData`, and `GroundSound`

Connects Steel's one-point measure representation (`RQNodeData`, `RQOrbitPoolData`)
with the upstream YesMetaZFC measured-projection interface
(`Td_measured_projection_d`, `Td_measured_projection_d.branch_l`), the ordinal
descent certificate (`Descent`), and the `GroundSound` / `GroundTreeBaire`
boundary.

No new axioms, no `sorry`, and no unverified assumptions are introduced.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Intro

universe u
variable {M : Structure.{u}}

section LocalBridge

variable {w R A T ω P Q D U_t x : M.Domain}

/-- When a real's membership in `A` is tracked by `Td_measured_projection_d`,
measured projection is equivalent to the absence of a global ordinal descent
through the labelled finite-extension system of `d : RQNodeData`. -/
theorem RQNodeData.measured_iff_no_descent
    (d : RQNodeData (M := M) w R A T) (hx : M.mem x R)
    (agree : M.mem x A ↔ Td_measured_projection_d ω P Q D U_t x) :
    Td_measured_projection_d ω P Q D U_t x ↔
      ¬ Descent (M := M) w d.X
        (fun n : NodeIndex (M := M) w => n.1) d.measures
        (fun n m => Step (M := M) d.Q x n.1 m.1)
        (fun _ _ => d.p) :=
  agree.symm.trans (d.mem_iff_no_descent hx)

/-- Contrapositive form: failure of `Td_measured_projection_d` is equivalent to
the existence of a global ordinal descent certificate. -/
theorem RQNodeData.not_measured_iff_descent
    (d : RQNodeData (M := M) w R A T) (hx : M.mem x R)
    (agree : M.mem x A ↔ Td_measured_projection_d ω P Q D U_t x) :
    ¬ Td_measured_projection_d ω P Q D U_t x ↔
      Descent (M := M) w d.X
        (fun n : NodeIndex (M := M) w => n.1) d.measures
        (fun n m => Step (M := M) d.Q x n.1 m.1)
        (fun _ _ => d.p) := by
  rw [d.measured_iff_no_descent hx agree, Classical.not_not]

/-- A global ordinal descent rules out `Td_measured_projection_d`. -/
theorem RQNodeData.not_measured_of_descent
    (d : RQNodeData (M := M) w R A T) (hx : M.mem x R)
    (agree : M.mem x A ↔ Td_measured_projection_d ω P Q D U_t x)
    (desc : Descent (M := M) w d.X
      (fun n : NodeIndex (M := M) w => n.1) d.measures
      (fun n m => Step (M := M) d.Q x n.1 m.1)
      (fun _ _ => d.p)) :
    ¬ Td_measured_projection_d ω P Q D U_t x :=
  (d.not_measured_iff_descent hx agree).mpr desc

/-- A measured projection rules out a global ordinal descent. -/
theorem RQNodeData.no_descent_of_measured
    (d : RQNodeData (M := M) w R A T) (hx : M.mem x R)
    (agree : M.mem x A ↔ Td_measured_projection_d ω P Q D U_t x)
    (meas : Td_measured_projection_d ω P Q D U_t x) :
    ¬ Descent (M := M) w d.X
      (fun n : NodeIndex (M := M) w => n.1) d.measures
      (fun n m => Step (M := M) d.Q x n.1 m.1)
      (fun _ _ => d.p) :=
  (d.measured_iff_no_descent hx agree).mp meas

/-- Non-membership in the represented set `A` directly rules out
`Td_measured_projection_d`. -/
theorem RQNodeData.not_measured_of_not_mem
    (d : RQNodeData (M := M) w R A T) (hx : M.mem x R)
    (agree : M.mem x A ↔ Td_measured_projection_d ω P Q D U_t x)
    (notMem : ¬ M.mem x A) :
    ¬ Td_measured_projection_d ω P Q D U_t x :=
  d.not_measured_of_descent hx agree (d.descent_of_not_mem hx notMem)

/-- Absence of a global ordinal descent yields an actual projection branch
via the upstream `Td_measured_projection_d.branch_l` lemma. -/
theorem RQNodeData.branch_of_no_descent
    (CM : M.Models ZFC)
    {F : M.Domain}
    (d : RQNodeData (M := M) w R A T) (hx : M.mem x R)
    (agree : M.mem x A ↔ Td_measured_projection_d ω P Q D U_t x)
    (hw : M.IsOmega ω)
    (pair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Q ω P)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω Q F)
    (fx : Fn0_d ω ω x)
    (noDesc : ¬ Descent (M := M) w d.X
      (fun n : NodeIndex (M := M) w => n.1) d.measures
      (fun n m => Step (M := M) d.Q x n.1 m.1)
      (fun _ _ => d.p)) :
    Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ω Q F D x := by
  have meas : Td_measured_projection_d ω P Q D U_t x :=
    (d.measured_iff_no_descent hx agree).mpr noDesc
  exact Td_measured_projection_d.branch_l (ZFC.models_zf_l CM) CM meas hw pair words fx

end LocalBridge

section OrbitPoolBridge

variable (Z : M.Models ZF)
include Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Combine `Descent` with an `RQOrbitPoolData` witness to extract the canonical
RQ quotient charts and bad-candidate descent labels. -/
theorem RQOrbitPoolData.badCandidateLabels_of_descent
    {w R A κ ω P U_t W τ Y H θ Q T x : M.Domain}
    (CM : M.Models ZFC)
    (d : RQNodeData (M := M) w R A κ) (oκ : M.IsOrdinal κ)
    (hw : M.IsOmega ω)
    (small : M.CardinalLessOrEqual I U_t ω)
    (power : M.IsPowerSetOf W ω)
    (size : M.CardinalLessOrEqual I W τ)
    (τκ : M.mem τ κ)
    (pair : M.IsCartesianProduct I Y U_t P)
    (space : Fseq_space_d I ω Y H)
    (oθ : M.IsOrdinal θ) (ne : ∃ z, M.mem z θ)
    (bound : ¬ M.CardinalLessOrEqual I θ H)
    (wκ : M.mem ω κ)
    (pool : RQOrbitPoolData (M := M)
      (ω := ω) (P := P) (U_t := U_t) d)
    (hx : M.mem x R)
    (agree : M.mem x A ↔ Td_measured_projection_d ω P Q T U_t x)
    (desc : Descent (M := M) w d.X
      (fun n : NodeIndex (M := M) w => n.1) d.measures
      (fun n m => Step (M := M) d.Q x n.1 m.1)
      (fun _ _ => d.p)) :
    ∃ C J K₀ S A',
      Rq_pool_quotients_d Z ω P θ U_t C J ∧
      (∀ t, M.mem t K₀ ↔
        (∃ m, M.mem m ω ∧ Fn0_d m U_t t) ∧
          Rq_candidate_d ω P Q T x t ∧ ∃ v, M.mem v t) ∧
      Rq_common_labels_d U_t θ K₀ J S A' :=
  pool.toBadCandidateLabels (M := M) Z CM d oκ hw small power size τκ pair space oθ ne bound wκ
    (d.not_measured_of_descent hx agree desc)

/-- Combine non-membership in `A` with an `RQOrbitPoolData` witness to extract
the canonical RQ quotient charts and bad-candidate descent labels. -/
theorem RQOrbitPoolData.badCandidateLabels_of_not_mem
    {w R A κ ω P U_t W τ Y H θ Q T x : M.Domain}
    (CM : M.Models ZFC)
    (d : RQNodeData (M := M) w R A κ) (oκ : M.IsOrdinal κ)
    (hw : M.IsOmega ω)
    (small : M.CardinalLessOrEqual I U_t ω)
    (power : M.IsPowerSetOf W ω)
    (size : M.CardinalLessOrEqual I W τ)
    (τκ : M.mem τ κ)
    (pair : M.IsCartesianProduct I Y U_t P)
    (space : Fseq_space_d I ω Y H)
    (oθ : M.IsOrdinal θ) (ne : ∃ z, M.mem z θ)
    (bound : ¬ M.CardinalLessOrEqual I θ H)
    (wκ : M.mem ω κ)
    (pool : RQOrbitPoolData (M := M)
      (ω := ω) (P := P) (U_t := U_t) d)
    (hx : M.mem x R)
    (agree : M.mem x A ↔ Td_measured_projection_d ω P Q T U_t x)
    (notMem : ¬ M.mem x A) :
    ∃ C J K₀ S A',
      Rq_pool_quotients_d Z ω P θ U_t C J ∧
      (∀ t, M.mem t K₀ ↔
        (∃ m, M.mem m ω ∧ Fn0_d m U_t t) ∧
          Rq_candidate_d ω P Q T x t ∧ ∃ v, M.mem v t) ∧
      Rq_common_labels_d U_t θ K₀ J S A' :=
  pool.badCandidateLabels_of_descent (M := M) Z CM d oκ hw small power size τκ pair space oθ ne
    bound wκ hx agree (d.descent_of_not_mem hx notMem)

end OrbitPoolBridge

section GroundSoundBridge

/-- `GroundTreeBaire` reformulated with the extracted `RQNodeData` family
available at every completeness parameter `T`. -/
def GroundMeasuredBridge : Prop :=
  forall (c : Context.{u}), WellFounded c.M.mem -> forall R,
    Baire_d (pairs c.C) c.w R ->
      forall A, c.M.MemberSubset A R ->
        (forall T, Represents (M := c.M) c.w R A T) ->
          (forall T, Nonempty (RQNodeData (M := c.M) c.w R A T)) ->
            UltimateL.Sealing.TreeBaire (ZFC.models_zf_l c.C) c.w R A

/-- Unconditional equivalence between `GroundMeasuredBridge` and
`GroundTreeBaire`: `Represents.toRQNodeData` supplies `RQNodeData` directly. -/
theorem groundMeasuredBridge_iff_groundTreeBaire :
    GroundMeasuredBridge.{u} ↔ GroundTreeBaire.{u} := by
  constructor
  · intro hm c wf R real A sub hrep
    exact hm c wf R real A sub hrep (fun T => ⟨(hrep T).toRQNodeData⟩)
  · intro ht c wf R real A sub hrep _
    exact ht c wf R real A sub hrep

/-- Unconditional equivalence between `GroundMeasuredBridge` and
`GroundSound`. -/
theorem groundMeasuredBridge_iff_groundSound :
    GroundMeasuredBridge.{u} ↔ GroundSound.{u} :=
  groundMeasuredBridge_iff_groundTreeBaire.trans groundSound_iff_groundTreeBaire.symm

/-- Derive `GroundSound` directly from `GroundMeasuredBridge`. -/
theorem groundSound_of_measuredBridge (h : GroundMeasuredBridge.{u}) :
    GroundSound.{u} :=
  groundMeasuredBridge_iff_groundSound.mp h

/-- Supplying `TreeBaire` from the extracted `RQNodeData` (and any accompanying
`RQOrbitPoolData` witnesses constructed downstream) suffices for `GroundSound`. -/
theorem groundSound_of_rqNodeTreeBaire
    (h : forall (c : Context.{u}), WellFounded c.M.mem -> forall R,
      Baire_d (pairs c.C) c.w R ->
        forall A, c.M.MemberSubset A R ->
          (forall T, Nonempty (RQNodeData (M := c.M) c.w R A T)) ->
            UltimateL.Sealing.TreeBaire (ZFC.models_zf_l c.C) c.w R A) :
    GroundSound.{u} := by
  apply groundSound_of_measuredBridge
  intro c wf R real A sub _ hnode
  exact h c wf R real A sub hnode

/-- Supplying `Sound` for a single `(w, R)` from a forcing-complementing tree
construction driven by `RQNodeData`. -/
theorem sound_of_rqNodeTreeBaire
    (CM : M.Models ZFC)
    {w R : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w R)
    (h : forall A, M.MemberSubset A R ->
      (forall T, Nonempty (RQNodeData (M := M) w R A T)) ->
        UltimateL.Sealing.TreeBaire (ZFC.models_zf_l CM) w R A) :
    Sound (M := M) w R := by
  refine sound_of_treeBaire (M := M) CM real ?_
  intro A sub hrep
  exact h A sub (fun T => ⟨(hrep T).toRQNodeData⟩)

end GroundSoundBridge

end UltimateL.Sealing.Measure
