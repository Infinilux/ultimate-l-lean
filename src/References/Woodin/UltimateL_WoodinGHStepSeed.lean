import UltimateL_WoodinGHStepLiveDerivation

/-! One point beyond the old range determines a family of old subsets of p.
Its definition does not require that this family itself belong to C. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

set_option maxHeartbeats 3500000 in
set_predicate GhStepTrace / ghStepTrace_m (C f p s H) in M using Z.1, J :=
  ⟪∀ A, A ∈ H ↔ A ∈ C ∧ A ⊆ p ∧ ∃ A', rd_entry0_sat_l(A,A',f) ∧ s ∈ A'⟫

set_option maxHeartbeats 4600000 in
set_predicate GhStepSeed / ghStepSeed_m (C T f z p s H) in M using Z, Z.1, J :=
  ⟪∃ p', GhStepCritical(C,T,f,z,p,p') ∧ s ∈ p' ∧ ¬ s ∈ p ∧
    (∀ a ∈ C, ¬ rd_entry0_sat_l(a,s,f)) ∧ GhStepTrace(C,f,p,s,H)⟫

include tt in
theorem gh_step_seed (crit : GhStepCritical Z C T f z p p') :
    ∃ s H, M.mem s T ∧ GhStepSeed Z C T f z p s H := by
  have aux := crit
  obtain ⟨_,_,pt,_,_,_,⟨s,sp,miss,out⟩,_⟩ := aux
  obtainₛ H,read := ⟪A ∈ C | A ⊆ p ∧ ∃ A', rd_entry0_sat_l(A,A',f) ∧ s ∈ A'⟫
  exact ⟨s,H,tt p' pt s sp,p',crit,sp,miss,out,read⟩

#print axioms gh_step_seed
end UltimateL.Intro.RankMarker
