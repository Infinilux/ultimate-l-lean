import UltimateL_WoodinGHCriticalPress

/-! The critical seed gives normality and completeness up to the critical ordinal for source sequences. -/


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

variable {κ κ' τ γ σ : M.Domain}

set_option maxHeartbeats 4500000 in
set_predicate GhCriticalNormal / ghCriticalNormal_m (C κ H) in M using Z.1, J :=
  ⟪∀ A ∈ H, ∀ g ∈ C, (∀ i ∈ A, ∃ j ∈ i, rd_entry0_sat_l(i,j,g)) →
    ∃ j ∈ κ, ∃ D ∈ H, ∀ i, i ∈ D ↔ i ∈ A ∧ rd_entry0_sat_l(i,j,g)⟫

set_option maxHeartbeats 5700000 in
set_predicate GhCriticalMeasure / ghCriticalMeasure_m (w C f κ H) in M using Z, Z.1, J :=
  ⟪GhCriticalPoint(f,κ) ∧ GhSeedCertified(w,C,f,κ,κ,H) ∧ GhCriticalNormal(C,κ,H) ∧
    ∀ δ ∈ κ, GhSeedComplete(C,δ,κ,H) ∧
      ∀ A ∈ H, ∀ e ∈ C, ¬ Formula.satisfies_isInjectionFromTo_iff(e,A,δ)⟫

include hw map rc tt in
theorem gh_critical_normal (point : GhCriticalPoint (M:=M) f κ)
    (seed : GhSeedPoint (M:=M) C f κ κ H) : GhCriticalNormal (M:=M) C κ H := by
  intro A ah g gc reg
  have fn := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1
  obtain ⟨g',_,gg⟩ := fn.2.2 g gc
  obtain ⟨j,jk,hit⟩ := gh_critical_regressive Z hw map tt seed ah gg reg
  exact ⟨j,jk,gh_critical_fiber Z hw map rc tt seed ah gg (point.2.2 j jk) hit⟩

include hw map rc tt in
set_option maxHeartbeats 2200000 in
theorem gh_critical_measure (tb : M.TransitiveSet B) (wb : M.mem w B)
    (point : GhCriticalPoint (M:=M) f κ) : ∃ H, GhCriticalMeasure Z w C f κ H := by
  obtain ⟨κ',kk,lt⟩ := point.2.1
  have fn := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1
  obtain ⟨H,cert⟩ := gh_seed_certified Z hw map rc tt tb wb kk lt
    (fun i ik eq => KP.mem_irrefl_d K κ ((fn.1.2 i i κ (point.2.2 i ik) eq) ▸ ik))
  refine ⟨H,point,cert,gh_critical_normal Z hw map rc tt point cert.1,?_⟩
  intro δ dk
  have dd := point.2.2 δ dk
  have fixed i (id' : M.mem i δ) := point.2.2 i (point.1.transitive δ dk i id')
  exact ⟨fun _ gc fn => gh_seed_sequence Z hw map rc tt cert.1 dd fixed gc fn,
    fun _ ah _ ec => gh_seed_no_small Z hw map tt cert.1 ah dd fixed ec⟩

#print axioms gh_critical_normal
#print axioms gh_critical_measure
end UltimateL.Intro.RankMarker
