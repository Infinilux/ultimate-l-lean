import UltimateL_WoodinGHBallotCover

/-! Push Martin samples to transitive HC challenges, cofinally for membership and inclusion. -/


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

variable (real : Baire_d J w R) (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

variable {θ Ω χ ρ μ ν π ζ : M.Domain} (ad : AD_d J)
  (fine : GhFineCountable Z w R D U)

set_option maxHeartbeats 3400000 in
set_predicate GhBallotFine / ghBallotFine_m (D U H F) in M using Z.1, J :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(F,D,H) ∧
    (∀ S V, rd_entry0_sat_l(S,V,F) → Formula.satisfies_isTransitive_iff(V)) ∧
    ∀ a ∈ H, ∃ B ∈ U, ∀ S ∈ B, ∀ V, rd_entry0_sat_l(S,V,F) → a ∈ V⟫

include dc real hc fine in
set_option maxHeartbeats 4000000 in
theorem gh_ballot_fine : ∃ F, GhBallotFine Z D U H F := by
  have hw := real.1
  have wh := (hc w).mpr (gh_counted_omega_reals Z hw).1
  obtain ⟨L,names⟩ := gh_ballot_names Z real hc
  obtain ⟨A,au,good⟩ := fine.2.2.2.2
  obtainₛ (point) F,fn,read := ⟪S ∈ D ↦ V ∈ H |
    (S ∈ A ∧ GhBallotCover(H,L,S,V)) ∨ (¬ S ∈ A ∧ GhEqual(V,w))⟫ using J
  case value =>
    intro S _
    by_cases sa : M.mem S A
    · obtain ⟨V,vh,cov⟩ := gh_ballot_cover Z hw dc hc names (good S sa).2
      exact ⟨V,vh,.inl ⟨sa,cov⟩,fun _ other =>
        gh_ballot_unique Z cov (other.resolve_right (fun h => h.1 sa)).2⟩
    exact ⟨w,wh,.inr ⟨sa,rfl⟩,fun _ other =>
      (other.resolve_left (fun h => sa h.1)).2.symm⟩
  refine ⟨F,fn,?_,?_⟩
  · intro S V sv
    rcases ((read S V).mp sv).2 with ⟨_,cov⟩|⟨_,eq⟩
    · exact gh_ballot_transitive Z hc names cov
    exact eq.symm ▸ hw.transitive K
  intro a ah
  obtain ⟨b,T,br,bt,at'⟩ := names.2.2 a ah
  obtain ⟨B,bu,hit⟩ := fine.2.2.2.1 b br
  obtain ⟨E,eu,ea,eb⟩ := fine.2.1.1.2.2.2 A B au bu
  refine ⟨E,eu,?_⟩
  intro S se V sv
  have cov := (((read S V).mp sv).2.resolve_right (fun h => h.1 (ea S se))).2
  exact (cov a).mpr ⟨ah,b,hit S (eb S se),T,bt,at'⟩

#print axioms gh_ballot_fine
end UltimateL.Intro.RankMarker
