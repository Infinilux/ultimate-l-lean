import UltimateL_WoodinGHLarsonThinPowersets
import UltimateL_RelativeTrace

/-! Literal pullbacks along the actual collapse enumeration encode all
old subsets of the collapsed ordinal by actual reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
universe u
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonCollapseInverseImage / ghLarsonCollapseInverseImage_m (w F A V) in M :=
  ⟪∀ i, i ∈ V ↔ i ∈ w ∧ ∃ a ∈ A, rd_entry0_sat_l(i,a,F)⟫

include Z in
theorem gh_larson_collapse_preimage_injection {w κ F P : M.Domain}
    (fn : M.IsSetFunctionFromTo J F w κ)
    (onto : M.IsSetSurjectiveOnto J F w κ)
    (thin : ∀ A, M.mem A P → M.MemberSubset A κ) :
    ∃ Q g, M.IsPowerSetOf Q w ∧ M.IsSetInjectionFromTo J g P Q ∧
      ∀ A V, Rd_entry_d A V g ↔ M.mem A P ∧ GhLarsonCollapseInverseImage w F A V := by
  obtain ⟨Q,pow⟩ := ZF.exists_powerSet Z w
  obtainₛ (point) g,gf,gr := ⟪A ∈ P ↦ V ∈ Q | GhLarsonCollapseInverseImage(w,F,A,V)⟫ using J
  case value =>
    intro A _
    obtainₛ V,vr := ⟪i ∈ w | ∃ a ∈ A, rd_entry0_sat_l(i,a,F)⟫
    exact ⟨V,(pow V).mpr (fun i iv => ((vr i).mp iv).1),vr,
      fun W wr => Z.1.eq_of_same_members V W (fun i => (vr i).trans (wr i).symm)⟩
  have cut {A V} (h : Rd_entry_d A V g) := ((gr A V).mp h).2
  have inject (A B V : M.Domain) (AV : Rd_entry_d A V g) (BV : Rd_entry_d B V g) : A = B := by
    have incl {A B V} (AV : Rd_entry_d A V g) (BV : Rd_entry_d B V g) : M.MemberSubset A B := by
      intro a aA
      obtain ⟨i,iw,ia⟩ := onto a (thin A ((gr A V).mp AV).1 a aA)
      have iv := (cut AV i).mpr ⟨iw,a,aA,ia⟩
      obtain ⟨_,b,bB,ib⟩ := (cut BV i).mp iv
      exact (fn.1.2 i a b ia ib).symm ▸ bB
    exact Z.1.eq_of_same_members A B (fun a => ⟨incl AV BV a,incl BV AV a⟩)
  exact ⟨Q,g,pow,⟨gf,inject⟩,gr⟩

include Z in
theorem gh_larson_collapse_old_subsets_into_reals {w κ F P R : M.Domain}
    (real : Baire_d J w R) (fn : M.IsSetFunctionFromTo J F w κ)
    (onto : M.IsSetSurjectiveOnto J F w κ)
    (thin : ∀ A, M.mem A P → M.MemberSubset A κ) :
    M.CardinalLessOrEqual J P R := by
  obtain ⟨Q,g,pow,gi,_⟩ := gh_larson_collapse_preimage_injection Z fn onto thin
  obtain ⟨f,fr⟩ := gh_larson_subsets_of_omega_into_reals Z real (fun A aQ => (pow A).mp aQ)
  exact ZF.exists_compositionInjection Z J gi fr

include Z in
theorem gh_larson_collapse_ground_power_into_reals {N : Structure.{u}}
    (e : FullMap N M) {P κ : N.Domain}
    (pow : N.IsPowerSetOf P κ) {w F R : M.Domain}
    (real : Baire_d J w R) (fn : M.IsSetFunctionFromTo J F w (e.map κ))
    (onto : M.IsSetSurjectiveOnto J F w (e.map κ)) :
    M.CardinalLessOrEqual J (e.map P) R := by
  refine gh_larson_collapse_old_subsets_into_reals Z real fn onto (fun A aP => ?_)
  obtain ⟨X,xP,rfl⟩ := (e.full P A).mp aP
  intro a ha
  obtain ⟨b,bX,rfl⟩ := (e.full X a).mp ha
  exact e.mem.mpr ((pow X).mp xP b bX)

#print axioms gh_larson_collapse_preimage_injection
#print axioms gh_larson_collapse_old_subsets_into_reals
#print axioms gh_larson_collapse_ground_power_into_reals
end UltimateL.Intro.RankMarker
