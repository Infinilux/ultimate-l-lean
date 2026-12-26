import UltimateL_WoodinGHClubReady

/-! Object-language club theorem for the original, fully relativized Ready test.
Only ZF is used. The seed, cut, and reals are universally quantified. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

noncomputable def ghClubNativeTest : BinarySchema 0 :=
  ⟨closedₛ[lr_rel_closed_l _ (ghReady_m_freeClosed _ rfl) _ _ rfl (fun _ => rfl)]
    lr_rel_m (ghReady_m .newest) .newest (fun _ : Fin 1 => .bound 1)⟩

include Z in
theorem gh_club_test (tc : M.TransitiveSet C) (sc : M.mem S C) :
    ghClubNativeTest.denote (⟨Fin.elim0,fun _ => S⟩ : Env M 0) S C ↔ GhReadyAt (M:=M) S C sc := by
  let N := rt_model_l C ⟨⟨S,sc⟩⟩
  let η : Env N 1 := ⟨fun _ => ⟨S,sc⟩,fun _ => ⟨S,sc⟩⟩
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => S⟩
  simp only [ghClubNativeTest, schema_eval]
  exact (sc_relative_sat_l tc _ (ghReady_m .newest) (ghReady_m_freeClosed _ rfl)
    η ((ρ.push S).push C) .newest (fun _ : Fin 1 => .bound 1) rfl (fun _ => rfl)).trans
      (ghReady_sat_l (rt_model_ext_l Z.1 tc _) η .newest)

set_option maxHeartbeats 2800000 in
set_predicate GhClubReadyStatement / ghClubReadyStatement_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R κ A p S, baire_sat_l(w,R) → w ∈ κ → Formula.satisfies_isRegularCardinal_iff(κ) →
    A ⊆ R → pair_sat_l(p,A,R) → tc_sat_l(p,S) →
    ∃ H, Oc_club_d(κ,H) ∧ ∀ b ∈ H, w ∈ b ∧ Formula.satisfies_isLimitOrdinal_iff(b) ∧
      ∃ C, Relative.ja_value_sat_l(S,b,C) ∧ Formula.satisfies_isTransitive_iff(C) ∧
        rd_closed_sat_l(C) ∧ S ∈ C ∧ binary_pred_anchor_l[ghClubNativeTest] (rowₛ[] , S, C, S)⟫

noncomputable def ghClubReadySentence : Sentence :=
  Sentence.ofFormula ghClubReadyStatement_m ghClubReadyStatement_m_freeClosed

set_option maxHeartbeats 2200000 in
theorem gh_club_ready_derivation : Derives ZF ghClubReadySentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro V W f
  apply (ghClubReadyStatement_sat_l W (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R κ A p S real wk reg ar pair clos
  obtain ⟨H,club,all⟩ := gh_club_ready W real wk reg ar (S:=S) ⟨p,pair,clos⟩
  refine ⟨H,club,fun b bh => ?_⟩
  obtain ⟨wb,lim,h⟩ := all b bh
  obtain ⟨C,jc⟩ := ja_value_exists_l S (ZF.models_kpi_l W) b
  obtain ⟨tc,rc,sc,ready⟩ := h C jc
  exact ⟨wb,lim,C,jc,tc,rc,sc,(gh_club_test W tc sc).mpr ready⟩

#print axioms gh_club_test
#print axioms gh_club_ready_derivation
end UltimateL.Intro.RankMarker
