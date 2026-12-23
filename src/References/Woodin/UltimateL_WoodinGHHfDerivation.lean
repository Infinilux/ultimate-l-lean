import UltimateL_WoodinGHHfHeight

/-! ZF proves that a height-omega-plus-one hit descends, preserving the
original formula and its ordinal parameter, to a club of Ready levels. -/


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

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

set_option maxHeartbeats 4200000 in
set_predicate GhHfTransfer / ghHfTransfer_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R κ A p S U, baire_sat_l(w,R) → w ∈ κ → Formula.satisfies_isRegularCardinal_iff(κ) →
    A ⊆ R → pair_sat_l(p,A,R) → tc_sat_l(p,S) → Relative.ja_value_sat_l(S,κ,U) →
    ∀ Y q x, Formula.satisfies_isTransitive_iff(Y) → rd_closed_sat_l(Y) → U ⊆ Y →
    GhCutDecodes(Y,q,x) → GhHfHeight(w,q) →
    GhCutBound(Y,U,w,q) ∧ q ∈ κ ∧ GhCutDecodes(U,q,x) ∧ ∃ H, Oc_club_d(κ,H) ∧
      ∀ b ∈ H, ∃ C, Relative.ja_value_sat_l(S,b,C) ∧ Formula.satisfies_isTransitive_iff(C) ∧
        S ∈ C ∧ binary_pred_anchor_l[ghClubNativeTest] (rowₛ[] , S, C, S) ∧ GhCutDecodes(C,q,x)⟫

noncomputable def ghHfTransferSentence : Sentence :=
  Sentence.ofFormula ghHfTransfer_m ghHfTransfer_m_freeClosed

set_option maxHeartbeats 3600000 in
theorem gh_hf_transfer_derivation : Derives ZF ghHfTransferSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro V W f
  apply (ghHfTransfer_sat_l W (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R κ A p S U real wk reg ar pair clos lev Y q x ty ry uy dec supp
  have seed : Seed (M:=V) A R S := ⟨p,pair,clos⟩
  have ju : Ja_d (M:=V) S κ U := ⟨reg.isCardinal.1,lev⟩
  obtain ⟨bound,qk,hit⟩ := gh_hf_transfer W real wk reg ar seed ju ty ry uy
    ((gh_cut_decodes ty).mp dec) supp
  have tu := ja_transitive_l S (ZF.models_kpi_l W) seed.transitive ju.2
  obtain ⟨H,club,all⟩ := gh_club_fixed_hit W real wk reg ar seed ju hit
  refine ⟨(gh_cut_bound W).mpr bound,qk,(gh_cut_decodes tu).mpr hit,H,club,fun b bh => ?_⟩
  obtain ⟨C,jc⟩ := ja_value_exists_l S (ZF.models_kpi_l W) b
  obtain ⟨tc,⟨sc,ready⟩,_,_,low,_⟩ :=
    all b bh C ⟨reg.isCardinal.1.mem (club.1.1 b bh),jc⟩
  exact ⟨C,jc,tc,sc,(gh_club_test W tc sc).mpr ready,(gh_cut_decodes tc).mpr low⟩

#print axioms gh_hf_transfer_derivation
end UltimateL.Intro.RankMarker
