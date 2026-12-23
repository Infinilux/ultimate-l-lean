import UltimateL_WoodinGHCutRank
import UltimateL_WoodinGHCutPair
import UltimateL_WoodinGHClubDerivation

/-! ZF proofs for the endpoint itself, downward recovery of relative rank
and preservation of the original ordinal-pair code. All computations take
place in the same transitive set with ordinal height exactly the given cut. -/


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

set_predicate GhCutRankAt / ghCutRankAt_m (Y a X) in M using K :=
  ⟪∃ D ∈ Y, ∃ F ∈ Y, ∀ t ∈ Y, vc_matrix_sat_l(a,X,D,F,t)⟫

set_option maxHeartbeats 2400000 in
set_predicate GhCutPairAt / ghCutPairAt_m (U a b c) in M using J, Z.1 :=
  ⟪a ∈ U ∧ b ∈ U ∧ c ∈ U ∧ ∃ t ∈ U, ∃ p ∈ U, ∃ X ∈ U, ∃ R ∈ U, ∃ D ∈ U, ∃ F ∈ U,
    kpair0_sat_l(p,a,b) ∧ Formula.satisfies_isOrdinal_iff(t) ∧
    Formula.satisfies_isCartesianProduct_iff(X,t,t) ∧ (∀ r, r ∈ R ↔ GhCutGridEdge(t,X,r)) ∧
    p ∈ X ∧ Formula.satisfies_isPredecessorSet_iff(D,R,X,p) ∧
    Formula.satisfies_isWellOrderCollapseFunction_iff(F,R,X,D) ∧ Formula.satisfies_isRange_iff(c,F)⟫

set_option maxHeartbeats 3600000 in
set_predicate GhCutStatement / ghCutStatement_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R κ A p S U, baire_sat_l(w,R) → w ∈ κ → Formula.satisfies_isRegularCardinal_iff(κ) →
    A ⊆ R → pair_sat_l(p,A,R) → tc_sat_l(p,S) → Relative.ja_value_sat_l(S,κ,U) →
    (S ∈ U ∧ Formula.satisfies_isTransitive_iff(U) ∧ rd_closed_sat_l(U) ∧
      binary_pred_anchor_l[ghClubNativeTest] (rowₛ[] , S, U, S) ∧
      (∀ i, i ∈ κ ↔ i ∈ U ∧ Formula.satisfies_isOrdinal_iff(i))) ∧
    (∀ Y, Formula.satisfies_isTransitive_iff(Y) → U ⊆ Y → ∀ a, ∀ X ∈ U,
      GhCutRankAt(Y,a,X) → a ∈ κ ∧ GhCutRankAt(U,a,X)) ∧
    (∀ a ∈ κ, ∀ b ∈ κ, ∀ c, oc_pair_sat_l(a,b,c) → c ∈ κ ∧ GhCutPairAt(U,a,b,c))⟫

noncomputable def ghCutSentence : Sentence :=
  Sentence.ofFormula ghCutStatement_m ghCutStatement_m_freeClosed

set_option maxHeartbeats 2800000 in
theorem gh_cut_derivation : Derives ZF ghCutSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro V W f
  apply (ghCutStatement_sat_l W (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R κ A p S U real wk reg ar pair clos lev
  have seed : Seed (M:=V) A R S := ⟨p,pair,clos⟩
  have ju : Ja_d (M:=V) S κ U := ⟨reg.isCardinal.1,lev⟩
  obtain ⟨tu,ru,⟨su,ready⟩,_,ht⟩ := gh_cut_ready W real wk reg ar seed ju
  refine ⟨⟨su,tu,ru,(gh_club_test W tu su).mpr ready,ht⟩,?_,?_⟩
  · intro Y ty uy a X xu h
    obtain ⟨D,dy,F,fy,cert⟩ := h
    obtain ⟨ak,B,G,bu,gu,new⟩ :=
      gh_cut_rank_down W real wk reg ar seed ju ty uy (a:=a) ⟨D,F,dy,fy,cert⟩ xu
    exact ⟨ak,B,bu,G,gu,new⟩
  intro a ak b bk c code
  obtain ⟨ck,au,bu,cu,t,tu,p,pu,X,xu,H,hu,D,du,F,fu,ab,ot,order,px,pred,coll,ran⟩ :=
    gh_cut_pair W real.1 wk reg seed.transitive ju ak bk code
  exact ⟨ck,au,bu,cu,t,tu,p,pu,X,xu,H,hu,D,du,F,fu,ab,ot,order.1,
    gh_cut_grid_edge W order,px,pred,coll,ran⟩

#print axioms gh_cut_derivation
end UltimateL.Intro.RankMarker
