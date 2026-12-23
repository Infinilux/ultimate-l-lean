import UltimateL_WoodinGHLevelBoundary
import UltimateL_WoodinGHPreorderDerivation

/-! The object-level consequence for all alphabets up to and including the first failure. At the endpoint the vote records every actual bounded projection. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative

set_option maxHeartbeats 3400000 in
set_predicate GhShortAlphabets / ghShortAlphabets_m (w R θ κ) in M using Z, Z.1, J :=
  ⟪∀ P ∈ κ, GhMatrix(w,R,θ,P) ∧ GhMeasureCover(w,R,P) ∧
    ∀ Q H T, Formula.satisfies_isCartesianProduct_iff(Q,w,P) →
      fseq_space_sat_l(w,Q,H) → Tree_d(H,T) →
      ∀ E, E ⊆ R → (∀ x, Fn0_d(w,w,x) → (tp_projection_sat_l(w,w,Q,H,T,x) ↔ x ∈ E)) →
        GhPresented(w,R,θ,E) ∧ GhRawHom(w,θ,E)⟫

set_option maxHeartbeats 4300000 in
set_predicate GhProjectionVote / ghProjectionVote_m (w R θ κ) in M using Z, Z.1, J :=
  ⟪∀ Q H T, Formula.satisfies_isCartesianProduct_iff(Q,w,κ) →
    fseq_space_sat_l(w,Q,H) → Tree_d(H,T) →
      ∀ E, E ⊆ R → (∀ x, Fn0_d(w,w,x) → (tp_projection_sat_l(w,w,Q,H,T,x) ↔ x ∈ E)) →
        ∃ W, (∀ i ∈ κ, ∀ A, GhIndexCell(R,W,i,A) → GhPresented(w,R,θ,A)) ∧
          GhIndexUnion(R,W,κ,E) ∧
          (∀ i ∈ κ, ∀ x ∈ R, rd_entry0_sat_l(i,x,W) ↔ GhBoundedProjection(w,H,T,i,x)) ∧
          (∀ i, ∀ j ∈ κ, i ∈ j → ∀ x ∈ R, rd_entry0_sat_l(i,x,W) → rd_entry0_sat_l(j,x,W)) ∧
          GhConcreteVote(w,R,θ,κ,W,E)⟫

set_option maxHeartbeats 4000000 in
set_predicate GhTreeLevels / ghTreeLevels_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    ∀ κ, Formula.satisfies_isOrdinal_iff(κ) → (∀ i ∈ κ, GhUnionClosed(w,R,θ,i)) →
      ¬ GhUnionClosed(w,R,θ,κ) → GhShortAlphabets(w,R,θ,κ) ∧ GhProjectionVote(w,R,θ,κ)⟫

noncomputable def ghTreeLevelsSentence : Sentence :=
  Sentence.ofFormula ghTreeLevels_m ghTreeLevels_m_freeClosed

set_option maxHeartbeats 3800000 in
theorem gh_tree_levels_derivation : Derives ZFAD ghTreeLevelsSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have Z : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP Z)).mp (C.2 _ .ad)
  intro f
  apply (ghTreeLevels_sat_l Z (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real dc th κ ok small bad
  constructor
  · intro P pk
    obtain ⟨cover,all⟩ := gh_exit_short_cover Z real ad dc th ok small bad pk
    refine ⟨gh_exit_short_matrix Z real ad dc th ok small bad pk,cover,?_⟩
    intro Q H T pair space tree E er test
    have pos := all E er ⟨Q,H,T,pair,space,tree,test⟩
    exact ⟨pos,gh_denormalize Z real ad dc th pos⟩
  intro Q H T pair space tree E er test
  obtain ⟨W,each,law,read,mono⟩ :=
    gh_projection_levels Z real ad dc th ok small bad pair space tree er test
  exact ⟨W,each,law,read,mono,gh_concrete_vote Z real ad dc th ok small bad each law⟩

#print axioms gh_tree_levels_derivation
end UltimateL.Intro.RankMarker
