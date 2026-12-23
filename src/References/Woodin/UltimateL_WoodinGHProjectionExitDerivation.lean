import UltimateL_WoodinGHProjectionExit

/-! No assumption about a failure of closure is needed here. A nonpresented tree projection forces a least failed length, bounded by its own ordinal alphabet. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative

set_option maxHeartbeats 3600000 in
set_predicate GhProjectionExitAt / ghProjectionExitAt_m (w R θ P E) in M using Z, Z.1, J :=
  ⟪GhPresented(w,R,θ,E) ∨
    ∃ κ ∈ θ, κ ⊆ P ∧ w ∈ κ ∧ Formula.satisfies_isRegularCardinal_iff(κ) ∧
      (∀ i ∈ κ, GhUnionClosed(w,R,θ,i)) ∧ ¬ GhUnionClosed(w,R,θ,κ) ∧
      (∀ i ∈ κ, GhMatrix(w,R,θ,i) ∧ GhMeasureCover(w,R,i)) ∧
      (κ ∈ P ∨ ∃ W, (∀ i ∈ κ, ∀ A, GhIndexCell(R,W,i,A) → GhPresented(w,R,θ,A)) ∧
        GhIndexUnion(R,W,κ,E) ∧ GhConcreteVote(w,R,θ,κ,W,E))⟫

set_option maxHeartbeats 3900000 in
set_predicate GhProjectionExit / ghProjectionExit_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    ∀ P, Formula.satisfies_isOrdinal_iff(P) →
      ∀ Q H T, Formula.satisfies_isCartesianProduct_iff(Q,w,P) →
        fseq_space_sat_l(w,Q,H) → Tree_d(H,T) →
        ∀ E, E ⊆ R → (∀ x, Fn0_d(w,w,x) → (tp_projection_sat_l(w,w,Q,H,T,x) ↔ x ∈ E)) →
          GhProjectionExitAt(w,R,θ,P,E)⟫

noncomputable def ghProjectionExitSentence : Sentence :=
  Sentence.ofFormula ghProjectionExit_m ghProjectionExit_m_freeClosed

set_option maxHeartbeats 3200000 in
theorem gh_projection_exit_derivation : Derives ZFAD ghProjectionExitSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have Z : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP Z)).mp (C.2 _ .ad)
  intro f
  apply (ghProjectionExit_sat_l Z (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real dc th P op Q H T pair space tree E er test
  by_cases yes : GhPresented Z w R θ E
  · exact .inl yes
  have proj : GhOrdinaryProjection Z w P E := ⟨Q,H,T,pair,space,tree,test⟩
  obtain ⟨κ,kt,sub,bad,small⟩ := gh_exit_of_projection Z real ad dc th op er proj yes
  have ok := th.1.mem kt
  refine .inr ⟨κ,kt,sub,gh_exit_uncountable Z real ad dc th ok bad,
    gh_exit_regular Z real ad dc th ok small bad,small,bad,
    fun _ ik => ⟨gh_exit_short_matrix Z real ad dc th ok small bad ik,
      (gh_exit_short_cover Z real ad dc th ok small bad ik).1⟩,?_⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ok op with eq|kp|pk
  · subst P
    obtain ⟨W,each,law⟩ := gh_level_union_of_projection Z real ad dc th ok small bad er proj
    exact .inr ⟨W,each,law,gh_concrete_vote Z real ad dc th ok small bad each law⟩
  · exact .inl kp
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) P (sub P pk)).elim

#print axioms gh_projection_exit_derivation
end UltimateL.Intro.RankMarker
