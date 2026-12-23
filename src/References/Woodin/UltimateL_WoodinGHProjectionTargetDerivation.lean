import UltimateL_WoodinGHProjectionVote
import UltimateL_WoodinGHMartinVoteDerivation

/-! The common target is independent of the projected set and of its alphabet. The conclusion uses an ordinary positive reduction. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative

set_option maxHeartbeats 2600000 in
set_predicate GhOrdinalImage / ghOrdinalImage_m (w E) in M using Z, Z.1, J :=
  ⟪∃ p Q H T, Formula.satisfies_isOrdinal_iff(p) ∧
    Formula.satisfies_isCartesianProduct_iff(Q,w,p) ∧ fseq_space_sat_l(w,Q,H) ∧ Tree_d(H,T) ∧
    ∀ x, Fn0_d(w,w,x) → (tp_projection_sat_l(w,w,Q,H,T,x) ↔ x ∈ E)⟫

set_option maxHeartbeats 4200000 in
set_predicate GhProjectionTarget / ghProjectionTarget_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    ∀ κ, Formula.satisfies_isOrdinal_iff(κ) → (∀ i ∈ κ, GhUnionClosed(w,R,θ,i)) →
      ¬ GhUnionClosed(w,R,θ,κ) → ¬ GhMeasureCover(w,R,κ) →
        ∃ B C, GhLevelUnion(w,R,θ,κ,B) ∧ cm_sat_l(R,B,C) ∧ ¬ GhOrdinalImage(w,C) ∧
          ∀ E, E ⊆ R → GhOrdinalImage(w,E) →
            (∃ f, WadgeMap(w,R,f) ∧ ∀ x ∈ R, ∀ y ∈ R,
              rd_entry0_sat_l(x,y,f) → (x ∈ E ↔ y ∈ B)) ∧
            ∃ W, (∀ i ∈ κ, ∀ A, GhIndexCell(R,W,i,A) → GhPresented(w,R,θ,A)) ∧
              GhIndexUnion(R,W,κ,E) ∧ GhConcreteVote(w,R,θ,κ,W,E)⟫

noncomputable def ghProjectionTargetSentence : Sentence :=
  Sentence.ofFormula ghProjectionTarget_m ghProjectionTarget_m_freeClosed

set_option maxHeartbeats 3400000 in
theorem gh_projection_target_derivation : Derives ZFAD ghProjectionTargetSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have Z : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP Z)).mp (C.2 _ .ad)
  intro f
  apply (ghProjectionTarget_sat_l Z (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real dc th κ ok small bad nc
  obtain ⟨B,D,levels,cm,target,no⟩ := gh_projection_target_at_exit Z real ad dc th ok small bad nc
  refine ⟨B,D,levels,cm,?_,?_⟩
  · rintro ⟨p,Q,H,T,op,proj⟩
    exact no ⟨p,op,Q,H,T,proj⟩
  rintro E er ⟨p,Q,H,T,op,proj⟩
  have red := target p op E er ⟨Q,H,T,proj⟩
  obtain ⟨W,each,law⟩ := gh_level_of_reduction Z real ad dc th levels er red
  obtain ⟨g,map,test⟩ := red
  exact ⟨⟨g,map,test⟩,W,each,law,gh_concrete_vote Z real ad dc th ok small bad each law⟩

#print axioms gh_projection_target_derivation
end UltimateL.Intro.RankMarker
