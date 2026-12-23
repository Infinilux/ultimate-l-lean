import UltimateL_WoodinGHStepSelection

/-! In ZF the same old coordinate, critical object and trace work simultaneously
for every commuting copy covering the chosen point. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

set_option maxHeartbeats 8100000 in
set_predicate GhStepSelectionLaw / ghStepSelectionLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w B C T f, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isTransitive_iff(B) →
    w ∈ B → GhHullMap(w,T,B,C,f) → rd_closed_sat_l(C) →
    Formula.satisfies_isTransitive_iff(T) → rd_closed_sat_l(T) →
    ∀ q x α V E U D W P r u v b, GhHoldFrame(C,w,q,x,α,V,E) → GhHoldFrame(T,w,q,x,α,W,P) →
      GhHoldLive(f,w,q,x,α,V,U,W,E,D,P,r,u,v,b) →
      ∃ i n z p s H, s ∈ T ∧ GhStepSelection(w,C,T,f,V,u,v,b,i,n,z,p,s,H) ∧
        ∀ N k h Y t, GhHullMap(w,N,B,C,k) → GhHullMap(w,T,Y,N,h) → C ⊆ Y →
          (∀ a d l, rd_entry0_sat_l(a,d,k) → rd_entry0_sat_l(d,l,h) → rd_entry0_sat_l(a,l,f)) →
          rd_entry0_sat_l(t,s,h) → GhStepSelection(w,C,N,k,V,u,v,b,i,n,z,p,t,H)⟫

noncomputable def ghStepSelectionSentence : Sentence :=
  Sentence.ofFormula ghStepSelectionLaw_m ghStepSelectionLaw_m_freeClosed

set_option maxHeartbeats 4500000 in
theorem gh_step_selection_derivation : Derives ZF ghStepSelectionSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro M Z env
  apply (ghStepSelectionLaw_sat_l Z (⟨Fin.elim0,env⟩ : Env M 0)).mpr
  intro w B C T f hw tb wb map rc tt rt q x α V E U D W P r u v b src dst live
  obtain ⟨i,n,z,p,s,H,st,sel⟩ := gh_step_selection Z hw map tt tb wb
    ((gh_hold_frame Z hw rc map.1).mp src) ((gh_hold_frame Z hw rt tt).mp dst) live
  refine ⟨i,n,z,p,s,H,st,sel,?_⟩
  intro N k h Y t left right cy comm ts
  exact gh_step_selection_factor Z hw map left right cy comm ts sel

#print axioms gh_step_selection_derivation
end UltimateL.Intro.RankMarker
