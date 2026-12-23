import UltimateL_WoodinGHStepChain

/-! Object proof of descent along two interleaved elementary returns. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

set_option maxHeartbeats 9600000 in
set_predicate GhStepLaw / ghStepLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w B C Y T L f h, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isTransitive_iff(B) →
    rd_closed_sat_l(B) → GhHullMap(w,T,B,C,f) → rd_entry0_sat_l(B,B,f) → rd_closed_sat_l(C) →
    GhHullMap(w,L,C,Y,h) → rd_entry0_sat_l(C,C,h) → rd_closed_sat_l(Y) →
    Formula.satisfies_isTransitive_iff(T) → rd_closed_sat_l(T) → Y ⊆ T →
    Formula.satisfies_isTransitive_iff(L) → rd_closed_sat_l(L) → T ⊆ L →
    ∀ q x y α A Z₀ V E U D W P X Q i l, GhHoldFrame(B,w,q,x,α,A,Z₀) →
      GhHoldFrame(C,w,q,x,α,V,E) → GhHoldFrame(Y,w,q,y,α,U,D) →
      GhHoldFrame(T,w,q,x,α,W,P) → GhHoldFrame(L,w,q,y,α,X,Q) →
      GhExitAt(w,q,x,α,V,U,E,D,i,l) → GhStepChain(w,B,C,Y,T,L,f,h,q,x,α,V,E,U,D,W,P,X,Q)⟫

noncomputable def ghStepSentence : Sentence := Sentence.ofFormula ghStepLaw_m ghStepLaw_m_freeClosed

set_option maxHeartbeats 6400000 in
theorem gh_step_derivation : Derives ZF ghStepSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro M Z env
  apply (ghStepLaw_sat_l Z (⟨Fin.elim0,env⟩ : Env M 0)).mpr
  intro w B C Y T L f h hw tb rb map bb rc link cc ry tt rt yt tl rl lt
    q x y α A Z₀ V E U D W P X Q i l base first second third fourth
  exact gh_step_chain Z hw map rc tt rt tb rb bb link ry cc tl rl yt lt
    ((gh_hold_frame Z hw rb tb).mp base) ((gh_hold_frame Z hw rc map.1).mp first)
    ((gh_hold_frame Z hw ry link.1).mp second) ((gh_hold_frame Z hw rt tt).mp third)
    ((gh_hold_frame Z hw rl tl).mp fourth)

#print axioms gh_step_derivation
end UltimateL.Intro.RankMarker
