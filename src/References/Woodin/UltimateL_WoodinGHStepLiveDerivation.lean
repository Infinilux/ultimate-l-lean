import UltimateL_WoodinGHStepLive

/-! The retained-witness alternative forces movement away from the reset coordinate. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

set_option maxHeartbeats 8500000 in
set_predicate GhStepLiveLaw / ghStepLiveLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w B C T f, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isTransitive_iff(B) →
    rd_closed_sat_l(B) → GhHullMap(w,T,B,C,f) → rd_entry0_sat_l(B,B,f) → rd_closed_sat_l(C) →
    Formula.satisfies_isTransitive_iff(T) → rd_closed_sat_l(T) →
    ∀ q x α X A V E U D W P r u v b, GhHoldFrame(B,w,q,x,α,X,A) →
      GhHoldFrame(C,w,q,x,α,V,E) → GhHoldFrame(T,w,q,x,α,W,P) →
      U ⊆ W → GhHoldAt(w,q,x,α,V,U,E,D,r,u,v,b) →
        GhHoldDrop(w,q,x,α,V,U,W,E,D,P,r,u) ∨ GhHoldLive(f,w,q,x,α,V,U,W,E,D,P,r,u,v,b) ∧
          GhStepActive(f,B,C,T,w,V,u,v,b)⟫

noncomputable def ghStepLiveLawSentence : Sentence :=
  Sentence.ofFormula ghStepLiveLaw_m ghStepLiveLaw_m_freeClosed

set_option maxHeartbeats 4600000 in
theorem gh_step_live_derivation : Derives ZF ghStepLiveLawSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro N Z env
  apply (ghStepLiveLaw_sat_l Z (⟨Fin.elim0,env⟩ : Env N 0)).mpr
  intro w B C T f hw tb rb map bb rc tt rt q x α X A V E U D W P r u v b base src dst uw hit
  have base' := (gh_hold_frame Z hw rb tb).mp base
  have src' := (gh_hold_frame Z hw rc map.1).mp src
  have dst' := (gh_hold_frame Z hw rt tt).mp dst
  exact (gh_hold_live_child Z hw map rc tt rt tb rb base' src' dst' uw hit).imp_right
    (fun live => ⟨live,gh_step_live Z hw map tt tb bb (gh_hold_domain Z base').1 src' dst' live⟩)

#print axioms gh_step_live_derivation
end UltimateL.Intro.RankMarker
