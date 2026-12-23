import UltimateL_WoodinGHHoldFrame

/-! Two consequences for the original signed decoder. Preserve a specified
exit over a fixed frame. On returning to the first real, either record an
actual moving coordinate or exhibit a strict descent on an intervening leg. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

set_option maxHeartbeats 7800000 in
set_predicate GhHoldTransport / ghHoldTransport_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w B C T f, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isTransitive_iff(B) →
    rd_closed_sat_l(B) → GhHullMap(w,T,B,C,f) → rd_closed_sat_l(C) →
    Formula.satisfies_isTransitive_iff(T) → rd_closed_sat_l(T) →
    ∀ q x y z α U D V E W P r u v b, GhHoldFrame(B,w,q,x,α,U,D) →
      GhHoldFrame(C,w,q,y,α,V,E) → GhHoldFrame(T,w,q,z,α,W,P) →
      GhHoldAt(w,q,x,α,U,V,D,E,r,u,v,b) →
        ∃ t h, rd_entry0_sat_l(v,t,f) ∧ rd_entry0_sat_l(b,h,f) ∧ ¬ t ∈ B ∧
          GhHoldAt(w,q,x,α,U,W,D,P,r,u,t,h)⟫

noncomputable def ghHoldTransportSentence : Sentence :=
  Sentence.ofFormula ghHoldTransport_m ghHoldTransport_m_freeClosed

set_option maxHeartbeats 4400000 in
theorem gh_hold_transport_derivation : Derives ZF ghHoldTransportSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro N Z env
  apply (ghHoldTransport_sat_l Z (⟨Fin.elim0,env⟩ : Env N 0)).mpr
  intro w B C T f hw tb rb map rc tt rt q x y z α U D V E W P r u v b src mid dst
  exact gh_hold_persistence Z hw map rc tt rt tb rb ((gh_hold_frame Z hw rb tb).mp src)
    ((gh_hold_frame Z hw rc map.1).mp mid) ((gh_hold_frame Z hw rt tt).mp dst)

set_option maxHeartbeats 8000000 in
set_predicate GhHoldDescent / ghHoldDescent_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w B C T f, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isTransitive_iff(B) →
    rd_closed_sat_l(B) → GhHullMap(w,T,B,C,f) → rd_entry0_sat_l(B,B,f) → rd_closed_sat_l(C) →
    Formula.satisfies_isTransitive_iff(T) → rd_closed_sat_l(T) →
    ∀ q x α X A V E U D W P r u, GhHoldFrame(B,w,q,x,α,X,A) →
      GhHoldFrame(C,w,q,x,α,V,E) → GhHoldFrame(T,w,q,x,α,W,P) →
      U ⊆ W → GhExitAt(w,q,x,α,V,U,E,D,r,u) →
        GhHoldShift(f,B,w,V,u) ∨ GhHoldDrop(w,q,x,α,V,U,W,E,D,P,r,u)⟫

noncomputable def ghHoldDescentSentence : Sentence :=
  Sentence.ofFormula ghHoldDescent_m ghHoldDescent_m_freeClosed

set_option maxHeartbeats 4200000 in
theorem gh_hold_drop_derivation : Derives ZF ghHoldDescentSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro N Z env
  apply (ghHoldDescent_sat_l Z (⟨Fin.elim0,env⟩ : Env N 0)).mpr
  intro w B C T f hw tb rb map bb rc tt rt q x α X A V E U D W P r u base src dst
  exact gh_hold_drop Z hw map rc tt rt tb rb bb ((gh_hold_frame Z hw rb tb).mp base)
    ((gh_hold_frame Z hw rc map.1).mp src) ((gh_hold_frame Z hw rt tt).mp dst)

#print axioms gh_hold_transport_derivation
#print axioms gh_hold_drop_derivation
end UltimateL.Intro.RankMarker
