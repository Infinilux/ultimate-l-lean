import UltimateL_WoodinGHHoldSearchTruth

/-! ZF proves row preservation, existential pullback at a moving
assignment, and a common bounded witness at a fixed assignment. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

set_option maxHeartbeats 4000000 in
set_predicate GhHoldData / ghHoldData_m (C w V E m F c S H) in M using Z, Z.1, K, J :=
  ⟪w ∈ C ∧ V ∈ C ∧ (E ∈ C ∧ ∀ h ∈ C, h ∈ E ↔ Formula.satisfies_isFunctionFromTo_iff(h,w,V)) ∧
    c ∈ C ∧ S ∈ C ∧ m ∈ C ∧ F ∈ C ∧ H ∈ C ∧ Sfm_d(w,m,F) ∧ Smem_d(c,V,S) ∧
    Seval_d(V,S,E,F,m,H)⟫

set_option maxHeartbeats 7100000 in
set_predicate GhHoldConclusions / ghHoldConclusions_m (f B m F V S E W Y D) in M using Z, Z.1, K, J :=
  ⟪(∀ k ∈ m, ∀ g ∈ E, ∀ h, rd_entry0_sat_l(g,h,f) → h ∈ D ∧
      (Ssat_d(V,S,E,F,m,k,g) ↔ Ssat_d(W,Y,D,F,m,k,h))) ∧
    (∀ r d i j, rd_entry0_sat_l(r,d,F) → gh_ex_edge_read(d,i,j) →
      ∀ u ∈ E, ∀ t, rd_entry0_sat_l(u,t,f) →
        ((∃ v b, v ∈ V ∧ Senv_update_d(u,i,v,b) ∧ Ssat_d(V,S,E,F,m,j,b)) ↔
          ∃ z h, z ∈ W ∧ Senv_update_d(t,i,z,h) ∧ Ssat_d(W,Y,D,F,m,j,h))) ∧
    (∀ j ∈ m, ∀ i u, rd_entry0_sat_l(i,i,f) → rd_entry0_sat_l(u,u,f) → rd_entry0_sat_l(B,B,f) →
      (∃ z h, z ∈ W ∧ z ⊆ B ∧ Senv_update_d(u,i,z,h) ∧ Ssat_d(W,Y,D,F,m,j,h)) →
        ∃ v b, v ∈ V ∧ v ∈ W ∧ v ⊆ B ∧ rd_entry0_sat_l(v,v,f) ∧ rd_entry0_sat_l(b,b,f) ∧
          Senv_update_d(u,i,v,b) ∧ Ssat_d(V,S,E,F,m,j,b) ∧ Ssat_d(W,Y,D,F,m,j,b))⟫

set_option maxHeartbeats 6500000 in
set_predicate GhHoldLaw / ghHoldLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w B C T f, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isTransitive_iff(B) →
    rd_closed_sat_l(B) → w ∈ B → GhHullMap(w,T,B,C,f) → rd_closed_sat_l(C) →
    Formula.satisfies_isTransitive_iff(T) → rd_closed_sat_l(T) →
    ∀ m F V E c S H W D d Y G, GhHoldData(C,w,V,E,m,F,c,S,H) →
      GhHoldData(T,w,W,D,m,F,d,Y,G) → rd_entry0_sat_l(V,W,f) →
      GhHoldConclusions(f,B,m,F,V,S,E,W,Y,D)⟫

noncomputable def ghHoldSentence : Sentence := Sentence.ofFormula ghHoldLaw_m ghHoldLaw_m_freeClosed

set_option maxHeartbeats 5200000 in
theorem gh_hold_derivation : Derives ZF ghHoldSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro N Z env
  apply (ghHoldLaw_sat_l Z (⟨Fin.elim0,env⟩ : Env N 0)).mpr
  intro w B C T f hw tb rb wb map rc tt rt m F V E c S H W D d Y G src dst vw
  have h := gh_hold_transfer Z hw map rc tt rt tb rb wb src dst vw
  exact ⟨h,fun _ _ _ _ rd op _ ue _ ut => gh_hold_pullback Z src dst h rd op ue ut,
    fun _ jm _ _ ii uu bb => gh_hold_common Z hw map rc tt rt tb rb wb src dst vw jm ii uu bb⟩

#print axioms gh_hold_derivation
end UltimateL.Intro.RankMarker
