import UltimateL_WoodinGHSeedDiagonal

/-! The original kernel derives both the completeness bound and its strict limitation. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

set_option maxHeartbeats 4400000 in
set_predicate GhSeedComplete / ghSeedComplete_m (C D p H) in M using Z.1, J :=
  ⟪∀ g ∈ C, Formula.satisfies_isFunctionFromTo_iff(g,D,H) → ∃ X ∈ H, ∀ x,
    x ∈ X ↔ x ∈ p ∧ ∀ i ∈ D, ∀ A, rd_entry0_sat_l(i,A,g) → x ∈ A⟫

set_option maxHeartbeats 6900000 in
set_predicate GhSeedCompleteLaw / ghSeedCompleteLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w B C T f p s H, Formula.satisfies_isOmega_iff(w) → GhHullMap(w,T,B,C,f) →
    rd_closed_sat_l(C) → Formula.satisfies_isTransitive_iff(T) → GhSeedPoint(C,f,p,s,H) →
    (∀ D, rd_entry0_sat_l(D,D,f) → (∀ i ∈ D, rd_entry0_sat_l(i,i,f)) →
      GhSeedComplete(C,D,p,H)) ∧
    (w ∈ B → Formula.satisfies_isTransitive_iff(B) → GhSeedComplete(C,w,p,H)) ∧
    ¬ FilterZF.Cc_d(w,p,H)⟫

noncomputable def ghSeedCompleteSentence : Sentence :=
  Sentence.ofFormula ghSeedCompleteLaw_m ghSeedCompleteLaw_m_freeClosed

set_option maxHeartbeats 3200000 in
theorem gh_seed_complete_derivation : Derives ZF ghSeedCompleteSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro M Z env
  apply (ghSeedCompleteLaw_sat_l Z (⟨Fin.elim0,env⟩ : Env M 0)).mpr
  intro w B C T f p s H hw map rc tt seed
  have all D (dd : Rd_entry_d D D f) (fix : ∀ i, M.mem i D → Rd_entry_d i i f) :
      GhSeedComplete Z C D p H :=
    fun _ gc fn => gh_seed_sequence Z hw map rc tt seed dd fix gc fn
  exact ⟨all,fun wb tb => all w (map.2.2.2.1 w wb)
    (fun i iw => map.2.2.2.1 i (tb w wb i iw)),gh_seed_not_cc Z hw map rc tt seed⟩

#print axioms gh_seed_complete_derivation
end UltimateL.Intro.RankMarker
