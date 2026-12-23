import UltimateL_WoodinGHSeedFree

/-! Relative ultrafilter and size theorem in the original ZF proof relation. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

set_option maxHeartbeats 6500000 in
set_predicate GhSeedUltraLaw / ghSeedUltraLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w B C T f p s H, Formula.satisfies_isOmega_iff(w) → GhHullMap(w,T,B,C,f) →
    rd_closed_sat_l(C) → Formula.satisfies_isTransitive_iff(T) → GhSeedPoint(C,f,p,s,H) →
    (∃ X, FilterZF.source_sat_l(C,p,X) ∧ rel_ultra_sat_l(p,X,H)) ∧
    (∀ a ∈ p, ∃ A ∈ H, ∀ x, x ∈ A ↔ x ∈ p ∧ ¬ (x = a)) ∧
    (∀ A ∈ H, ∀ D, rd_entry0_sat_l(D,D,f) → (∀ i ∈ D, rd_entry0_sat_l(i,i,f)) →
      ∀ e ∈ C, ¬ Formula.satisfies_isInjectionFromTo_iff(e,A,D))⟫

noncomputable def ghSeedUltraSentence : Sentence :=
  Sentence.ofFormula ghSeedUltraLaw_m ghSeedUltraLaw_m_freeClosed

set_option maxHeartbeats 3600000 in
theorem gh_seed_ultra_derivation : Derives ZF ghSeedUltraSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro M Z env
  apply (ghSeedUltraLaw_sat_l Z (⟨Fin.elim0,env⟩ : Env M 0)).mpr
  intro w B C T f p s H hw map rc tt seed
  refine ⟨gh_seed_ultra Z hw map rc tt seed,?_,fun _ ah _ dd fix _ ec =>
    gh_seed_no_small Z hw map tt seed ah dd fix ec⟩
  intro a ap
  obtain ⟨A,ah,cut⟩ := gh_seed_free Z hw map rc tt seed ap
  refine ⟨A,ah,fun x => (cut x).trans (and_congr_right fun _ => not_congr ?_)⟩
  exact ⟨fun e => e ▸ fun _ => Iff.rfl,Z.1.eq_of_same_members x a⟩

#print axioms gh_seed_ultra_derivation
end UltimateL.Intro.RankMarker
