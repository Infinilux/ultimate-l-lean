import UltimateL_WoodinGHPathCount
import UltimateL_WoodinGHRichRankDerivation

/-! Object-language version of the countable image theorem. The
path relation is arbitrary and the image may be given just by a
countable superset. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

set_predicate GhPathMatch / ghPathMatch_m (n f g) in M :=
  ⟪∀ i ∈ n, ∀ v, rd_entry0_sat_l(i,v,f) ↔ rd_entry0_sat_l(i,v,g)⟫

set_option maxHeartbeats 4000000 in
set_predicate GhPathCountable / ghPathCountable_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w A F D, Formula.satisfies_isOmega_iff(w) → dc_sat_l(w) → Hod_d(A) → Od_d(F) →
    (∀ f x, rd_entry0_sat_l(f,x,F) → Fn0_d(w,A,f) ∧ x ∈ D) →
    (∀ f, Fn0_d(w,A,f) → (∀ n ∈ w, ∃ g x, rd_entry0_sat_l(g,x,F) ∧ GhPathMatch(n,f,g)) →
      ∃ x, rd_entry0_sat_l(f,x,F)) →
    (∀ f x y, rd_entry0_sat_l(f,x,F) → ¬ Formula.satisfies_extensionalEq_iff_eq(x,y) →
      ∃ n ∈ w, ∀ g, rd_entry0_sat_l(g,y,F) → ¬ GhPathMatch(n,f,g)) →
    Formula.satisfies_cardinalLessOrEqual_iff(D,w) →
    ∀ f x, rd_entry0_sat_l(f,x,F) → Od_d(x)⟫

noncomputable def ghPathCountableSentence : Sentence :=
  Sentence.ofFormula ghPathCountable_m ghPathCountable_m_freeClosed

set_option maxHeartbeats 2400000 in
theorem gh_path_derivation : Derives ZF ghPathCountableSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro V Y f
  apply (ghPathCountable_sat_l Y (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w A F D hw dc ha od rel closed apart small g x gx
  exact gh_path_count Y hw (fun a b ab => (rel a b ab).1) ha od apart dc closed
    (fun a b ab => (rel a b ab).2) small gx

#print axioms gh_path_derivation
end UltimateL.Intro.RankMarker
