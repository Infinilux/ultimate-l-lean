import UltimateL_WoodinGHCriticalStable

/-! A single hereditarily countable challenge synchronizes the critical ordinal of all replies. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax


set_option maxHeartbeats 10800000 in
set_predicate GhCriticalLaw / ghCriticalLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w B C T f r s, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isTransitive_iff(B) → w ∈ B → GhHullMap(w,T,B,C,f) →
    rd_closed_sat_l(C) → Formula.satisfies_isTransitive_iff(T) →
    Formula.satisfies_isOrdinal_iff(r) → rd_entry0_sat_l(r,s,f) → r ∈ s →
    ∃ κ e, (κ = r ∨ κ ∈ r) ∧ GhCriticalFirst(C,w,κ) ∧ (∃ A g, Kc_cover_d(w,A,g,e)) ∧
      Formula.satisfies_isInjectionFromTo_iff(e,κ,w) ∧
      ∀ N h, GhHullMap(w,N,B,C,h) → Formula.satisfies_isTransitive_iff(N) →
        e ∈ N → ∃ H, GhCriticalMeasure(w,C,h,κ,H)⟫

noncomputable def ghCriticalSentence : Sentence :=
  Sentence.ofFormula ghCriticalLaw_m ghCriticalLaw_m_freeClosed

set_option maxHeartbeats 4700000 in
theorem gh_critical_derivation : Derives ZF ghCriticalSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro M Z env
  apply (ghCriticalLaw_sat_l Z (⟨Fin.elim0,env⟩ : Env M 0)).mpr
  intro w B C T f r s hw tb wb map rc tt ord rs lt
  obtain ⟨κ,low,first⟩ := gh_critical_first Z hw map tt tb wb ord rs lt
  obtain ⟨e,eh,inj⟩ := gh_critical_challenge Z hw first map.1 map.2.1 (map.2.2.1 w wb)
  exact ⟨κ,e,low.imp_left (fun (eq : κ = r) => by subst κ; exact fun _ => Iff.rfl),first,eh,inj,fun _ _ lift tn en =>
    gh_critical_measure Z hw lift rc tn tb wb (gh_critical_stable Z hw lift tn tb wb first en inj)⟩

#print axioms gh_critical_derivation
end UltimateL.Intro.RankMarker
