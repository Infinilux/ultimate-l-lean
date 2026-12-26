import UltimateL_WoodinGHHcTruthLanguage

/-! For every fixed HC formula the original theory proves the
correctness of its bounded real certificate, also for an arbitrary
predicate on the reals. DC is a premise in the object language. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
open Pmax
variable {T w D E R V q f g h x A W : M.Domain}
variable (dc : Dc_d J w) (real : Baire_d J w R)
variable (φ : Kh_form_m 2)
local_alias "Test" => ghHcCompiled φ

attribute [local simp] ghHcLiteral_m_freeClosed

set_option maxHeartbeats 4000000 in
set_predicate GhHcTruthScheme / ghHcTruthScheme_m () bound in M using Z, Z.1, J, K, φ :=
  ⟪∀ w R A, baire_sat_l(w,R) → dc_sat_l(w) → A ⊆ R →
    ∀ x ∈ R, ∀ q V h, Kc_cover_d(w,V,h,q) →
      (ghHcLiteral_sat_l(w,A,x,q) ↔ ∃ D, GhHcCert[ghHcCompiled φ] (w,R,A,D,x,q)) ∧
      (ghHcLiteral_sat_l(w,A,x,q) ↔ ∃ D T f, Kc_cover_d(w,T,f,D) ∧
        GhHcCert[ghHcCompiled φ] (w,R,A,D,x,q))⟫

noncomputable def ghHcTruthSchemeSentence : Sentence :=
  Sentence.ofFormula (ghHcTruthScheme_m φ) (ghHcTruthScheme_m_freeClosed φ)

set_option maxHeartbeats 3800000 in
theorem gh_hc_truth_scheme_derivation : Derives ZF (ghHcTruthSchemeSentence φ) := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro V W f
  apply (ghHcTruthScheme_sat_l W φ (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R A real dc ar x xr q T h cover
  have get := gh_hc_cert_build W dc real φ ar xr ⟨T,h,cover⟩
  constructor
  · constructor
    · intro ok
      obtain ⟨D,_,hit⟩ := get ok
      exact ⟨D,hit⟩
    rintro ⟨D,hit⟩
    exact (gh_hc_cert_read W dc real φ ar hit).2
  constructor
  · intro ok
    obtain ⟨D,⟨E,g,small⟩,hit⟩ := get ok
    exact ⟨D,E,g,small,hit⟩
  rintro ⟨D,E,g,_,hit⟩
  exact (gh_hc_cert_read W dc real φ ar hit).2

#print axioms gh_hc_truth_scheme_derivation
end UltimateL.Intro.RankMarker
