import UltimateL_WoodinGHKunenOD
import UltimateL_Intro_ReflectionSchema

/-! Object-language statements of the fine measure theorem and
Kunen's OD theorem, using dependent choice in the antecedent. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse

set_predicate GhKunen / ghKunen_m () bound in M using Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    ∀ κ ∈ θ, ∀ V, FilterZF.maximal_sat_d(κ,V) → FilterZF.Cc_d(w,κ,V) → Od_d(V)⟫

noncomputable def ghKunenSentence : Sentence :=
  Sentence.ofFormula ghKunen_m ghKunen_m_freeClosed

theorem gh_kunen_derivation : Derives ZFAD ghKunenSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have D : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP D)).mp (C.2 _ .ad)
  intro f
  apply (ghKunen_sat_l D (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real dc th κ kt U ultra cc
  exact gh_kunen_od D real ultra cc ad dc th kt

set_predicate GhConeTheorem / ghConeTheorem_m () bound in M using Z.1, J, K :=
  ⟪∀ w R, baire_sat_l(w,R) → dc_sat_l(w) → ∃ D U,
    Od_d(D) ∧ Od_d(U) ∧ GhPower(R,D) ∧ FilterZF.maximal_sat_d(D,U) ∧ FilterZF.Cc_d(w,D,U) ∧
    (∀ c ∈ R, ∃ A ∈ U, ∀ S ∈ A, c ∈ S) ∧
    ∃ A ∈ U, ∀ S ∈ A, S ⊆ R ∧ ∃ f, fn0_sat_l(w,S,f) ∧
      Formula.satisfies_isSurjectiveOnto_iff(f,w,S)⟫

noncomputable def ghMartinSentence : Sentence :=
  Sentence.ofFormula ghConeTheorem_m ghConeTheorem_m_freeClosed

theorem gh_martin_derivation : Derives ZFAD ghMartinSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have D : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP D)).mp (C.2 _ .ad)
  intro f
  apply (ghConeTheorem_sat_l D (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R real dc
  exact gh_martin_od D real ad dc

#print axioms gh_kunen_derivation
#print axioms gh_martin_derivation
end UltimateL.Intro.RankMarker
