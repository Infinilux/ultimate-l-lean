import UltimateL_WoodinGHThinCover
import UltimateL_WoodinGHBooleanDerivation

/-! ZF + AD proves the HOD capture scheme with DC as an explicit
antecedent. Both covers and the HC formula are part of the statement. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable (ψ : Kh_form_m 2)
attribute [local simp] ghHcLiteral_m_freeClosed

set_option maxHeartbeats 4000000 in
set_predicate GhThinClosure / ghThinClosure_m () bound in M using Z, Z.1, J, K, ψ :=
  ⟪∀ w R e c T g D, baire_sat_l(w,R) → dc_sat_l(w) → Formula.satisfies_isEmpty_iff(e) →
    Hod_d(c) → Hod_d(T) → Hod_d(g) → Kc_cover_d(w,T,g,c) →
    (∀ y, y ∈ D ↔ y ∈ R ∧ ghHcLiteral_sat_l(w,e,y,c)) →
    Formula.satisfies_cardinalLessOrEqual_iff(D,w) →
    Hod_d(D) ∧ (∃ U f, Hod_d(U) ∧ Hod_d(f) ∧ Kc_cover_d(w,U,f,D)) ∧
      ∀ x ∈ D, Hod_d(x)⟫

noncomputable def ghThinClosureSentence : Sentence :=
  Sentence.ofFormula (ghThinClosure_m ψ) (ghThinClosure_m_freeClosed ψ)

set_option maxHeartbeats 3200000 in
theorem gh_thin_derivation : Derives ZFAD (ghThinClosureSentence ψ) := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have D : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP D)).mp (C.2 _ .ad)
  intro f
  apply (ghThinClosure_sat_l D ψ (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R e c T g A real dc empty hc ht hg cover read small
  exact gh_thin_hod_cover D real ad dc ψ empty hc ht hg cover read small

#print axioms gh_thin_derivation
end UltimateL.Intro.RankMarker
