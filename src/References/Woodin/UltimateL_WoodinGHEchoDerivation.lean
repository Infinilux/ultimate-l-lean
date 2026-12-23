import UltimateL_WoodinGHEchoLanguage

/-! Internal elementarity of a map between countable domains can be
checked in HC, including all internal programs and assignments. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

attribute [local simp] ghEchoLiteral_m_freeClosed

set_option maxHeartbeats 3600000 in
set_predicate GhEchoStatement / ghEchoStatement_m () bound in M using Z, Z.1, J :=
  ⟪∀ w R, baire_sat_l(w,R) → dc_sat_l(w) →
    ∀ X Y j, w ∈ X → w ∈ Y → (∃ U f, Kc_cover_d(w,U,f,X)) →
      (∃ U f, Kc_cover_d(w,U,f,Y)) → (∃ U f, Kc_cover_d(w,U,f,j)) →
      (ghEchoLiteral_sat_l(w,X,Y,j) ↔ GhEchoElem(w,X,Y,j))⟫

noncomputable def ghEchoSentence : Sentence :=
  Sentence.ofFormula ghEchoStatement_m ghEchoStatement_m_freeClosed

set_option maxHeartbeats 2200000 in
theorem gh_echo_derivation : Derives ZF ghEchoSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro V W env
  apply (ghEchoStatement_sat_l W (⟨Fin.elim0,env⟩ : Env V 0)).mpr
  intro w R real dc X Y j wx wy xh yh jh
  exact gh_echo_literal W dc real xh yh jh wx wy

#print axioms gh_echo_derivation
end UltimateL.Intro.RankMarker
