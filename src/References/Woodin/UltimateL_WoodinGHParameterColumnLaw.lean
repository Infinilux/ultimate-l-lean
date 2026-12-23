import UltimateL_WoodinGHParameterSigma

/-! An object-theory comparison of the SCS union and measured presentations. Each reverse direction requires only one two-sided tree code. No homogeneity of arbitrary projections is assumed. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

set_option maxHeartbeats 7600000 in
set_predicate GhSCSColumnLaw / ghSCSColumnLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w R θ f g U, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    GhParameterIndex(w,f,g) → GhSCSUniverse(w,R,f,g,U) →
    ∀ E, E ⊆ R → (GhPresented(w,R,θ,E) → E ∈ U) ∧
      (E ∈ U → ∃ B, GhParameterTrees(w,R,B) ∧ (GhPresented(w,R,θ,B) → GhPresented(w,R,θ,E)))⟫

noncomputable def ghSCSColumnSentence : Sentence :=
  Sentence.ofFormula ghSCSColumnLaw_m ghSCSColumnLaw_m_freeClosed

set_option maxHeartbeats 5400000 in
theorem gh_scs_column_derivation : Derives ZFAD ghSCSColumnSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have W : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP W)).mp (C.2 _ .ad)
  intro env
  apply (ghSCSColumnLaw_sat_l W (⟨Fin.elim0,env⟩ : Env V 0)).mpr
  rintro w R θ f g U real dc th ⟨ff,gf,pair⟩ un E er
  have idx : Kc_index_d (kp_pair_l (ZF.modelsKP W)) w f g := ⟨ff,gf,pair⟩
  exact ⟨gh_scs_contains_presented W real idx ad dc th un er,
    gh_scs_column W real idx ad dc th un er⟩

#print axioms gh_scs_column_derivation
end UltimateL.Intro.RankMarker
