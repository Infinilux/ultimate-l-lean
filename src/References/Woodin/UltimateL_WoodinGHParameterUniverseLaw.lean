import UltimateL_WoodinGHParameterUniverse
import UltimateL_WoodinGHParameterPower

/-! The full SCS union and its actual quotient witnesses in the object theory. The carrier obtained for a given member contains that member literally. -/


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

set_option maxHeartbeats 5500000 in
set_predicate GhSCSUnionLaw / ghSCSUnionLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w R f g, baire_sat_l(w,R) → GhParameterIndex(w,f,g) →
    ∃ U, GhSCSUniverse(w,R,f,g,U) ∧ Formula.satisfies_isTransitive_iff(U) ∧
      (∀ x ∈ R, ∃ T, R ∈ T ∧ x ∈ T ∧ f ∈ T ∧ g ∈ T ∧ GhSCSQuotient(w,R,f,g,T)) ∧
      ∀ H ∈ U, ∃ T, H ∈ T ∧ GhSCSQuotient(w,R,f,g,T) ∧ GhParameterCarrier(w,R,f,g,T)⟫

noncomputable def ghSCSUnionSentence : Sentence :=
  Sentence.ofFormula ghSCSUnionLaw_m ghSCSUnionLaw_m_freeClosed

set_option maxHeartbeats 3600000 in
theorem gh_scs_union_derivation : Derives ZF ghSCSUnionSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro M Z env
  apply (ghSCSUnionLaw_sat_l Z (⟨Fin.elim0,env⟩ : Env M 0)).mpr
  rintro w R f g real ⟨ff,gf,pair⟩
  have idx : Kc_index_d (kp_pair_l (ZF.modelsKP Z)) w f g := ⟨ff,gf,pair⟩
  obtain ⟨U,un⟩ := gh_parameter_universe Z real idx
  refine ⟨U,un,gh_parameter_transitive Z un,fun _ xr => gh_parameter_quotient Z real idx xr,?_⟩
  intro H hu
  obtain ⟨T,ht,q⟩ := (un H).mp hu
  exact ⟨T,ht,q,gh_parameter_unquotient Z real idx q⟩

#print axioms gh_scs_union_derivation
end UltimateL.Intro.RankMarker
