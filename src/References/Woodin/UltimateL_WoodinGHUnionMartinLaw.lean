import UltimateL_WoodinGHUnionMartin

/-! The real part of the quotient union is the Suslin/co-Suslin pointclass, over ZF + AD with DC. Neither a reflection principle nor a prior tree-to-measure conversion appears in the antecedent. -/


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

set_option maxHeartbeats 6800000 in
set_predicate GhUnionMartinLaw / ghUnionMartinLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w R f g, baire_sat_l(w,R) → dc_sat_l(w) → GhParameterIndex(w,f,g) →
    ∃ U, GhSCSUniverse(w,R,f,g,U) ∧ Formula.satisfies_isTransitive_iff(U) ∧
      ∀ E, (E ∈ U ∧ E ⊆ R ↔ GhParameterTrees(w,R,E)) ∧
        (∀ θ, Theta(R,θ) → E ⊆ R → (E ∈ U ↔ GhPresented(w,R,θ,E)))⟫

noncomputable def ghUnionMartinSentence : Sentence :=
  Sentence.ofFormula ghUnionMartinLaw_m ghUnionMartinLaw_m_freeClosed

set_option maxHeartbeats 6500000 in
theorem gh_union_martin_derivation : Derives ZFAD ghUnionMartinSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have W : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP W)).mp (C.2 _ .ad)
  intro env
  apply (ghUnionMartinLaw_sat_l W (⟨Fin.elim0,env⟩ : Env V 0)).mpr
  rintro w R f g real dc ⟨ff,gf,pair⟩
  have idx : Kc_index_d (kp_pair_l (ZF.modelsKP W)) w f g := ⟨ff,gf,pair⟩
  obtain ⟨U,un⟩ := gh_parameter_universe W real idx
  exact ⟨U,un,gh_parameter_transitive W un,fun E =>
    ⟨gh_union_two_suslin_iff W real idx ad dc un,
      fun _ t er => gh_union_presented_iff W real idx ad dc t un er⟩⟩

#print axioms gh_union_martin_derivation
end UltimateL.Intro.RankMarker
