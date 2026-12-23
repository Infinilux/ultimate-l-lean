import UltimateL_WoodinGHUnionTreeCut

/-! Object-language height and small witnesses for the SCS union. The conclusion includes arbitrary transitive sets and one-sided projections, without auxiliary pointclass assumptions. -/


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

variable {κ δ η ν ξ α β γ ε : M.Domain}

set_option maxHeartbeats 10000000 in
set_predicate GhUnionHeightLaw / ghUnionHeightLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w R θ f g U, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    GhParameterIndex(w,f,g) → GhSCSUniverse(w,R,f,g,U) →
    ∃ δ, GhUnionHeight(U,δ) ∧ Formula.satisfies_isCardinal_iff(δ) ∧
      w ∈ δ ∧ δ ⊆ θ ∧ δ ∉ U ∧
      (∀ κ, Formula.satisfies_isOrdinal_iff(κ) → (∃ i, i ∈ κ) →
        (κ ∈ δ ↔ GhPresentedNorm(w,R,θ,κ))) ∧
      (∀ κ ∈ δ, ∀ T H, Formula.satisfies_isTransitive_iff(T) →
        Formula.satisfies_isFunctionFromTo_iff(H,κ,T) → (∀ x ∈ T, ∃ i ∈ κ, rd_entry0_sat_l(i,x,H)) → T ∈ U) ∧
      (∀ κ ∈ δ, ∀ E, E ⊆ R → GhParameterProjection(w,κ,E) → E ∈ U)⟫

noncomputable def ghUnionHeightSentence : Sentence :=
  Sentence.ofFormula ghUnionHeightLaw_m ghUnionHeightLaw_m_freeClosed

set_option maxHeartbeats 6600000 in
theorem gh_union_height_derivation : Derives ZFAD ghUnionHeightSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have W : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP W)).mp (C.2 _ .ad)
  intro env
  apply (ghUnionHeightLaw_sat_l W (⟨Fin.elim0,env⟩ : Env V 0)).mpr
  rintro w R θ f g U real dc th ⟨ff,gf,pair⟩ un
  have idx : Kc_index_d (kp_pair_l (ZF.modelsKP W)) w f g := ⟨ff,gf,pair⟩
  obtain ⟨δ,height,card,sub,no⟩ := gh_union_height W real idx ad dc th un
  refine ⟨δ,height,card,(height w).mpr ⟨gh_union_omega W real idx ad dc th un,real.1.isOrdinal (ZF.modelsKP W)⟩,
    sub,no,?_,?_,?_⟩
  · rintro κ ok ⟨i,ik⟩
    exact ((height κ).trans (and_iff_left ok)).trans
      (gh_union_norm_iff W real idx ad dc th un ok ⟨i,ik⟩)
  · intro κ kd T H tr fn onto
    exact gh_union_small_transitive W real idx ad dc th un (card.1.mem kd)
      ((height _).mp kd).1 tr fn onto
  intro κ kd E er proj
  exact gh_union_one_tree W real idx ad dc th un (card.1.mem kd) ((height _).mp kd).1 er proj

#print axioms gh_union_height_derivation
end UltimateL.Intro.RankMarker
