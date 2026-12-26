import UltimateL_WoodinGHUnionHartogs

/-! Object-language closure under powersets of ordinals, Hartogs successors and H(κ⁺). -/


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


set_option maxHeartbeats 13000000 in
set_predicate GhUnionHereditaryLaw / ghUnionHereditaryLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w R θ f g U, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    GhParameterIndex(w,f,g) → GhSCSUniverse(w,R,f,g,U) →
    ∃ δ, GhUnionHeight(U,δ) ∧ w ∈ δ ∧ (Formula.satisfies_isCardinal_iff(δ) ∧
      ∀ α ∈ δ, ∃ μ ∈ δ, Formula.satisfies_isCardinal_iff(μ) ∧ α ∈ μ) ∧ δ ⊆ θ ∧
      ∀ κ ∈ δ, (∃ Y ∈ U, ∀ y, y ∈ Y ↔ y ⊆ κ) ∧
        (Formula.satisfies_isInfiniteCardinal_iff(w,κ) →
          ∃ η ∈ δ, Formula.satisfies_isOrdinal_iff(η) ∧
            (∀ ξ, Formula.satisfies_isOrdinal_iff(ξ) → (ξ ∈ η ↔ Formula.satisfies_cardinalLessOrEqual_iff(ξ,κ))) ∧
            ∃ X ∈ U, H_d(η,X) ∧ GhSCSQuotient(w,R,f,g,X))⟫

noncomputable def ghUnionHereditarySentence : Sentence :=
  Sentence.ofFormula ghUnionHereditaryLaw_m ghUnionHereditaryLaw_m_freeClosed

set_option maxHeartbeats 7500000 in
theorem gh_union_hereditary_derivation : Derives ZFAD ghUnionHereditarySentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have W : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP W)).mp (C.2 _ .ad)
  intro env
  apply (ghUnionHereditaryLaw_sat_l W (⟨Fin.elim0,env⟩ : Env V 0)).mpr
  rintro w R θ f g U real dc th ⟨ff,gf,pair⟩ un
  let J₀ := kp_pair_l (ZF.modelsKP W)
  have idx : Kc_index_d J₀ w f g := ⟨ff,gf,pair⟩
  obtain ⟨δ,height,card,sub,_⟩ := gh_union_height W real idx ad dc th un
  refine ⟨δ,height,(height w).mpr ⟨gh_union_omega W real idx ad dc th un,real.1.isOrdinal (ZF.modelsKP W)⟩,
    gh_union_limit_cardinal W real idx ad dc th un height card,sub,?_⟩
  intro κ kd
  obtain ⟨ku,ok⟩ := (height κ).mp kd
  obtain ⟨Y,pow⟩ := ZF.exists_powerSet W κ
  refine ⟨⟨Y,gh_union_power W real idx ad dc th un ok ku pow,pow⟩,?_⟩
  intro inf
  obtain ⟨η,hart⟩ := ZF.exists_hartogsNumber W J₀ κ
  obtain ⟨X,hh⟩ := ZF.h_exists_l J₀ W (hart.isCardinal W J₀)
  obtain ⟨o,_,ow⟩ := real.1.1.1
  obtain ⟨_,ai⟩ := inf.2
  obtain ⟨d,dk,_⟩ := ai.1.2.2 o ow
  have norm := (gh_union_norm_iff W real idx ad dc th un ok ⟨d,dk⟩).mp ku
  have q := gh_union_hereditary_quotient W real idx ad dc th inf norm hart hh
  have hu := gh_union_ordinal_slice W real idx ad dc un q (gh_union_hartogs_slice W real.1 inf hart hh)
  exact ⟨η,(height _).mpr ⟨hu,hart.1⟩,hart.1,hart.2,X,gh_union_carrier_member W real idx ad dc un q,hh,q⟩

#print axioms gh_union_hereditary_derivation
end UltimateL.Intro.RankMarker
