import UltimateL_WoodinGHUnionRealSize

/-! Object formulation of the height cut for all same-real seed models and its hereditary-size interpretation. -/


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


set_option maxHeartbeats 14000000 in
set_predicate GhUnionSeedLaw / ghUnionSeedLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w R θ f g U, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    GhParameterIndex(w,f,g) → GhSCSUniverse(w,R,f,g,U) →
    ∃ δ, GhUnionHeight(U,δ) ∧ ∀ B S, (∃ p, pair_sat_l(p,B,R) ∧ tc_sat_l(p,S)) →
      (GhUnionSeedOnto(R,S,δ) ↔ ∃ Y, Y ⊆ R ∧ la_sat_l(S,Y) ∧ ¬ GhParameterTrees(w,R,Y)) ∧
      ((∀ Y, GhParameterTrees(w,R,Y) → la_sat_l(S,Y)) →
        (∀ x ∈ U, la_sat_l(S,x) ∧ GhUnionSmallIn(R,S,x)) ∧
        (∀ κ ∈ δ, (∃ i, i ∈ κ) → GhUnionSeedOnto(R,S,κ)) ∧
        (¬ GhUnionSeedOnto(R,S,δ) → ∀ x, x ∈ U ↔ GhUnionSmallIn(R,S,x)))⟫

noncomputable def ghUnionSeedSentence : Sentence :=
  Sentence.ofFormula ghUnionSeedLaw_m ghUnionSeedLaw_m_freeClosed

set_option maxHeartbeats 7500000 in
theorem gh_union_seed_derivation : Derives ZFAD ghUnionSeedSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have W : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP W)).mp (C.2 _ .ad)
  intro env
  apply (ghUnionSeedLaw_sat_l W (⟨Fin.elim0,env⟩ : Env V 0)).mpr
  rintro w R θ f g U real dc th ⟨ff,gf,pair⟩ un
  have idx : Kc_index_d (kp_pair_l (ZF.modelsKP W)) w f g := ⟨ff,gf,pair⟩
  obtain ⟨δ,height,card,_,_⟩ := gh_union_height W real idx ad dc th un
  refine ⟨δ,height,?_⟩
  intro B S seed
  have law := gh_union_onto_iff_omits W real idx ad dc th un height card (B:=B) (S:=S) seed
  refine ⟨law,?_⟩
  intro contains
  have small x (h : V.mem x U) := gh_union_small_in_seed W real idx ad dc th un seed contains h
  refine ⟨fun x xu => ⟨gh_union_subset_seed W real idx ad dc th un seed contains xu,small _ xu⟩,
    fun _ kd ne => gh_union_onto_below W real idx ad dc th un height seed contains kd ne,?_⟩
  intro no x
  have closed Y (yr : V.MemberSubset Y R) (ys : La_d S Y) : GhTwoSuslin W w R Y :=
    Classical.byContradiction fun h => no (law.mpr ⟨Y,yr,ys,h⟩)
  exact ⟨small x,gh_union_of_small_in_seed W real idx ad dc th un seed closed⟩

#print axioms gh_union_seed_derivation
end UltimateL.Intro.RankMarker
