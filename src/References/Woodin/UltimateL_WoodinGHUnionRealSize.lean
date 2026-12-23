import UltimateL_WoodinGHUnionSeedCut

/-! The union is exactly the part hereditarily enumerated by reals when the smaller model has the SCS pointclass. -/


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

variable (height : GhUnionHeight (M:=M) U δ) (card : M.IsCardinal J δ)
variable (seed : Seed (M:=M) B R S) (bound : ThetaAt Z seed β)


set_predicate GhUnionSmallIn / ghUnionSmallIn_m (R S x) in M using K, J, Z.1 :=
  ⟪∃ T F, x ∈ T ∧ la_sat_l(S,T) ∧ la_sat_l(S,F) ∧ Formula.satisfies_isTransitive_iff(T) ∧
    Formula.satisfies_isFunctionFromTo_iff(F,R,T) ∧ ∀ y ∈ T, ∃ i ∈ R, rd_entry0_sat_l(i,y,F)⟫

set_predicate GhUnionSeedOnto / ghUnionSeedOnto_m (R S κ) in M using K, J, Z.1 :=
  ⟪∃ F, la_sat_l(S,F) ∧ Formula.satisfies_isFunctionFromTo_iff(F,R,κ) ∧
      ∀ y ∈ κ, ∃ i ∈ R, rd_entry0_sat_l(i,y,F)⟫

include real idx ad dc th un seed in
theorem gh_union_small_in_seed (contains : ∀ Y, GhTwoSuslin Z w R Y → La_d S Y)
    (xu : M.mem x U) : GhUnionSmallIn Z R S x := by
  obtain ⟨T,xt,q⟩ := (un _).mp xu
  obtain ⟨ts,F,fs,fn,onto⟩ := gh_union_quotient_map_in_seed Z real idx ad dc th seed contains q
  obtain ⟨_,_,_,_,_,tr,_⟩ := q
  exact ⟨T,F,xt,ts,fs,tr,fn,onto⟩

include real idx ad dc th un seed in
theorem gh_union_of_small_in_seed (closed : ∀ Y, M.MemberSubset Y R → La_d S Y → GhTwoSuslin Z w R Y)
    (small : GhUnionSmallIn Z R S x) : M.mem x U := by
  obtain ⟨T,F,xt,ts,fs,tr,fn,onto⟩ := small
  exact (un _).mpr ⟨T,xt,gh_union_quotient_of_seed Z real idx ad dc th seed closed ts fs tr fn onto⟩

include real idx ad dc th un height card seed in
theorem gh_union_onto_iff_omits : GhUnionSeedOnto Z R S δ ↔
    ∃ Y, M.MemberSubset Y R ∧ La_d S Y ∧ ¬ GhTwoSuslin Z w R Y := by
  obtain ⟨b,bt⟩ := theta_exists (la_model_zf_l S Z seed.transitive) (seed.real Z)
  have hb : ThetaAt Z seed b.val := ⟨b,rfl,bt⟩
  have wd := (height w).mpr ⟨gh_union_omega Z real idx ad dc th un,real.1.isOrdinal K⟩
  change GhSeedNormAt Z R S δ ↔ _
  rw [gh_seed_norm_at_iff_internal_theta Z seed card.1 ⟨w,wd⟩ bt]
  constructor
  · intro gt
    apply Classical.byContradiction
    intro no
    have le := (gh_union_seed_theta_iff Z real idx ad dc th un height card seed hb).mpr
      (fun Y yr ys => Classical.byContradiction fun h => no ⟨Y,yr,ys,h⟩)
    exact KP.mem_irrefl_d K δ (le _ gt)
  rintro ⟨Y,yr,ys,no⟩
  exact gh_union_theta_above Z real idx ad dc th un height card seed hb yr ys
    (fun p => no (gh_two_suslin_of_presented Z real ad dc th p))

include real idx ad dc th un height seed in
theorem gh_union_onto_below (contains : ∀ Y, GhTwoSuslin Z w R Y → La_d S Y)
    (kd : M.mem κ δ) (ne : ∃ i, M.mem i κ) : GhUnionSeedOnto Z R S κ := by
  obtain ⟨b,bt⟩ := theta_exists (la_model_zf_l S Z seed.transitive) (seed.real Z)
  have hb : ThetaAt Z seed b.val := ⟨b,rfl,bt⟩
  exact (gh_seed_norm_at_iff_internal_theta Z seed ((height _).mp kd).2 ne bt).mpr
    (gh_union_height_le_seed Z real idx ad dc th un height seed hb contains κ kd)

#print axioms gh_union_small_in_seed
#print axioms gh_union_of_small_in_seed
#print axioms gh_union_onto_iff_omits
#print axioms gh_union_onto_below
end UltimateL.Intro.RankMarker
