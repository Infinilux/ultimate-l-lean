import UltimateL_WoodinGHUnionSmallCarrier

/-! Construct the exact ordinal cut by Separation below Θ. It is an initial ordinal because any transitive ordinal enumerated by one of its members belongs to the union. -/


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

set_predicate GhUnionHeight / ghUnionHeight_m (U δ) in M using Z.1 :=
  ⟪∀ x, x ∈ δ ↔ x ∈ U ∧ Formula.satisfies_isOrdinal_iff(x)⟫

include real idx ad dc th un in
theorem gh_union_ordinal_bound (ok : M.IsOrdinal κ) (ku : M.mem κ U) :
    M.mem κ θ := by
  obtain ⟨η,oh,su⟩ := KP.ordinal_successor_l K ok
  obtain ⟨F,_,fn,onto,_⟩ := gh_union_successor_norm Z real idx ad dc th un ok su ku
  exact th.1.transitive η (surjection_below_theta Z th oh fn onto) κ su.predecessor_mem

include real idx ad dc th un in
set_option maxHeartbeats 2000000 in
theorem gh_union_height :
    ∃ δ, GhUnionHeight (M:=M) U δ ∧ M.IsCardinal J δ ∧ M.MemberSubset δ θ ∧ ¬ M.mem δ U := by
  obtainₛ δ,cut := ⟪x ∈ θ | x ∈ U⟫
  have law : GhUnionHeight (M:=M) U δ := by
    intro x
    exact (cut x).trans ⟨fun h => ⟨h.2,th.1.mem h.1⟩,fun h =>
      ⟨gh_union_ordinal_bound Z real idx ad dc th un h.2 h.1,h.1⟩⟩
  have sub : M.MemberSubset δ θ := fun i h => ((cut i).mp h).1
  have ord : M.IsOrdinal δ := by
    apply th.1.of_transitive_subset sub
    intro a ha b ba
    obtain ⟨au,oa⟩ := (law a).mp ha
    exact (law b).mpr ⟨gh_parameter_transitive Z un a au b ba,oa.mem ba⟩
  have no : ¬ M.mem δ U := fun h => KP.mem_irrefl_d K δ ((law δ).mpr ⟨h,ord⟩)
  refine ⟨δ,law,⟨ord,?_⟩,sub,no⟩
  rintro κ kd ⟨H,bij⟩
  exact no (gh_union_small_transitive Z real idx ad dc th un (ord.mem kd)
    ((law _).mp kd).1 ord.transitive bij.1.1 bij.2)

#print axioms gh_union_ordinal_bound
#print axioms gh_union_height
end UltimateL.Intro.RankMarker
