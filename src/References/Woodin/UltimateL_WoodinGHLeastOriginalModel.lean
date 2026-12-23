import UltimateL_WoodinGHOriginalExitHeight
import UltimateL_WoodinGHOriginalBoundary
import UltimateL_WoodinGHSeedCone

/-! A least real solution, its diagonal and its actual generator define
the same relative model. This is equality of generated classes, without
identifying their Wadge degrees. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R θ κ x f g I A S Y E D H B U β : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (ok : M.IsOrdinal κ) (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)

variable (er : M.MemberSubset E R) (yes : GhFixedGoal (M:=M) x f g E R)
    (least : ∀ H, M.MemberSubset H R → GhFixedGoal (M:=M) x f g H R →
      EitherReduces (M:=M) w R E H)

include real dc th finite idx xr er least in
theorem gh_least_graph_in_named_root {T : M.Domain}
    (br : M.MemberSubset B R) (seed : Seed (M:=M) B R T)
    (root : GhNamedOriginalRoot Z R θ T x decode) : La_d T E := by
  obtain ⟨H,hr,ht,hit⟩ :=
    (gh_named_original_root_iff_alternative_graph Z real dc th br seed xr idx decode decode_closed).mp root
  obtain ⟨V,v⟩ := seed_exists Z H R
  exact gh_real_seed_monotone_param Z seed ht v
    (gh_real_set_in_seed_of_signed Z real finite v er
      ((gh_signed_iff_either_reduces Z real finite er).mpr (least H hr hit)))

include real dc th finite mn idx xr er yes least in
theorem gh_least_graph_iff_seed_od {T : M.Domain}
    (br : M.MemberSubset B R) (seed : Seed (M:=M) B R T) :
    La_d T E ↔ ∃ y : (relativeModel Z T).Domain, y.val = x ∧ Od_d (M:=relativeModel Z T) y := by
  constructor
  · intro named
    exact gh_point_od_in_seed_of_named_graph Z real dc br seed xr idx finite mn
      er named decode decode_closed yes
  rintro ⟨y,eq,od⟩
  exact gh_least_graph_in_named_root Z real dc th finite idx xr er least br seed
    (gh_named_original_root_of_seed_point Z real dc th br seed xr idx decode decode_closed
      ⟨y,eq,gh_decode_at_od (la_model_zf_l T Z seed.transitive) od⟩)

include real dc th finite idx xr er least in
theorem gh_least_graph_in_original_seed (orig : GhOriginalSeed (M:=M) R x A S Y) :
    La_d S E := by
  have root := gh_original_seed_native Z real orig
  obtain ⟨ar,seed,tr,ready,_⟩ := orig
  exact gh_least_graph_in_named_root Z real dc th finite idx xr er least ar seed
    ((gh_named_root_iff_named_generator Z real th seed xr decode decode_closed).mpr
      ⟨A,S,Y,seed.contains_left Z,ar,seed,tr,ready,root⟩)

include real ad dc th finite idx xr er least in
theorem gh_least_graph_of_outside {T : M.Domain}
    (orig : GhOriginalSeed (M:=M) R x A S Y) (seed : Seed (M:=M) B R T)
    (hr : M.MemberSubset H R) (ht : La_d T H) (out : ¬ M.mem H Y) :
    La_d T E := by
  obtain ⟨V,v⟩ := seed_exists Z H R
  have lower := (gh_original_below_omitted Z real ad orig hr out).1
  have av := gh_real_set_in_seed_of_signed Z real finite v orig.1
    ((gh_signed_iff_either_reduces Z real finite orig.1).mpr (.inl lower))
  have at' := gh_real_seed_monotone_param Z seed ht v av
  exact gh_real_seed_monotone_param Z seed at' orig.2.1
    (gh_least_graph_in_original_seed Z real dc th finite idx xr er least orig)

include real ad dc th finite idx xr er least in
theorem gh_least_original_same_models {T V : M.Domain}
    (orig : GhOriginalSeed (M:=M) R x A S Y)
    (dr : M.MemberSubset D R) (out : ¬ M.mem D Y) (red : Reduces (M:=M) w R D E)
    (t : Seed (M:=M) E R T) (v : Seed (M:=M) D R V) :
    ∀ z, (La_d S z ↔ La_d T z) ∧ (La_d T z ↔ La_d V z) := by
  have es := gh_least_graph_in_original_seed Z real dc th finite idx xr er least orig
  have ev := gh_least_graph_of_outside Z real ad dc th finite idx xr er least orig v dr
    (v.contains_left Z) out
  have dt := gh_real_set_in_seed_of_signed Z real finite t dr
    ((gh_signed_iff_either_reduces Z real finite dr).mpr (.inl red))
  have ad' := (gh_original_below_omitted Z real ad orig dr out).1
  have av := gh_real_set_in_seed_of_signed Z real finite v orig.1
    ((gh_signed_iff_either_reduces Z real finite orig.1).mpr (.inl ad'))
  intro z
  exact ⟨⟨fun h => gh_real_seed_monotone_param Z t dt v (gh_real_seed_monotone_param Z v av orig.2.1 h),
    gh_real_seed_monotone_param Z orig.2.1 es t⟩,
    gh_real_seed_monotone_param Z v ev t,gh_real_seed_monotone_param Z t dt v⟩

#print axioms gh_least_graph_in_named_root
#print axioms gh_least_graph_iff_seed_od
#print axioms gh_least_graph_in_original_seed
#print axioms gh_least_graph_of_outside
#print axioms gh_least_original_same_models
end UltimateL.Intro.RankMarker
