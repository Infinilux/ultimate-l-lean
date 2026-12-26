import UltimateL_WoodinGHUBFixedPresentation

/-! Item 3 of the local AD⁺ argument.
The scale source and rank source are both theorems, including the
original internal row and game tests. The separate fixed-test witness
descent to SCS (item 4) is not asserted here. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

open UltimateL.Intro UltimateL.Sealing.Reduction

/-- The actual scale with individually universally Baire comparison
rows. This does not need the trace hypothesis. -/
theorem gh_ub_scale (count : ∃ g : Nat → M.Domain, Function.Surjective g)
    (pc : Wd_proper_d I) {w R B : M.Domain} (real : Baire_d I w R)
    (sub : M.MemberSubset B R) (ub : UniversalBaire (M:=M) w R B) :
    GhIndividuallyUBScale C w R B := by
  obtain ⟨δ,V,wd,rank,cut⟩ := gh_ub_topology_cut C pc w R
  obtain ⟨_,_,ubcut⟩ := gh_universal_baire_woodin_cutoff Z C real pc
  exact gh_individuallyUBScale_of_fixed_tree C count real wd rank cut ubcut
    (gh_ub_fixed_presentation C pc real sub ub wd rank)

theorem gh_traced_scale_source : GhTracedScaleSource :=
  gh_traced_scale_source_of_fixed gh_ub_fixed_source

theorem gh_traced_infinity_borel_checked :
    GhTraced fun {L} Z R => ∀ B, L.MemberSubset B R → GhLocalInfinityBorel Z R B :=
  gh_traced_infinity_borel gh_traced_scale_source

/-- Discharge both source hypotheses of the pre-existing traced theorem. -/
theorem gh_traced_local_ad_plus_checked : GhTraced fun Z R => GhLocalADPlus Z R :=
  gh_traced_local_ad_plus gh_traced_scale_source gh_traced_rank_source

#print axioms gh_ub_scale
#print axioms gh_traced_scale_source
#print axioms gh_traced_rank_source
#print axioms gh_traced_infinity_borel_checked
#print axioms gh_traced_local_ad_plus_checked
end UltimateL.Intro.RankMarker
