import UltimateL
import UltimateL_SteelAssembly
import UltimateL_SteelOneTest
import UltimateL_SteelPullback

/-! Print the open assumptions as well as the kernel dependencies.
A clean axiom report does not supply an argument of a theorem. -/
open YesMetaZFC.SetTheory
open Definitional.Project
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker

#check countable_real_cover
#check countable_pullback_subset
#check countable_tree_pair_preimages
#print axioms countable_outer_trees
#print axioms realCover_subset_omega
#print axioms realCover_subset_coded
#print axioms realCover_subset_countable
#print axioms countable_real_cover
#print axioms countable_pullback_subset
#print axioms countable_tree_pair_preimages
#check countable_presentation_unique
#check wfSteel_iff_one_local_test
#print axioms countable_presentation_unique
#print axioms wfSteel_iff_one_local_test
#check CountableTowerTreeSelection
#check countable_steel_of_selection
#check steel_of_selection
#check countable_steel_of_range
#check full_steel_iff_tree
#check full_steel
#check woodin_iff_no_obstruction
#check gap_witness
#check pointwise_iff_derives

#print axioms recover_projection
#print axioms countable_steel_iff_trees
#print axioms full_subset_lift
#print axioms full_steel_iff_tree
#print axioms full_steel
#print axioms force_cover_down
#print axioms localTrees_of_range
#print axioms countable_steel_of_range
#print axioms tower_ordinals
#print axioms countable_steel_of_selection
#print axioms steel_of_selection
#print axioms woodin_iff_no_obstruction
#print axioms od_iff_boundedCode
#print axioms uniform_rank
#print axioms constructible_in_hod
#print axioms capture_constructible
#print axioms gap_witness

universe u
example : WFSteel.{u} ↔ OneLocalTest.{u} := wfSteel_iff_one_local_test
example (sel : CountableTowerTreeSelection.{u}) : WFSteel.{u} := steel_of_selection sel
example (h : ¬ Obstruction) : Derives ultimateZFC pointwiseSentence :=
  pointwise_iff_derives.mp (woodin_iff_no_obstruction.mpr h)
