import UltimateL
import UltimateL_CofinalSteel
import UltimateL_RQRealProjection
import UltimateL_RQProjectionPull
import UltimateL_RQRunCodes
import UltimateL_RQMarkedSystem
import UltimateL_RQTreeRetraction
import UltimateL_RQClosedRestriction
import UltimateL_WoodinMeasured
import UltimateL_InternalRows
import UltimateL_InternalPredicates
import UltimateL_InternalTruthLift
import UltimateL_WoodinPreservation
import UltimateL_WeakTowerSteel
import UltimateL_MatchedProjection
import UltimateL_WeakGammaMatch
import UltimateL_RealSideInference
import UltimateL_VisibleCollapse
import UltimateL_StageForcing
import UltimateL_StageChain
import UltimateL_TailCoordinate
import UltimateL_TailSurjection
import UltimateL_TailAbsorption
import UltimateL_CutExtension
import UltimateL_TailWindow
import UltimateL_RealizeAbsorption
import UltimateL_LevyLocalCapture
import UltimateL_MatchingUB
import UltimateL_Woodin49
import UltimateL_OriginalFinalInference
import UltimateL_OriginalTowerSealing
import UltimateL_SteelAssembly
import UltimateL_SteelCofinal
import UltimateL_SteelCriterion
import UltimateL_SteelRQAdapter
import UltimateL_SteelRQProjection
import UltimateL_SteelOrbitAlgebra
import UltimateL_SteelGroundSound
import UltimateL_TdGroundSound
import UltimateL_WoodinBridge
import UltimateL_SteelOrbitRecursion
import UltimateL_SteelInternalOrbit
import UltimateL_SteelOrbitPool
import UltimateL_SteelLabelTower
import UltimateL_SteelExtRep
import UltimateL_SteelCofinalHelpers
import UltimateL_SteelHomogeneousBridge
import UltimateL_SteelWFBridge
import UltimateL_WoodinCodedHelpers
import UltimateL_WoodinDescentEndToEnd
import UltimateL_DownstreamMaster

/-! Print the open assumptions as well as the kernel dependencies.
A clean axiom report does not supply an argument of a theorem. -/
open YesMetaZFC.SetTheory
open Definitional.Project
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker

#check (countableTowerSteel : CountableTowerSteel)
#check (towerSteelTests : TowerSteelTests)
open Lean in
run_cmd do
  for n in [``small_woodin, ``Measure.woodin_weak_homogeneous,
      ``Measure.woodin_rank_trees, ``countableTowerSteel, ``theorem34_both_sc] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

#check @Measure.treeBaire_of_closed_projections
#check @Measure.mapped_digits
#check @Measure.pair_real_image
#check @Measure.pull_real_projection
#check @Measure.pull_countable_subset
#check @Measure.pull_closed_projection
#check @Measure.Word.record_tower
#check @Measure.Word.run_prefix_unique
#check @Measure.Word.run_graph
#check @Measure.Word.run_projection
#check @Measure.Word.run_closed
#check @Measure.Word.weak_of_pool
#check @Measure.Word.marked_threads_iff
#check @Measure.Word.homogeneous_of_marked_threads
#check @Measure.Word.homogeneous_of_marked_copy
#check @Measure.Word.retract_live
#check @Measure.Word.HomogeneousOnTree.extend
#check @Measure.restrict_measured_tree
#check @Measure.cover_parameters
#check @Measure.generic_source_of_treeBaire
#check @Measure.woodin_measured_pair
#check @Measure.woodin_weak_homogeneous
#check @Measure.woodin_rank_trees
#check @Measure.source_budget
#check @Measure.recover_projection
#check @Measure.steel_member_of_closed_projections
#check @Measure.steel_of_extension_woodins
#check @InternalRows.Clauses.correct
#check @InternalRows.bare_closed
#check @InternalRows.bare_sat
#check @InternalRows.pure_closed
#check @InternalRows.pure_sat
#check @InternalRows.edge_sat
#check @InternalRows.valid_sat
#check @InternalRows.hit_sat
#check @InternalRows.update_sat
#check @InternalRows.Test.closed
#check @InternalRows.check_sat
#check @InternalRows.transfer
#check @InternalRows.make_table
#check @InternalRows.Table.row
#check @InternalRows.Table.clauses
#check @InternalRows.Table.embedding
#check @InternalRows.Table.decode
#check @small_woodin
#check @Measure.extension_woodins
#check @countableTowerSteel
#check @towerSteelTests
#check @wf_countable_steel
#check @wf_steel
#check @theorem34_both_sc

#print axioms Measure.treeBaire_of_closed_projections
#print axioms Measure.mapped_digits
#print axioms Measure.pair_real_image
#print axioms Measure.pull_real_projection
#print axioms Measure.pull_countable_subset
#print axioms Measure.pull_closed_projection
#print axioms Measure.Word.record_tower
#print axioms Measure.Word.run_prefix_unique
#print axioms Measure.Word.run_graph
#print axioms Measure.Word.run_projection
#print axioms Measure.Word.run_closed
#print axioms Measure.Word.weak_of_pool
#print axioms Measure.Word.marked_threads_iff
#print axioms Measure.Word.homogeneous_of_marked_threads
#print axioms Measure.Word.homogeneous_of_marked_copy
#print axioms Measure.Word.retract_live
#print axioms Measure.Word.HomogeneousOnTree.extend
#print axioms Measure.restrict_measured_tree
#print axioms Measure.cover_parameters
#print axioms Measure.generic_source_of_treeBaire
#print axioms Measure.woodin_measured_pair
#print axioms Measure.woodin_weak_homogeneous
#print axioms Measure.woodin_rank_trees
#print axioms Measure.source_budget
#print axioms Measure.recover_projection
#print axioms Measure.steel_member_of_closed_projections
#print axioms Measure.steel_of_extension_woodins
#print axioms InternalRows.Clauses.correct
#print axioms InternalRows.bare_closed
#print axioms InternalRows.bare_sat
#print axioms InternalRows.pure_closed
#print axioms InternalRows.pure_sat
#print axioms InternalRows.edge_sat
#print axioms InternalRows.valid_sat
#print axioms InternalRows.hit_sat
#print axioms InternalRows.update_sat
#print axioms InternalRows.Test.closed
#print axioms InternalRows.check_sat
#print axioms InternalRows.transfer
#print axioms InternalRows.make_table
#print axioms InternalRows.Table.row
#print axioms InternalRows.Table.clauses
#print axioms InternalRows.Table.embedding
#print axioms InternalRows.Table.decode
#print axioms small_woodin
#print axioms Measure.extension_woodins
#print axioms countableTowerSteel
#print axioms towerSteelTests
#print axioms wf_countable_steel
#print axioms wf_steel
#print axioms theorem34_both_sc

#check Measure.ground_core
#check Measure.restriction
#check Measure.old_trace
#check Measure.OldTrace.maximal
#check Measure.OldTrace.complete
#check Measure.old_function
#check Measure.descent_up
#check Measure.descent_down
#check Measure.trace_list
#check Measure.trace_projects
#check Measure.lift_list
#check Measure.branch_iff
#check Measure.recover_system
#check Measure.recover_all
#check Measure.steel_of_homogeneity
#check Measure.enough
#check Measure.steel_of_systems
#check Measure.sound_iff_treeBaire
#check Measure.sound_of_treeBaire
#check Measure.GroundTreeBaire
#check Measure.groundSound_iff_groundTreeBaire
#check Measure.RQNodeData.exists_base_hit
#check Measure.RQNodeData.measured_tree
#check Measure.sound_of_countable_base_hit
#check Measure.groundSound
#check Measure.chosenMeasure_edge
#check Measure.CompleteOn.toEdComplete
#check Measure.RQNodeData.pushforward_complete
#check Measure.RQOrbitPoolData
#check Measure.RQOrbitPoolData.toCompletePool
#check Measure.RQOrbitPoolData.toBadCandidateLabels
#check YesMetaZFC.SetTheory.LargeCardinal.rq_pool_quotients_l
#check YesMetaZFC.SetTheory.LargeCardinal.rq_bad_candidate_labels_l
#check YesMetaZFC.SetTheory.LargeCardinal.rq_complement_tree_l
#check Measure.Represents.toRQNodeData
#check Measure.RQNodeData.measure_code
#check Measure.RQNodeData.badBranch_iff_descent
#check Measure.RQNodeData.mem_iff_no_descent
#check Measure.RQNodeData.descent_of_not_mem
#check Measure.RQNodeData.chain_data
#check Measure.Projects.comp
#check Measure.Projects.toEdPush
#check Measure.Projects.toRqProjectAt
#check Measure.Projects.iffRqProjectAt
#check Measure.Projects.iffEdPush
#check Measure.Ed_push_d.toProjects
#check Measure.RQNodeData.projects_iterate

#print Measure.CompleteOn
#print Measure.Coded
#print Measure.Descent
#print Measure.Step
#print Measure.BadBranch
#print Measure.Labels
#print Measure.Represents
#print Measure.Sound
#print Measure.Normalized
#print Measure.GroundSound
#print Measure.ExtensionRepresentation

#print axioms Measure.ground_core
#print axioms Measure.restriction
#print axioms Measure.old_trace
#print axioms Measure.OldTrace.maximal
#print axioms Measure.OldTrace.complete
#print axioms Measure.old_function
#print axioms Measure.descent_up
#print axioms Measure.descent_down
#print axioms Measure.trace_list
#print axioms Measure.trace_projects
#print axioms Measure.lift_list
#print axioms Measure.branch_iff
#print axioms Measure.recover_system
#print axioms Measure.recover_all
#print axioms Measure.Projects.toEdPush
#print axioms Measure.Projects.toRqProjectAt
#print axioms Measure.Projects.iffRqProjectAt
#print axioms Measure.Projects.iffEdPush
#print axioms Measure.Ed_push_d.toProjects
#print axioms Measure.RQNodeData.projects_iterate
#print axioms Measure.steel_of_homogeneity
#print axioms Measure.enough
#print axioms Measure.steel_of_systems
#print axioms Measure.sound_iff_treeBaire
#print axioms Measure.sound_of_treeBaire
#print axioms Measure.groundSound_iff_groundTreeBaire
#print axioms Measure.BaseHit.choose_witnesses
#print axioms Measure.BaseHit.tree_exists
#print axioms Measure.BaseHit.real_fiber
#print axioms Measure.BaseHit.complete_reals
#print axioms Measure.BaseHit.simultaneous
#print axioms Measure.BaseHit.allowed_snoc
#print axioms Measure.BaseHit.last_comparison
#print axioms Measure.BaseHit.large_levels
#print axioms Measure.BaseHit.base_preimage
#print axioms Measure.BaseHit.projection_sound
#print axioms Measure.RQNodeData.exists_base_hit
#print axioms Measure.InternalRealTower.buildTdTower_from_orbit
#print axioms Measure.RQNodeData.measured_tree
#print axioms Measure.treeBaire_of_measured_presentations
#print axioms Measure.sound_of_countable_base_hit
#print axioms Measure.groundSound

-- Ground recovery, finite powers and the shared countable Steel premise.
#check @Measure.grounded_sound_iff_measurable_homogeneity
#check @countableTowerSteel_of_tree_homogeneity
#check @GroundedMatchInputs.countableTowerSteel
#check @GroundedMatchInputs.cor38_and_cor39_of_woodin
#print axioms Measure.Word.lift_exists
#print axioms Measure.Word.LiftRow.unique
#print axioms Measure.Word.LiftRow.image
#print axioms Measure.Word.prefix_edge
#print axioms Measure.Word.projects
#print axioms Measure.Word.restrict_table
#print axioms Measure.Word.extend_table
#print axioms Measure.Word.restrict_drop
#print axioms Measure.Word.extend_drop
#print axioms Measure.Word.label_inj
#print axioms Measure.Word.thread_iff_no_bad
#print axioms Measure.Word.lift_graph
#print axioms Measure.Word.Homogeneous.represents
#print axioms Measure.Word.diagonal
#print axioms Measure.Word.of_represents
#print axioms Measure.ground_generated_of_complete
#print axioms Measure.checked_support_of_represents
#print axioms Measure.grounded_of_represents
#print axioms Measure.cofinalGrounded_of_represents
#print axioms Measure.represents_of_cofinalGrounded
#print axioms Measure.cofinalGrounded_iff_represents
#print axioms Measure.represents_iff_word_homogeneous
#print axioms Measure.extension_sound_of_countable
#print axioms Measure.grounded_sound_iff_tree_homogeneity
#print axioms Measure.cofinal_normal_lifts
#print axioms Measure.grounded_sound_iff_measurable_homogeneity
#print axioms steel_inclusion_of_cofinal
#print axioms countableTowerSteel_of_tree_homogeneity
#print axioms GroundedMatchInputs.countableTowerSteel
#print axioms GroundedMatchInputs.cor38_and_cor39_of_woodin

#print axioms Measure.Represents.toRQNodeData
#print axioms Measure.CompleteOn.toEdComplete
#print axioms Measure.RQNodeData.pushforward_complete
#print axioms Measure.RQOrbitPoolData.toCompletePool
#print axioms Measure.RQOrbitPoolData.toBadCandidateLabels
#print axioms Measure.RQNodeData.badBranch_iff_descent
#print axioms Measure.RQNodeData.mem_iff_no_descent
#print axioms Measure.RQNodeData.chain_data
#print axioms Measure.Projects.comp

#check theorem34_full_wf
#check Reduction.ub_preimage
#check Reduction.map_down
#check image_closed_preimage
#check countable_wadge
#check countable_steel_of_cofinal
#check steel_of_ground_cofinal
#check coded_set_down
#check level_down
#check od_of_level
#check capture_from_coded_level
#check pointwise_of_coded_descent

#check CountableTowerTreeSelection
#check countable_steel_of_selection
#check steel_of_selection
#check countable_steel_of_range
#check full_steel_iff_tree
#check full_steel
#check woodin_iff_no_obstruction
#check gap_witness
#check pointwise_iff_derives

#print axioms theorem34_full_wf
#print axioms Reduction.ub_preimage
#print axioms Reduction.map_down
#print axioms image_closed_preimage
#print axioms countable_wadge
#print axioms countable_steel_of_cofinal
#print axioms steel_of_ground_cofinal
#print axioms coded_set_down
#print axioms level_down
#print axioms od_of_level
#print axioms capture_from_coded_level
#print axioms pointwise_of_coded_descent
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
example (r : Measure.ExtensionRepresentation.{u}) : WFSteel.{u} :=
  Measure.steel_of_systems Measure.groundSound r
example (sel : CountableTowerTreeSelection.{u}) : WFSteel.{u} := steel_of_selection sel
example (h : ¬ Obstruction) : Derives ultimateZFC pointwiseSentence :=
  pointwise_iff_derives.mp (woodin_iff_no_obstruction.mpr h)
example (h : GroundCofinal.{u}) : WFSteel.{u} := steel_of_ground_cofinal h
example (h : CodedDescent) : Derives ultimateZFC pointwiseSentence :=
  pointwise_of_coded_descent h

-- Inspect the sufficient conditions themselves, including the level OD test.
#print GroundCofinal
#print CodedDescent
#print CodedWitness
#print LevelODAt
example (tests : TraceTests.{0}) (descent : CodedDescent) :
    Derives ultimateZFC (negative supercompactSentence) :=
  cor38_of_pointwise tests.inputs
    (pointwise_iff_derives.mpr (pointwise_of_coded_descent descent))

#check @UltimateL.Sealing.Measure.Projects.toEdPush
#check @UltimateL.Sealing.Measure.Projects.toRqProjectAt
#check @UltimateL.Sealing.Measure.RQNodeData.projects_iterate


#check Measure.OrbitAlgebra.orbitMap_prefix
#check Measure.OrbitAlgebra.orbitMeasure_prefix
#check Measure.OrbitAlgebra.orbitMeasure_coherent
#check Measure.RQNodeData.chain_step_ed_pushforward
#check Measure.RQNodeData.chain_iterated_ed_pushforward

#print axioms Measure.OrbitAlgebra.orbitMap_prefix
#print axioms Measure.OrbitAlgebra.orbitMeasure_prefix
#print axioms Measure.OrbitAlgebra.orbitMeasure_coherent
#print axioms Measure.RQNodeData.chain_step_ed_pushforward
#print axioms Measure.RQNodeData.chain_iterated_ed_pushforward

-- v7 additions (source-level, compile via `lake --wfail build ExternalProofs && lake env lean -DwarningAsError=true CheckExternal.lean`)
#check Measure.orbitIter_exists
#check Measure.orbitIter_comm
#check Measure.internal_orbit_family_exists
#check Measure.internal_orbit_prefix_eq
#check Measure.internal_orbit_measure_prefix_ed_push
#check Measure.internal_orbit_measure_prefix_rq_project
#check Measure.BoundedOrbitFamily.toRQOrbitPoolData
#check Measure.pool_small_of_surjection
#check Measure.rq_bad_candidate_cardinality_setup
#check Measure.exists_rq_kappa_budget
#check Measure.InternalLabelMaps.buildRealTower
#check Measure.InternalRealTower.step_succ
#check Measure.InternalRealTower.tower_projects
#check Measure.InternalRealTower.tower_ed_pushforward
#check Measure.completeOn_pushforward
#check Measure.projects_of_intertwine
#check Measure.tagged_layer_support_exists
#check Measure.labels_exists_of_isOmega
#check Measure.labels_exists_in_tower
#check Reduction.map_id_of_baire
#check Reduction.reduces_trans
#check ub_compl
#check ground_compl
#check ground_cofinal_of_either
#check Measure.not_descent_of_commonBranch
#check Measure.not_badBranch_of_commonBranch
#check rangePairs_of_dominates
#check countable_steel_of_selection_on
#check WFComparison.ofSteel
#check theorem37_wf_of_steel
#check TraceTests.toWFComparison
#check cor38_of_traceTests
#check cor39_of_traceTests
#check trim_surjection_to_subset
#check surjection_to_rank_height
#check coded_level_down_of_transitive
#check capture_from_coded_transitive_level
#check levelODAt_of_definable_ordinal
#check levelODAt_of_ja_ordinal
#check codedWitness_of_level_surjection
#check no_obstruction_of_coded_descent
#check woodinPointwise_of_coded_descent
#check pointwise_of_coded_descent_factored
#check gap_not_constructible
#check cor38_of_coded_descent
#check cor39_of_coded_descent

#print axioms Measure.orbitIter_exists
#print axioms Measure.orbitIter_comm
#print axioms Measure.internal_orbit_family_exists
#print axioms Measure.internal_orbit_measure_prefix_ed_push
#print axioms Measure.internal_orbit_measure_prefix_rq_project
#print axioms Measure.pool_small_of_surjection
#print axioms Measure.rq_bad_candidate_cardinality_setup
#print axioms Measure.exists_rq_kappa_budget
#print axioms Measure.InternalLabelMaps.buildRealTower
#print axioms Measure.InternalRealTower.tower_ed_pushforward
#print axioms Measure.completeOn_pushforward
#print axioms Measure.tagged_layer_support_exists
#print axioms Measure.labels_exists_of_isOmega
#print axioms ub_compl
#print axioms ground_cofinal_of_either
#print axioms Measure.not_badBranch_of_commonBranch
#print axioms countable_steel_of_selection_on
#print axioms theorem37_wf_of_steel
#print axioms cor38_of_traceTests
#print axioms cor39_of_traceTests
#print axioms coded_level_down_of_transitive
#print axioms codedWitness_of_level_surjection
#print axioms no_obstruction_of_coded_descent
#print axioms cor38_of_coded_descent
#print axioms cor39_of_coded_descent

-- Original forcing result and the one remaining comparison for the mixed theorem.
#check @UltimateL.TowerCopy.theorem_2_1
#check @theorem34_full_sc
#check @theorem34_sc_of_countable_steel
#print axioms UltimateL.TowerCopy.theorem_2_1
#print axioms theorem34_full_sc
#print axioms theorem34_sc_of_countable_steel

-- Author-side final deductions, conditional on the grounded comparison and citations.
#check @GroundedMatchInputs.theorem37
#check @GroundedMatchInputs.cor38_and_cor39
#print axioms GroundedMatchInputs.cor38_and_cor39

-- Exact comparison with the same collapse, including the residual hypotheses.
open Lean in
run_cmd do
  for n in [``Measure.generic_woodins,
      ``Measure.projection_image,
      ``Measure.branch_image,
      ``Measure.transfer_checked_subset,
      ``Measure.transfer_closed_projection,
      ``Measure.transfer_weak_at,
      ``Measure.transfer_weak_ub,
      ``Measure.weak_gamma_agreement,
      ``RealCollapseSide.collections,
      ``RealCollapseSide.matching,
      ``FullMap.ext_of_ordinals,
      ``match_iff_realSide,
      ``match_iff_alignedCuts,
      ``sameUB_iff_sharedCuts,
      ``alignedCuts_iff_sharedCuts,
      ``matchingUB_iff_sharedCuts,
      ``FilterComparison.traceTests,
      ``FilterComparison.theorem37,
      ``FilterComparison.cor38_and_cor39,
      ``Levy.Visible.seen,
      ``Levy.visible_start,
      ``Levy.Visible.extend_to,
      ``Levy.Visible.higher,
      ``Levy.visible_collapse,
      ``Levy.Visible.contains_iff_named,
      ``Levy.LocalCapture.mutual_reads,
      ``Levy.LocalCapture.sameUB] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

#check @Measure.generic_woodins
#check @Measure.projection_image
#check @Measure.branch_image
#check @Measure.transfer_checked_subset
#check @Measure.transfer_closed_projection
#check @Measure.transfer_weak_at
#check @Measure.transfer_weak_ub
#check @Measure.weak_gamma_agreement
#check @RealCollapseSide.collections
#check @RealCollapseSide.matching
#check @FullMap.ext_of_ordinals
#check @match_iff_realSide
#check @match_iff_alignedCuts
#check @sameUB_iff_sharedCuts
#check @alignedCuts_iff_sharedCuts
#check @matchingUB_iff_sharedCuts
#check @FilterComparison.traceTests
#check @FilterComparison.theorem37
#check @FilterComparison.cor38_and_cor39
#check @Levy.Visible.seen
#check @Levy.visible_start
#check @Levy.Visible.extend_to
#check @Levy.Visible.higher
#check @Levy.visible_collapse
#check @Levy.Visible.contains_iff_named
#check @Levy.LocalCapture.mutual_reads
#check @Levy.LocalCapture.sameUB

#print axioms Measure.generic_woodins
#print axioms Measure.projection_image
#print axioms Measure.branch_image
#print axioms Measure.transfer_checked_subset
#print axioms Measure.transfer_closed_projection
#print axioms Measure.transfer_weak_at
#print axioms Measure.transfer_weak_ub
#print axioms Measure.weak_gamma_agreement
#print axioms RealCollapseSide.collections
#print axioms RealCollapseSide.matching
#print axioms FullMap.ext_of_ordinals
#print axioms match_iff_realSide
#print axioms match_iff_alignedCuts
#print axioms sameUB_iff_sharedCuts
#print axioms alignedCuts_iff_sharedCuts
#print axioms matchingUB_iff_sharedCuts
#print axioms FilterComparison.traceTests
#print axioms FilterComparison.theorem37
#print axioms FilterComparison.cor38_and_cor39
#print axioms Levy.Visible.seen
#print axioms Levy.visible_start
#print axioms Levy.Visible.extend_to
#print axioms Levy.Visible.higher
#print axioms Levy.visible_collapse
#print axioms Levy.Visible.contains_iff_named
#print axioms Levy.LocalCapture.mutual_reads
#print axioms Levy.LocalCapture.sameUB

-- Original types, including the arbitrary-ground interface and the exact
-- hypotheses left in the two cited Woodin results.
#check (Levy.localCapture : ∀ (c : Context) (w : Window c)
  (a : CountablePresentation c.C w.order w.generic), Levy.LocalCapture c w a)
#check (filterComparison : FilterComparison)
#check (matchingUB : MatchingUB)
#check (wfMatching : WFMatching)
#check (towerAndMatching : PovedaWeakSealingCitation.TowerAndMatching)
#check @countable_matching
#check @traceTests_of_woodin49
#check @theorem37_of_woodin49
#check @cor38_and_cor39_of_woodin

open Lean in
run_cmd do
  for n in [``Levy.Visible.code,
      ``Levy.Code.read,
      ``Levy.Code.prolong,
      ``Levy.stage_table,
      ``Levy.decode,
      ``Levy.encode,
      ``Levy.Code.visible,
      ``Levy.stage_forcing,
      ``Levy.diagonal_stages,
      ``Levy.Selected.union,
      ``Levy.selected_generic,
      ``Levy.aligned_visible_collapse,
      ``Levy.LocalCapture.alignedCuts,
      ``Levy.tail_size,
      ``Levy.fresh_slot,
      ``Levy.fill_slot,
      ``Levy.cell_bound,
      ``Levy.tail_dense,
      ``Levy.cell_image,
      ``Levy.cell_pull,
      ``Levy.coordinate_hits,
      ``Levy.coordinate_surjection,
      ``Levy.collapse_at_condition,
      ``Levy.push_cone,
      ``Levy.tail_map,
      ``Levy.absorb_quotient,
      ``Levy.tower_trace,
      ``Levy.cut_generic,
      ``Levy.cut_extension,
      ``Levy.stage_small,
      ``Levy.high_coordinate,
      ``Levy.visible_cut,
      ``Levy.realize_stage,
      ``Levy.coordinate_map,
      ``Levy.localCapture,
      ``filterComparison,
      ``matchingUB,
      ``wfMatching,
      ``countable_matching,
      ``towerAndMatching,
      ``traceTests_of_woodin49,
      ``theorem37_of_woodin49,
      ``cor38_and_cor39_of_woodin] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

#print axioms Levy.Visible.code
#print axioms Levy.Code.read
#print axioms Levy.Code.prolong
#print axioms Levy.stage_table
#print axioms Levy.decode
#print axioms Levy.encode
#print axioms Levy.Code.visible
#print axioms Levy.stage_forcing
#print axioms Levy.diagonal_stages
#print axioms Levy.Selected.union
#print axioms Levy.selected_generic
#print axioms Levy.aligned_visible_collapse
#print axioms Levy.LocalCapture.alignedCuts
#print axioms Levy.tail_size
#print axioms Levy.fresh_slot
#print axioms Levy.fill_slot
#print axioms Levy.cell_bound
#print axioms Levy.tail_dense
#print axioms Levy.cell_image
#print axioms Levy.cell_pull
#print axioms Levy.coordinate_hits
#print axioms Levy.coordinate_surjection
#print axioms Levy.collapse_at_condition
#print axioms Levy.push_cone
#print axioms Levy.tail_map
#print axioms Levy.absorb_quotient
#print axioms Levy.tower_trace
#print axioms Levy.cut_generic
#print axioms Levy.cut_extension
#print axioms Levy.stage_small
#print axioms Levy.high_coordinate
#print axioms Levy.visible_cut
#print axioms Levy.realize_stage
#print axioms Levy.coordinate_map
#print axioms Levy.localCapture
#print axioms filterComparison
#print axioms matchingUB
#print axioms wfMatching
#print axioms countable_matching
#print axioms towerAndMatching
#print axioms traceTests_of_woodin49
#print axioms theorem37_of_woodin49
#print axioms cor38_and_cor39_of_woodin

/- Audit the original object-level conclusions and their proofs. -/
#check (WeakCollapse.woodin49 : Derives ZFC WeakCollapse.weakSentence)
#check (WeakCollapse.poveda37_derivation : Derives (withWoodins supercompactSentence) traceSentence)
#check @WeakCollapse.poveda37
#check (WeakCollapse.comparison_derivation : Derives ZFC WeakCollapse.comparisonSentence)
#check (WeakCollapse.local_comparison_derivation : Derives ZFC WeakCollapse.localComparison)
#check @WeakCollapse.selected_club_read
#check @WeakCollapse.derives_iff_local

open Lean in
run_cmd do
  for n in [``Levy.diagonal_stages_from,
      ``Levy.aligned_visible_collapse_from,
      ``WeakCollapse.visible_through,
      ``WeakCollapse.tower_trace_iff,
      ``WeakCollapse.collapse_through_iff,
      ``WeakCollapse.sentence_of_cones,
      ``WeakCollapse.trace_collapse_iff,
      ``WeakCollapse.test_ground_iff,
      ``WeakCollapse.derives_iff_ground,
      ``WeakCollapse.ground_read,
      ``WeakCollapse.ground_equivalence,
      ``WeakCollapse.comparison_derivation,
      ``WeakCollapse.derives_iff_trace,
      ``WeakCollapse.first_exists,
      ``WeakCollapse.first_unique,
      ``WeakCollapse.selected_exists,
      ``WeakCollapse.selected_unique,
      ``WeakCollapse.selected_sub,
      ``WeakCollapse.selected_subset,
      ``WeakCollapse.trace_iff_single,
      ``WeakCollapse.real_space_small,
      ``WeakCollapse.trace_iff_small,
      ``WeakCollapse.derives_iff_small,
      ``WeakCollapse.pick_closed,
      ``WeakCollapse.marked_closed,
      ``WeakCollapse.marked_elementary,
      ``WeakCollapse.marked_read,
      ``WeakCollapse.marked_inputs,
      ``WeakCollapse.marked_of_selected,
      ``WeakCollapse.selected_of_marked,
      ``WeakCollapse.marked_unique,
      ``WeakCollapse.common_class,
      ``WeakCollapse.marked_transfer,
      ``WeakCollapse.tower_marked,
      ``WeakCollapse.matched_marked,
      ``WeakCollapse.lift_checked_projection,
      ``WeakCollapse.tower_interpretation,
      ``WeakCollapse.parameter_trees,
      ``WeakCollapse.checked_tree_absolute,
      ``WeakCollapse.matched_parameter,
      ``WeakCollapse.matched_selection,
      ``WeakCollapse.query_closed,
      ``WeakCollapse.query_sat,
      ``WeakCollapse.query_iff,
      ``WeakCollapse.matched_query,
      ``WeakCollapse.signed_closed,
      ``WeakCollapse.forcing_decision,
      ``WeakCollapse.decisions_on_chain,
      ``WeakCollapse.visible_decision,
      ``WeakCollapse.accepted_seed,
      ``WeakCollapse.visible_trace,
      ``WeakCollapse.seed_generic,
      ``WeakCollapse.table_name,
      ``WeakCollapse.omega_pairs,
      ``WeakCollapse.seed_entries,
      ``WeakCollapse.seed_value,
      ``WeakCollapse.seed_correct,
      ``WeakCollapse.wrong_nonstationary,
      ``WeakCollapse.club_decision,
      ``WeakCollapse.TableName.enlarge,
      ``WeakCollapse.decide_below,
      ``WeakCollapse.bounded_above,
      ``WeakCollapse.small_support,
      ``WeakCollapse.marked_club_read,
      ``WeakCollapse.selected_club_read,
      ``WeakCollapse.pieces_exist,
      ``WeakCollapse.patched_open,
      ``WeakCollapse.patched_sequence,
      ``WeakCollapse.Pieces.certificate,
      ``WeakCollapse.local_certificate,
      ``WeakCollapse.local_read,
      ``WeakCollapse.read_code,
      ``WeakCollapse.code_read,
      ``WeakCollapse.local_iff_rank,
      ``WeakCollapse.instance_of_weak,
      ``WeakCollapse.trace_of_local,
      ``WeakCollapse.local_equivalence,
      ``WeakCollapse.local_comparison_derivation,
      ``WeakCollapse.derives_iff_local,
      ``WeakCollapse.club_local,
      ``WeakCollapse.trace_in_context,
      ``WeakCollapse.woodin49,
      ``WeakCollapse.local_derivation,
      ``WeakCollapse.trace_tests,
      ``WeakCollapse.poveda37,
      ``WeakCollapse.poveda37_derivation,
      ``WeakCollapse.restrict_open,
      ``WeakCollapse.lift_residual,
      ``WeakCollapse.read_fragment,
      ``WeakCollapse.path_read,
      ``WeakCollapse.later_index,
      ``WeakCollapse.increasing_chain,
      ``WeakCollapse.CollapsePath.monoSets,
      ``WeakCollapse.CollapsePath.monoConditions,
      ``WeakCollapse.closed_union,
      ``WeakCollapse.serve_finite,
      ``WeakCollapse.close_finite,
      ``WeakCollapse.digits_exist,
      ``WeakCollapse.digits_agree,
      ``WeakCollapse.finite_join,
      ``WeakCollapse.finite_add,
      ``WeakCollapse.run_round,
      ``WeakCollapse.Position.unique,
      ``WeakCollapse.board_exists,
      ``WeakCollapse.common_front,
      ``WeakCollapse.extend_labels,
      ``WeakCollapse.not_self,
      ``WeakCollapse.open_map,
      ``WeakCollapse.levy_map,
      ``WeakCollapse.open_coordinate,
      ``WeakCollapse.labels_exist,
      ``WeakCollapse.path_exists] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

#print axioms Levy.diagonal_stages_from
#print axioms Levy.aligned_visible_collapse_from
#print axioms WeakCollapse.visible_through
#print axioms WeakCollapse.tower_trace_iff
#print axioms WeakCollapse.collapse_through_iff
#print axioms WeakCollapse.sentence_of_cones
#print axioms WeakCollapse.trace_collapse_iff
#print axioms WeakCollapse.test_ground_iff
#print axioms WeakCollapse.derives_iff_ground
#print axioms WeakCollapse.ground_read
#print axioms WeakCollapse.ground_equivalence
#print axioms WeakCollapse.comparison_derivation
#print axioms WeakCollapse.derives_iff_trace
#print axioms WeakCollapse.first_exists
#print axioms WeakCollapse.first_unique
#print axioms WeakCollapse.selected_exists
#print axioms WeakCollapse.selected_unique
#print axioms WeakCollapse.selected_sub
#print axioms WeakCollapse.selected_subset
#print axioms WeakCollapse.trace_iff_single
#print axioms WeakCollapse.real_space_small
#print axioms WeakCollapse.trace_iff_small
#print axioms WeakCollapse.derives_iff_small
#print axioms WeakCollapse.pick_closed
#print axioms WeakCollapse.marked_closed
#print axioms WeakCollapse.marked_elementary
#print axioms WeakCollapse.marked_read
#print axioms WeakCollapse.marked_inputs
#print axioms WeakCollapse.marked_of_selected
#print axioms WeakCollapse.selected_of_marked
#print axioms WeakCollapse.marked_unique
#print axioms WeakCollapse.common_class
#print axioms WeakCollapse.marked_transfer
#print axioms WeakCollapse.tower_marked
#print axioms WeakCollapse.matched_marked
#print axioms WeakCollapse.lift_checked_projection
#print axioms WeakCollapse.tower_interpretation
#print axioms WeakCollapse.parameter_trees
#print axioms WeakCollapse.checked_tree_absolute
#print axioms WeakCollapse.matched_parameter
#print axioms WeakCollapse.matched_selection
#print axioms WeakCollapse.query_closed
#print axioms WeakCollapse.query_sat
#print axioms WeakCollapse.query_iff
#print axioms WeakCollapse.matched_query
#print axioms WeakCollapse.signed_closed
#print axioms WeakCollapse.forcing_decision
#print axioms WeakCollapse.decisions_on_chain
#print axioms WeakCollapse.visible_decision
#print axioms WeakCollapse.accepted_seed
#print axioms WeakCollapse.visible_trace
#print axioms WeakCollapse.seed_generic
#print axioms WeakCollapse.table_name
#print axioms WeakCollapse.omega_pairs
#print axioms WeakCollapse.seed_entries
#print axioms WeakCollapse.seed_value
#print axioms WeakCollapse.seed_correct
#print axioms WeakCollapse.wrong_nonstationary
#print axioms WeakCollapse.club_decision
#print axioms WeakCollapse.TableName.enlarge
#print axioms WeakCollapse.decide_below
#print axioms WeakCollapse.bounded_above
#print axioms WeakCollapse.small_support
#print axioms WeakCollapse.marked_club_read
#print axioms WeakCollapse.selected_club_read
#print axioms WeakCollapse.pieces_exist
#print axioms WeakCollapse.patched_open
#print axioms WeakCollapse.patched_sequence
#print axioms WeakCollapse.Pieces.certificate
#print axioms WeakCollapse.local_certificate
#print axioms WeakCollapse.local_read
#print axioms WeakCollapse.read_code
#print axioms WeakCollapse.code_read
#print axioms WeakCollapse.local_iff_rank
#print axioms WeakCollapse.instance_of_weak
#print axioms WeakCollapse.trace_of_local
#print axioms WeakCollapse.local_equivalence
#print axioms WeakCollapse.local_comparison_derivation
#print axioms WeakCollapse.derives_iff_local
#print axioms WeakCollapse.club_local
#print axioms WeakCollapse.trace_in_context
#print axioms WeakCollapse.woodin49
#print axioms WeakCollapse.local_derivation
#print axioms WeakCollapse.trace_tests
#print axioms WeakCollapse.poveda37
#print axioms WeakCollapse.poveda37_derivation
#print axioms WeakCollapse.restrict_open
#print axioms WeakCollapse.lift_residual
#print axioms WeakCollapse.read_fragment
#print axioms WeakCollapse.path_read
#print axioms WeakCollapse.later_index
#print axioms WeakCollapse.increasing_chain
#print axioms WeakCollapse.CollapsePath.monoSets
#print axioms WeakCollapse.CollapsePath.monoConditions
#print axioms WeakCollapse.closed_union
#print axioms WeakCollapse.serve_finite
#print axioms WeakCollapse.close_finite
#print axioms WeakCollapse.digits_exist
#print axioms WeakCollapse.digits_agree
#print axioms WeakCollapse.finite_join
#print axioms WeakCollapse.finite_add
#print axioms WeakCollapse.run_round
#print axioms WeakCollapse.Position.unique
#print axioms WeakCollapse.board_exists
#print axioms WeakCollapse.common_front
#print axioms WeakCollapse.extend_labels
#print axioms WeakCollapse.not_self
#print axioms WeakCollapse.open_map
#print axioms WeakCollapse.levy_map
#print axioms WeakCollapse.open_coordinate
#print axioms WeakCollapse.labels_exist
#print axioms WeakCollapse.path_exists

/- Check the inputs as well as all six conclusions: no extension representation
may be required by either constructor. Consistency remains local to §3.9. -/
section
open UltimateL.DownstreamMaster
open InnerModel Internal Descriptive LargeCardinal Stationary

example (gap : CodedDescentAtGap) :
    WFFullSteel.{0} ∧ WFSteel.{0} ∧ WFComparison.{0} ∧ WoodinPointwise ∧
    Derives ultimateZFC (negative supercompactSentence) ∧
    (Consistent conjectureTheory →
      ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ) :=
  MinimalObligations.all_main_results ⟨gap⟩

example (build : UniformCodedBuilder) : MinimalObligations :=
  CodedBuilderObligations.toMinimal ⟨build⟩

open Lean in
run_cmd do
  for n in [``MinimalObligations.all_main_results,
      ``CodedBuilderObligations.all_main_results] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

#print axioms MinimalObligations.all_main_results
#print axioms CodedBuilderObligations.all_main_results
end
