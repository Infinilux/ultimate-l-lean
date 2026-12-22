import UltimateL_WoodinGHTemplateTests

/-! The four-variable instance used by the two signs of a low code.
The input predicate is the actual set of reals accepted by the table. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse
variable {w R θ P I D X F p T A E : M.Domain}
  (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
  (pt : M.mem P θ) (index : Fseq_space_d J w w I)

variable (ox : Od_d X) (cover : GhPoolCover Z R X)
    {q H U L J₀ : M.Domain} {test : M.Domain → M.Domain → Prop}

open InnerModel.Relative
variable {x f g Y : M.Domain}

set_predicate GhAcceptedSet / ghAcceptedSet_m (w R P F Y) in M :=
  ⟪∀ z, z ∈ Y ↔ z ∈ R ∧ GhAccept(w,P,F,z)⟫

include Z in
theorem gh_accepted_sets (w R P : M.Domain) :
    ∃ h : M.Domain → M.Domain, ∀ F, GhAcceptedSet (M := M) w R P F (h F) := by
  have ex F : ∃ Y, GhAcceptedSet (M := M) w R P F Y := by
    obtainₛ Y,read := ⟪z ∈ R | GhAccept(w,P,F,z)⟫
    exact ⟨Y,read⟩
  exact ⟨fun F => Classical.choose (ex F),fun F => Classical.choose_spec (ex F)⟩

include real ad dc th pt index ox cover in
theorem gh_four_tests (fam : GhFamily (M := M) w P I D X)
    (xr : M.mem x R) (fr : M.mem f R) (gr : M.mem g R)
    (odx : Od_d x) (odf : Od_d f) (odg : Od_d g) (φ : Rt_form_m 4) :
    ∃ p T E, GhContinuousMap Z w θ I X p T E ∧ ∀ F, M.mem F X →
      ∀ Y, GhAcceptedSet (M := M) w R P F Y → ∀ z, M.mem z R →
        (GhEvaluates (M := M) w p T F z ↔ Rt_truth_d Y R φ (fun i => [z,x,f,g].get i)) := by
  obtain ⟨Y,read⟩ := gh_accepted_sets Z w R P
  have input : GhComputes Z w θ I X (fun F z => M.mem z (Y F)) := by
    apply gh_compute_congr Z (gh_input_test Z real ad dc th pt index ox cover fam)
    intro F _ z zf
    exact (Iff.trans (show GhAccept (M := M) w P F z ↔ M.mem z R ∧ GhAccept (M := M) w P F z from
      ⟨fun h => ⟨(real.2 z).mpr (fn0_function_l K zf),h⟩,And.right⟩) (read F z).symm)
  obtain ⟨a,b,coords⟩ := gh_coordinates Z real
  obtain ⟨C,t,range,labels⟩ := gh_labels Z real
  let v : M.Domain → Fin 4 → M.Domain := fun z i => [z,x,f,g].get i
  have names : GhVariables (M := M) w v := by
    intro i
    refine Fin.cases (motive := fun i => GhRealName (M := M) w (fun z => v z i))
      (gh_real_id Z real) ?_ i
    intro j
    cases j using Fin.cases with
    | zero => exact gh_real_constant Z real odx (fn0_of_function_l K ((real.2 x).mp xr))
    | succ j =>
      cases j using Fin.cases with
      | zero => exact gh_real_constant Z real odf (fn0_of_function_l K ((real.2 f).mp fr))
      | succ j =>
        cases j using Fin.cases with
        | zero => exact gh_real_constant Z real odg (fn0_of_function_l K ((real.2 g).mp gr))
        | succ j => exact j.elim0
  obtain ⟨p,T,E,tr,law⟩ := gh_template_tests Z real ad dc th index ox cover
    coords range labels input φ v names
  refine ⟨p,T,E,tr,?_⟩
  intro F fx B h z zr
  obtain rfl := Z.1.eq_of_same_members B (Y F) fun u => (h u).trans (read F u).symm
  obtain ⟨A,fa⟩ := gh_operation_value Z tr fx
  exact (gh_evaluates_iff Z tr fa).trans (law F A fa z (fn0_of_function_l K ((real.2 z).mp zr)))

#print axioms gh_accepted_sets
#print axioms gh_four_tests
end UltimateL.Intro.RankMarker
