import UltimateL_WoodinGHSelectionDerivation
import UltimateL_WoodinGHFiniteBasis

/-! Every nonempty real section computed from a fixed OD table
has a HOD real. This only needs an OD input, not a low definition. -/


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

open InnerModel.Relative UltimateL.Intro.Remark44.Bounded Pmax

theorem gh_transform_od (hw : M.IsOmega w) (tr : GhContinuousMap Z w θ I X p T E)
    (of' : Od_d F) (fa : Rd_entry_d F A T) : Od_d A := by
  obtain ⟨_,tf⟩ := tr.1.2.2.1
  let φ : UnarySchema 2 := ⟨closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)⟩
  let ρ : Env M 2 := ⟨fun i => [F,T].get i,fun _ => w⟩
  apply gh_od_from_parameters Z hw φ ρ (Fin.cases of' (Fin.cases tr.1.2.1 (fun i => i.elim0)))
  intro B
  have read : φ.denote ρ B ↔ Rd_entry_d F B T := by
    simp only [φ,schema_eval,rd_entry0_sat_l Z.1]
    rfl
  exact read.trans ⟨fun h => (fn0_function_l K tf).1.2 _ _ _ h fa,fun eq => eq.symm ▸ fa⟩

include real ad dc th index in
theorem gh_computed_hit (op : GhComputes Z w θ I X test) (fx : M.mem F X)
    (of' : Od_d F) (ne : ∃ y, M.mem y R ∧ test F y) :
    ∃ x, Hod_d x ∧ Fn0_d w w x ∧ test F x := by
  obtain ⟨p,T,E,tr,law⟩ := op
  obtain ⟨A,fa⟩ := gh_operation_value Z tr fx
  have oa := gh_transform_od Z real.1 tr of' fa
  obtain ⟨B,r⟩ := gh_accepted_sets Z w R p
  obtain ⟨κ,Q,_,G,S,_,_,kt,_,pair,words,tree,os,_,_,_,_,proj⟩ :=
    gh_positive_of_od_table Z real ad dc th tr.1.1 index oa (gh_operation_out Z tr fa) (r A)
  have eq x (xf : Fn0_d w w x) : Tp_projection_d J w w Q G S x ↔ test F x :=
    (proj x xf).trans ((r A x).trans (Iff.trans
      ⟨And.right,fun h => ⟨(real.2 x).mpr (fn0_function_l K xf),h⟩⟩ (law F A fa x xf)))
  obtain ⟨y,yr,h⟩ := ne
  obtain ⟨x,b,hit⟩ := hod_witness_of_od_tree Z real.1 (th.1.mem kt) pair words tree os
    ⟨y,(eq y (fn0_of_function_l K ((real.2 y).mp yr))).mpr h⟩
  have xf := fn0_of_function_l K hit.choose_spec.2.2.1
  exact ⟨x,b,xf,(eq x xf).mp hit⟩

include real ad dc th index ox cover pt in
theorem gh_query_hits {Y : M.Domain} (fam : GhFamily (M := M) w P I D X)
    (fx : M.mem F X) (of' : Od_d F) (read : GhAcceptedSet (M := M) w R P F Y)
    {n} (φ : Rt_form_m (n+1)) (v : Fin n → M.Domain)
    (vr : ∀ i, M.mem (v i) R) (vo : ∀ i, Od_d (v i))
    (ne : ∃ y, M.mem y R ∧ Rt_truth_d Y R φ (Fin.cases y v)) :
    ∃ x, Hod_d x ∧ Fn0_d w w x ∧ Rt_truth_d Y R φ (Fin.cases x v) := by
  obtain ⟨B,r⟩ := gh_accepted_sets Z w R P
  have input : GhComputes Z w θ I X (fun G z => M.mem z (B G)) := by
    apply gh_compute_congr Z (gh_input_test Z real ad dc th pt index ox cover fam)
    intro G _ z zf
    exact (Iff.trans (show GhAccept (M := M) w P G z ↔ M.mem z R ∧ GhAccept (M := M) w P G z from
      ⟨fun h => ⟨(real.2 z).mpr (fn0_function_l K zf),h⟩,And.right⟩) (r G z).symm)
  obtain ⟨a,b,coords⟩ := gh_coordinates Z real
  obtain ⟨C,t,range,labels⟩ := gh_labels Z real
  have names : GhVariables (M := M) w (fun z => Fin.cases z v) := by
    intro i
    cases i using Fin.cases with
    | zero => exact gh_real_id Z real
    | succ i => exact gh_real_constant Z real (vo i) (fn0_of_function_l K ((real.2 _).mp (vr i)))
  have op := gh_template_tests Z real ad dc th index ox cover coords range labels input φ _ names
  obtain rfl := Z.1.eq_of_same_members Y (B F) fun x => (read x).trans (r F x).symm
  exact gh_computed_hit Z real ad dc th index op fx of' ne

#print axioms gh_transform_od
#print axioms gh_computed_hit
#print axioms gh_query_hits
end UltimateL.Intro.RankMarker
