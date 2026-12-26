import UltimateL_WoodinGHMarkedReduction
import UltimateL_WoodinGHSectionScale

/-! The only local UB test in this argument is on the original
real-set code restricted to HOD. The descended parameter is selected
after the code and need not have its own homogeneity system. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

variable (d : RankCut W)
local_alias "K" => d.model W
variable (k : K.Models ZFC)
local_alias "D" => ZFC.models_zf_l k

set_option maxHeartbeats 1000000 in
theorem gh_marked_descent (minimum : GhUBMinimum)
    (count : ∃ f : Nat → H.Domain, Function.Surjective f) (ult : Ultimate D)
    {w r x : K.Domain} (real : Baire_d (pairs k) w r) (xr : K.mem x r)
    {R E P : M.Domain} {z f g : H.Domain} (upper : Baire_d J w.val.val R)
    (hz : ∀ a, ¬ H.mem a z) (zw : H.mem z w.val)
    (idx : Kc_index_d I w.val f g) (choice : Rcc_d J w.val.val R)
    (sol : GhLowSolution Z R w.val f g x.val E P)
    (mark : GhMarked Z w.val.val R f.val g.val P)
    (trees : GhNamedTrees Z w.val z f g R E)
    (localCode : ∃ A, (∀ b, H.mem b A ↔ H.mem b r.val ∧ M.mem b.val E) ∧
      LocalUBAt W d w.val r.val A) :
    CodedWitness W d D w r x := by
  obtain ⟨code,low⟩ := sol
  obtain ⟨sub,read,Y,F,A,S,wf,edge,sa,seed,law,sy,ready⟩ := code
  have lower := cut_baire_up W d D real
  let e := ghHodIncl Z
  have idx' := idx.image_l W Z e.map e.inj e.full lower.1
  have od := gh_od_of_sigma21 Z upper (hod_od_l x.val.property) (hod_od_l f.property)
    (hod_od_l g.property) sub low.1
  obtain ⟨B,elem⟩ := gh_named_hc_truth Z lower upper hz zw idx od trees
  obtain ⟨Q,_,read'⟩ := hc_name_edges W (R := r.val) (ω := w.val) (f := f) (g := g) (E := B)
  let p := ghCountedQuery W lower idx read'
  let q := ghCountedQuery Z upper idx' read
  have c : GhHcComparison p q e := ⟨rfl,rfl,rfl,fun φ v hv => elem φ v hv⟩
  apply gh_descent_with_local_columns Z d k minimum count ult real xr c (fun _ => id)
    idx choice wf edge sa seed sy ready law
  intro _ all U G X collapse xu sx
  obtain ⟨T,trace,ub⟩ := localCode
  have red := gh_marked_column_reduces Z c (fun _ => id) idx choice all wf edge
    collapse xu sx mark (E := T) trace
  exact localUBAt_of_reduces W d lower red ub

theorem gh_local_code_of_systems {w r : K.Domain} (real : Baire_d (pairs k) w r)
    (count : ∃ f : Nat → H.Domain, Function.Surjective f) {E : M.Domain}
    (systems : GhNegativeSystems Z d w.val (fun b => M.mem b E)) :
    ∃ A, (∀ b, H.mem b A ↔ H.mem b r.val ∧ M.mem b.val E) ∧
      LocalUBAt W d w.val r.val A := by
  obtain ⟨A,_,hit,_,_,ub⟩ := hod_hc_code_of_negative_systems Z d k w.property
    (cut_baire_up W d D real) count (fun b => M.mem b E) systems
  exact ⟨A,hit,ub⟩

#print axioms gh_marked_descent
#print axioms gh_local_code_of_systems
end UltimateL.Intro.RankMarker
