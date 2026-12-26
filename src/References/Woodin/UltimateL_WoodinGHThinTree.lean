import UltimateL_WoodinGHProjectiveBase
import UltimateL_WoodinGHQueryComparison

/-! An OD tree for every projective section with OD real
parameters. In particular all existential sections in the translation
of the pure first-order language of HC have the required trees. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

variable {w R e : M.Domain} (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)

include real ad dc in
set_option maxHeartbeats 2200000 in
theorem gh_projective_od_tree (empty : ∀ a, ¬ M.mem a e)
    {m} (ψ : Rt_form_m (m+1)) (v : Fin m → M.Domain)
    (vr : ∀ i, Fn0_d w w (v i)) (vo : ∀ i, Od_d (v i)) :
    ∃ κ P G T, M.IsOrdinal κ ∧ M.IsCartesianProduct J P w κ ∧
      Fseq_space_d J w P G ∧ Tree_d G T ∧ Od_d T ∧
      ∀ b, Tp_projection_d J w w P G T b ↔ M.mem b R ∧ Rt_truth_d e R ψ (Fin.cases b v) := by
  obtain ⟨θ,th⟩ := theta_exists Z R
  have names : GhVariables (M:=M) w (fun b => Fin.cases b v) := by
    intro i
    cases i using Fin.cases with
    | zero => exact gh_real_id Z real
    | succ i => exact gh_real_constant Z real (vo i) (vr i)
  obtain ⟨q,L,F,Y,qt,idx,of',tab,read,yes⟩ :=
    gh_projective_table Z real ad dc th empty ψ _ names
  obtain ⟨κ,P,_,G,T,_,_,kt,_,pair,words,tree,ot,_,_,_,_,proj⟩ :=
    gh_positive_of_od_table Z real ad dc th qt idx of' tab read
  refine ⟨κ,P,G,T,th.1.mem kt,pair,words,tree,ot,fun b => ?_⟩
  constructor
  · intro h
    have bf := fn0_of_function_l K h.choose_spec.2.2.1
    exact ⟨(real.2 b).mpr h.choose_spec.2.2.1,(yes b bf).mp ((proj b bf).mp h)⟩
  rintro ⟨br,h⟩
  have bf := fn0_of_function_l K ((real.2 b).mp br)
  exact (proj b bf).mpr ((yes b bf).mpr h)

variable {u : H.Domain}

include ad in
theorem gh_empty_query_trees (upper : Baire_d J u.val R)
    (choice : Dc_d J u.val) (empty : ∀ a, ¬ M.mem a e) :
    GhQueryTrees Z u R e := by
  intro n m φ p q τ v vr
  let ψ : Rt_form_m (m+1) :=
    .conj (kc_rt_rename_m kc_valid_t (fun k => [p.succ,q.succ,0].get k))
      (kc_hc_compile_m φ p.succ q.succ (Fin.cases 0 (fun i => (τ i).succ)))
  let j := ghHodIncl Z
  exact gh_projective_od_tree Z upper ad choice empty ψ (fun i => (v i).val)
    (fun i => (rq_fn_image_l W Z j.map j.inj j.full u u _).mp (vr i))
    (fun i => hod_od_l (v i).property)

#print axioms gh_projective_od_tree
#print axioms gh_empty_query_trees
end UltimateL.Intro.RankMarker
