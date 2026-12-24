import UltimateL_WoodinGHUBRKLabels
import UltimateL_WoodinGHUBMSChecks
import UltimateL_WoodinGHUBMSHeight

/-! Steel DMT 4.6, for the weak system actually extracted here.
The finite tests are on actual candidates, so the domain dimensions
used by the two measure projections are the right ones. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhUBPrefixLaw / ghUBPrefixLaw_m (X Y t) in M :=
  ⟪∀ u v, rd_entry0_sat_l(u,v,t) ↔ u ∈ Y ∧ v ∈ X ∧ v ⊆ u⟫

include Z in
theorem gh_ub_prefix_elementary {N : Structure.{0}} (W : N.Models ZF)
    {j : M.Domain → N.Domain} (el : Elementary j) {X Y t : M.Domain}
    (law : GhUBPrefixLaw (M:=M) X Y t) : GhUBPrefixLaw (M:=N) (j X) (j Y) (j t) := by
  let ρ : Env M 3 := ⟨fun l => [X,Y,t].get l,fun _ => X⟩
  exact (ghUBPrefixLaw_sat_l W.1 (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2)).mp
    ((el _ (ghUBPrefixLaw_m_freeClosed _ _ _ rfl rfl rfl) ρ).mp
      ((ghUBPrefixLaw_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr law))

end UltimateL.Intro.RankMarker
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

variable {w δ V P U : M.Domain} {G : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (gen : Generic_d M P U P G)
    (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V) (car : Ct_carrier_d I w V P)
    (a : CountablePresentation C order gen)
local_alias "N" => ft_structure_l Z order gen
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I car) order gen)
local_alias "D" => extension_l M Z P U P G
local_alias "ZD" => preserves_zf_l (ct_order_l Z car order) Z gen
local_alias "e" => a.e.map
local_alias "j" => a.j
local_alias "i" => a.i.map

variable {κ H W η C₀ L : M.Domain}
    (pool : Rq_complete_pool_d w H η W) (dη : M.mem δ η)
    (table : Rq_pool_quotients_d Z w H κ W C₀ L) (ne : ∃ z, M.mem z κ) (height : i (j κ)=e κ)

include hw wd rank car pool dη table ne height in
set_option maxHeartbeats 2500000 in
theorem gh_ub_label_step (Q T : M.Domain) : GhUBMSLabelStep j a.e a.i H Q T W w κ L := by
  intro s t l n m μ ν cand ft nμ mν nm b c b' c' matchB matchC
  have el : Elementary j := countable_elementary C order gen hw rank car a
  have fn := (fn0_function_l K ft).1.2
  have mw := (ft.bound_l nμ).2
  have vw := (ft.bound_l mν).2
  obtain ⟨u,X,A,α,q,mu,cu,xx,ux,qx⟩ := table.at_l Z mw cand nμ fn
  obtain ⟨v,Y,B,β,r,nv,cv,yy,uy,qy⟩ := table.at_l Z vw cand mν fn
  have sx := (rq_words_l Z).mp xx
  have sy := (rq_words_l Z).mp yy
  obtain ⟨p,fp,law⟩ := rq_prefix_map_l Z nm sx sy
  have push := (rq_project_iff_push_l Z sx sy ux.1 law).mp (cand.2 _ _ _ _ nμ mν nm)
  have left := rq_label_step_at_l Z (θ:=κ) (a:=b) (b:=c) table.function mu nv cu cv fp law
  have right := rq_label_step_at_l ZN (θ:=j κ) (a:=b') (b:=c')
    (Measure.lift_fn Z ZN j el table.function) (Measure.lift_edge Z ZN j el mu) (Measure.lift_edge Z ZN j el nv)
    (gh_ub_quad_elementary Z ZN el cu) (gh_ub_quad_elementary Z ZN el cv)
    (Measure.lift_fn Z ZN j el fp) (gh_ub_prefix_elementary Z ZN el law)
  exact left.trans ((gh_ub_rk_labels C order gen hw wd rank car a ux uy
    (gh_ub_pool_complete pool dη mw) (gh_ub_pool_complete pool dη vw)
    ne height fp push qx qy matchB matchC).trans right.symm)

include hw wd rank car pool dη table ne height in
theorem gh_ub_ms_rk_tree {Q T idx Λ Y F S A : M.Domain}
    (alphabet : i (j Λ) = e Λ)
    (sh : GhUBTreeShape Z w Λ Y F S)
    (nodes : GhUBMSNodeDefinition w H Q T W idx κ L Λ F S)
    (ix : M.IsSetInjectionFromTo I idx A w) : i (j S) = e S :=
  gh_ub_ms_tower_fixed_of_labels C order gen hw wd rank car a alphabet sh nodes ix
    (gh_ub_label_bound C order gen hw wd rank car a pool dη table ne height)
    (gh_ub_label_step C order gen hw wd rank car a pool dη table ne height Q T)

#print axioms gh_ub_label_step
#print axioms gh_ub_ms_rk_tree
end UltimateL.Intro.RankMarker
