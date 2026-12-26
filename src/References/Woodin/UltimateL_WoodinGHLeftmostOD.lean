import UltimateL_WoodinHCChartLeastStep
import YesMetaZFC.SetTheory.InnerModel.OD.Parameters

/-! The internal OD step of the ordinal-tree selector in Steel §7.
Once the actual tree fibre is supplied, take its true leftmost branch.
The ordinal height used to prove the choice works need not be a
parameter of the selected branch's definition. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

private noncomputable def gh_leftmost_od_schema : UnarySchema 5 :=
  ⟨closedₛ ghChartLeftmost_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest⟩

include Z in
/-- In the very model containing the tree, ordinal-definable input data
relative to a fixed real p give an ordinal-definable leftmost branch
relative to p. Only a nonempty fibre is required; no ambient DC is used. -/
theorem gh_leftmost_ob {w η Q F T c p : M.Domain}
    (hw : M.IsOmega w) (oe : M.IsOrdinal η)
    (prod : M.IsCartesianProduct J Q w η)
    (fs : Fseq_space_d J w Q F) (hit : Tp_projection_d J w w Q F T c)
    (oq : Ob_d p Q) (of' : Ob_d p F) (ot : Ob_d p T) (oc : Ob_d p c) :
    ∃ b, GhChartLeftmost Z w Q F T c b ∧ Ob_d p b := by
  obtain ⟨b,chosen⟩ := gh_chart_leftmost_exists Z hw oe prod fs hit
  let ρ : Env M 5 := ⟨fun j => [w,Q,F,T,c].get j,fun _ => w⟩
  have params : ∀ j, Ob_d p (ρ.bound j) :=
    Fin.cases (ob_ordinal_l Z p (hw.isOrdinal (ZF.modelsKP Z))) (Fin.cases oq
      (Fin.cases of' (Fin.cases ot (Fin.cases oc (fun j => j.elim0)))))
  refine ⟨b,chosen,ob_closed_l Z p gh_leftmost_od_schema ρ params (fun y => ?_)⟩
  have sat : gh_leftmost_od_schema.denote ρ y ↔ GhChartLeftmost Z w Q F T c y := by
    change Formula.satisfies (ρ.push y)
      (ghChartLeftmost_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest) ↔ _
    exact ghChartLeftmost_sat_l Z (ρ.push y) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
  exact sat.trans ⟨fun h => gh_chart_leftmost_unique Z hw oe prod h chosen,fun h => h.symm ▸ chosen⟩

include Z in
/-- Real-only specialization: an OD support and OD tree over the chart
real have an actual OD(chart) branch. This is the fixed-fibre OD step,
not the homogeneity/scale construction producing the tree. -/
theorem gh_leftmost_of_od_tree_over_real {w η Q F T c : M.Domain}
    (hw : M.IsOmega w) (oe : M.IsOrdinal η)
    (prod : M.IsCartesianProduct J Q w η)
    (fs : Fseq_space_d J w Q F) (hit : Tp_projection_d J w w Q F T c)
    (oq : Od_d Q) (of' : Od_d F) (ot : Od_d T) :
    ∃ b, GhChartLeftmost Z w Q F T c b ∧ Ob_d c b :=
  gh_leftmost_ob Z hw oe prod fs hit (ob_of_od_l Z c oq) (ob_of_od_l Z c of')
    (ob_of_od_l Z c ot) (ob_parameter_l Z c)

#print axioms gh_leftmost_ob
#print axioms gh_leftmost_of_od_tree_over_real
end UltimateL.Intro.RankMarker
