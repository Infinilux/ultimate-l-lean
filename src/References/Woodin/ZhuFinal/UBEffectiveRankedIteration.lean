import ColumnLocalRudDegreeCore
import ColumnHCCounted
import UltimateL_WoodinGHNameSupport
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Rank
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P" => ZF.models_kpi_l Z
set_option maxHeartbeats 2200000

include Z in
/-- A true fixed limit rank bounds literally every member of the rudimentary hull.
There is no outside wellfoundedness, no selection from real-indexed fibers. -/
theorem eff_hull_inside {δ V H y S C:M.Domain}
    (lim:M.IsLimitOrdinal δ)(vr:V_d J δ V)
    (hH:M.mem H V)(hy:M.mem y V)(sd:Seed (M:=M) H y S)(cl:Rd_closure_d S C):M.MemberSubset C V:=by
  obtain ⟨p,pr,tc⟩:=sd
  have pv:=ZF.v_doubleton_mem_l Z J lim vr hH hy pr
  have sv:=tc.2.2 V (v_transitive_l J vr) pv
  exact (rd_closure_spec_l P cl).2.2 V (rd_v_limit_closed_l Z lim vr) sv

include Z in
/-- Compute the complete actual finite-iteration graph, plus the terminal omega
value, in a counted domain. Every value is a subset of one genuinely counted
transitive C, and the graph belongs to the fixed upper rank. -/
theorem eff_counted_iter_graph (AC:M.Models ZFC) {w A S C δ V:M.Domain}
    (hw:M.IsOmega w)(ordA:M.IsOrdinal A)
    (succ:∀a,M.mem a A↔M.mem a w∨a=w)
    (ca:M.CardinalLessOrEqual J A w)
    (cTr:M.TransitiveSet C)(cc:M.CardinalLessOrEqual J C w)
    (lev:Rd_iter_d S w C)(lim:M.IsLimitOrdinal δ)(vr:V_d J δ V)
    (va:M.mem A V)(vc:M.mem C V):
    ∃ B F,M.IsPowerSetOf B C ∧ M.IsSetFunctionFromTo J F A B ∧ HCActual w F ∧ M.mem F V ∧
      (∀a Y,Rd_entry_d a Y F↔M.mem a A∧Rd_iter_d S a Y) := by
  obtainₛ B,bp:=⟪𝒫(C)⟫
  have subw a (aa:M.mem a A):M.MemberSubset a w:=by
    rcases (succ a).mp aa with aw|rfl
    · exact (hw.isOrdinal K).transitive.memberSubset aw
    · exact fun _ h=>h
  obtainₛ (point) F,ff,fr := ⟪a∈A ↦ Y∈B | rd_iter_sat_l(S,a,Y)⟫ using J
  case value=>
    intro a aa
    obtain ⟨Y,le⟩:=rd_iter_exists_l P S a
    have sub:=rd_iter_mono_l P (subw a aa) le lev
    exact ⟨Y,(bp Y).mpr sub,le,fun Y' le'=> rd_iter_unique_l P le le'⟩
  have exactread (a Y:M.Domain):Rd_entry_d a Y F↔M.mem a A∧Rd_iter_d S a Y:=fr a Y
  have hcF:HCActual w F:=hc_actual_function AC hw ca ff
    (fun a aa=>gh_counted_subset Z hw ordA.transitive ca (ordA.transitive.memberSubset aa))
    (fun a Y e=>gh_counted_subset Z hw cTr cc ((bp Y).mp (ff.output_mem_of_pairMember e)))
  have bV:=v_power_mem_l J vr lim vc bp
  obtainₛ Q,qp:=⟪A × B⟫ using J
  have qV:=ZF.v_product_mem_l J Z vr lim va bV qp
  have fV:=v_subset_mem_l J vr qV (fun p pf=>by
    obtain ⟨a,Y,pr⟩:=ff.1.1 p pf
    have e:Rd_entry_d a Y F:=⟨p,pr,pf⟩
    exact (qp p).mpr ⟨a,ff.input_mem_of_pairMember e,Y,ff.output_mem_of_pairMember e,pr⟩)
  exact ⟨B,F,bp,ff,hcF,fV,exactread⟩

#print axioms eff_hull_inside
#print axioms eff_counted_iter_graph
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
