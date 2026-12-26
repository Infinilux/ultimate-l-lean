import UBFixedPresentedRawGraph
import ColumnRelativeHFPointclass
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1500000

set_predicate VpRawDiagRows / vp_raw_diag_rows_m (w f g c p r s) in M using Z.1 :=
  ⟪∃n∈w,GhPackedRow(w,f,g,c,n,r)∧GhPackedRow(w,f,g,c,n,s)∧Kc_bit_d(f,g,p,n,n)⟫
set_predicate VpRawEdgeRows / vp_raw_edge_rows_m (w f g c p r s) in M using Z.1 :=
  ⟪∃n∈w,∃m∈w,GhPackedRow(w,f,g,c,n,r)∧GhPackedRow(w,f,g,c,m,s)∧Kc_edge_d(f,g,p,n,m)⟫

theorem vp_raw_diag_rows_delta {n} (w f g c p r s:Term n) :
    (vp_raw_diag_rows_m w f g c p r s).IsDelta0 :=
  .existsMem _ (.conj (ghPackedRow_delta ..) (.conj (ghPackedRow_delta ..) (kc_bit_delta_l ..)))
theorem vp_raw_edge_rows_delta {n} (w f g c p r s:Term n) :
    (vp_raw_edge_rows_m w f g c p r s).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (ghPackedRow_delta ..) (.conj (ghPackedRow_delta ..) (kc_edge_delta_l ..))))

-- Literal finite HC predicates; no oracle is inspected by these rows.
noncomputable def vpRawRowsMatrix (edge:Bool) : Formula 1 7 := if edge then
  vp_raw_edge_rows_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
  else vp_raw_diag_rows_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
theorem vp_raw_rows_closed (edge:Bool) : (vpRawRowsMatrix edge).FreeClosed := by
  cases edge
  · exact vp_raw_diag_rows_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
  · exact vp_raw_edge_rows_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
theorem vp_raw_rows_delta (edge:Bool) : (vpRawRowsMatrix edge).IsDelta0 := by
  cases edge
  · exact vp_raw_diag_rows_delta ..
  · exact vp_raw_edge_rows_delta ..
noncomputable def vpRawRowsHC (edge:Bool) : Kh_form_m 7 :=
  Kh_form_m.of_formula_l (vpRawRowsMatrix edge) (vp_raw_rows_closed edge)
include Z in
theorem vp_raw_rows_HC_read {w A f g c p r s:M.Domain} (hw:M.IsOmega w)
    (hc:∀i:Fin 7,Kh_counted_d w ([w,f,g,c,p,r,s].get i)) (edge:Bool) :
    Kh_truth_d A (Kh_counted_d w) (vpRawRowsHC edge) (fun i=>[w,f,g,c,p,r,s].get i)↔
      if edge then VpRawEdgeRows w f g c p r s else VpRawDiagRows w f g c p r s := by
  refine (kh_delta0_truth_l Z.1 A gh_hc_trans _ _ (vp_raw_rows_delta edge) _ hc (vp_omega_hc Z hw)).trans ?_
  cases edge
  · exact vp_raw_diag_rows_sat_l Z ..
  · exact vp_raw_edge_rows_sat_l Z ..

#print axioms vp_raw_rows_HC_read
end UltimateL.RouteCol
