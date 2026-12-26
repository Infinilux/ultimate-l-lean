import ColumnZhuEvalCollapse

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2500000

/-- Every literal captured subset containing the same evaluation point
is a true stationary strengthening, on the identical old support. -/
theorem zhu_hit_subset
    {w χ H c R X d T δ V Q a b A t : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (wX : M.mem w X) (vX : M.mem V X)
    (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V) (wV : M.mem w V)
    (carrier : Ct_carrier_d I w V Q)
    (aQ : M.mem a Q) (AX : M.mem A X) (bX : M.mem b X)
    (au : M.IsUnionOf A a) (ba : M.MemberSubset b a)
    (tb : M.mem t b) (hit : Ch_hit_d a X t) :
    M.mem b Q ∧ M.IsUnionOf A b ∧ Ch_hit_d b X t ∧ Ft_le_d b a := by
  have aV := ((carrier a).mp aQ).1.1
  have AV := ft_support_rank_l I Z rank aV au
  obtain ⟨S,D,SX,_,_,space,_⟩ := zhu_captured_point_space CM hw
    (ZF.h_transitive_l I Z hH) model sub elem wX AX vX lim rank wV AV
  have trace := zhu_hit_trace au hit
  have stat := zhu_captured_trace_stationary CM hw reg above hH model sub elem wX AX SX bX space
    (fun z zb x xz=>(au x).mpr ⟨z,ba z zb,xz⟩) tb trace
  have uni := stat.union_l I Z hw
  have bc : Ct_cond_d I w V b := ⟨⟨v_subset_mem_l I rank aV ba,A,S,uni,stat⟩,
    fun z hz=>((carrier a).mp aQ).2 z (ba z hz)⟩
  refine ⟨(carrier b).mpr bc,uni,ch_hit_of_trace_l uni trace,A,A,uni,au,(fun _ hx=>hx),?_⟩
  intro z zb
  exact ⟨z,ba z zb,fun x=>⟨fun hx=>⟨hx,(au x).mpr ⟨z,ba z zb,hx⟩⟩,And.left⟩⟩

#print axioms zhu_hit_subset
end UltimateL.RouteCol
