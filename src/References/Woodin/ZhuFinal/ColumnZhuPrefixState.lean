import ColumnZhuProductCollapsedOrder

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3400000

/-- Literal state: an actual finite product stage and a genuine
generic filter from that stage, itself actually born in the same
evaluated low-stage union. -/
set_predicate ZhuPrefixRow / zhu_prefix_row_m (w η X W F n K) in M using CM, Z, I, Z.1 satisfies zhu_prefix_row_read :=
  ⟪n∈w ∧ ZhuLowBorn(w,η,X,W,F,K) ∧ ∃ P R b P0 R0,
    fp_stage_sat_l(w,η,n,P,R,b)∧rd_entry0_sat_l(P,P0,F)∧rd_entry0_sat_l(R,R0,F)∧
    gset_sat_l(P0,R0,P0,W,K)⟫
set_predicate ZhuPrefixState / zhu_prefix_state_m (w η X W F s) in M using CM, Z, I, Z.1 satisfies zhu_prefix_state_read :=
  ⟪∃ n K,kpair0_sat_l(s,n,K)∧ZhuPrefixRow(w,η,X,W,F,n,K)⟫

/-- Forward, not assumed converse, suffices to construct the upward
closure of the prefix sequence. All earlier accepted conditions
have actual stronger extensions. -/
set_predicate ZhuPrefixForward / zhu_prefix_forward_m (s t R) in M satisfies zhu_prefix_forward_read :=
  ⟪∃ n K l L,kpair0_sat_l(s,n,K)∧kpair0_sat_l(t,l,L)∧n∈l ∧
    (∀ q∈K,∃ p∈L,rd_entry0_sat_l(p,q,R))⟫

set_predicate ZhuPrefixChallenge / zhu_prefix_challenge_m (w η X W F U P R s a t) in M using CM, Z, I, Z.1 satisfies zhu_prefix_challenge_read :=
  ⟪ZhuPrefixForward(s,t,R) ∧ ∃ l K,kpair0_sat_l(t,l,K) ∧
    (a∈w→a∈l) ∧
    ((a∈W∧a⊆P∧ZhuGlobalDense(P,R,a))→
      ∃ d∈a,∃ p∈K,rd_entry0_sat_l(p,d,R)) ∧
    ((a∈U∧ZhuNatRelation(w,a))→∃ P' R' b Q0 V τ,
      fp_stage_sat_l(w,η,l,P',R',b) ∧ rd_entry0_sat_l(P',Q0,F)∧
      V∈W∧τ∈V∧Supp_d(Q0,V)∧Nv_value_d(K,V,τ,a)∧ZhuOldLowSupport(w,η,W,F,V))⟫

#print ZhuPrefixRow
#print ZhuPrefixChallenge
end UltimateL.RouteCol
