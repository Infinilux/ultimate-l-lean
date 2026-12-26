import ColumnLCFDStrongCompareOD
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1700000

set_predicate LCBelowCandidate / lcBelowCandidate_m (D w R Ar J Q H c len T z o Clock g η) in M using C,Z,I,Z.1 :=
  ⟪∃f∈R,∃E,LCProxyCodeRank(D,c,f,η)∧LCBelowSet(D,H,len,Clock,f,g,E)∧
    LCGXLarge(w,R,Ar,J,Q,H,c,len,T,z,o,E)⟫

theorem lc_proxy_rank_lt {D c f i:M.Domain} (rank:LCProxyCodeRank C D c f i):M.mem i c:=by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ic,_,_,_⟩:=rank
  exact ic

/-- Actual least ordinal of a large Below comparison, or exactly c
when the candidate set is empty. The property ranges over all valid
codes, not over a metalevel selection of good responses. -/
theorem least_below_candidate {D w R Ar J Q H c len T z o Clock g:M.Domain}
    (oc:M.IsOrdinal c) :
    ∃η,M.IsOrdinal η∧(η=c∨M.mem η c)∧
      (∀i,M.mem i η→¬LCBelowCandidate C D w R Ar J Q H c len T z o Clock g i)∧
      (η=c∨LCBelowCandidate C D w R Ar J Q H c len T z o Clock g η):=by
  obtainₛ U,ur:=⟪i∈c | LCBelowCandidate(D,w,R,Ar,J,Q,H,c,len,T,z,o,Clock,g,i)⟫
  by_cases ne:∃i,M.mem i U
  · obtain ⟨η,hη,min⟩:=oc.wellOrder.least U (fun i hi=>((ur i).mp hi).1) ne
    have ηc:=((ur η).mp hη).1
    refine ⟨η,oc.mem ηc,.inr ηc,?_,.inr ((ur η).mp hη).2⟩
    intro i iη bad
    have ic:=oc.transitive η ηc i iη
    have iu: M.mem i U:=(ur i).mpr ⟨ic,bad⟩
    rcases min i iu with eq|lt
    · exact KP.mem_irrefl_d K η ((Z.1.eq_of_same_members _ _ eq).symm ▸ iη)
    · exact KP.mem_irrefl_d K η ((oc.mem ηc).transitive i iη η lt)
  · exact ⟨c,oc,.inl rfl,fun i ic hi=>ne ⟨i,(ur i).mpr ⟨ic,hi⟩⟩,.inl rfl⟩

#print axioms least_below_candidate
#print axioms lc_proxy_rank_lt
end UltimateL.RouteCol.LCFD
