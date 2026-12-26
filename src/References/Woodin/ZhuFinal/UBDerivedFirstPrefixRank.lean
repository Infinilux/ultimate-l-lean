import ColumnZhuHighPrefix
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4500000
include Z in
/-- Exact first-prefix set and order belong to any genuine limit rank
containing the first alphabet. This needs no full cofinal height graph
inside that low rank. -/
theorem zhu_first_prefix_rank {w η o n κ δ V P R b : M.Domain}
    (hw : M.IsOmega w) (empty : ∀ x,¬M.mem x o)
    (_ow : M.mem o w) (nw : M.mem n w) (succ : M.SuccessorOf n o)
    (fn : M.IsSetFunction I η) (row : Rd_entry_d o κ η)
    (rank : V_d I δ V) (lim : M.IsLimitOrdinal δ)
    (wv : M.mem w V) (kv : M.mem κ V) (stage : Fp_stage_d Z w η n P R b) :
    M.mem P V∧M.mem R V := by
  obtain ⟨S,sr⟩ := ZF.fseq_space_exists_l I Z hw κ
  have sv := ZF.v_fseq_mem_l I Z rank lim hw wv kv sr
  obtain ⟨W,wr⟩ := ZF.fseq_space_exists_l I Z hw S
  have wv' := ZF.v_fseq_mem_l I Z rank lim hw wv sv wr
  have pv : M.mem P V := v_subset_mem_l I rank wv' (fun p hp=>by
    have fp := (stage.stage.conditions p).mp hp
    refine (wr p).mpr ⟨n,nw,fp.function,fp.domain,?_⟩
    intro i hi
    obtain ⟨s,is⟩ := (fp.domain i).mp hi
    obtain ⟨α,m,ia,mw,rs⟩ := fp.coordinates i s is
    have ei : i=o := ((succ i).mp hi).elim (fun h=>(empty _ h).elim) (Z.1.eq_of_same_members i o)
    have ea : α=κ := fn.2 o α κ (ei ▸ ia) row
    exact ⟨s,(sr s).mpr ⟨m,mw,ea ▸ rs⟩,is⟩)
  have rv := v_relation_mem_l I rank lim pv (fun p hp=>by
    obtain ⟨a,b,pp⟩ := stage.relation p hp
    have h := (stage.stage.order a b).mp ⟨p,pp,hp⟩
    exact ⟨a,h.1,b,h.2.1,pp⟩)
  exact ⟨pv,rv⟩

#print axioms zhu_first_prefix_rank
end UltimateL.RouteCol
