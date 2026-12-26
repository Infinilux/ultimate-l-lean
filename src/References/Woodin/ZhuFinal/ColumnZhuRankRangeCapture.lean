import ColumnZhuStableContinuationActualBit
import YesMetaZFC.SetTheory.CumulativeClosure
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(j:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 4500000

/-- Every actual subset of an old set belongs to a genuine full
limit-rank range, and actual functions between old sets do as well. -/
structure ZhuRankRange (m V:E.Domain):Prop where
  rank:V_d JE m V
  lim:E.IsLimitOrdinal m
  range:∀x,E.mem x V↔∃a,j.map a=x

include ZE in
theorem zhu_rank_range_subset {m V:E.Domain}(s:ZhuRankRange ZE j m V)
    {a:M.Domain}{x:E.Domain}(sub:E.MemberSubset x (j.map a)):
    ∃b:M.Domain,j.map b=x:=by
  exact (s.range x).mp (v_subset_mem_l JE s.rank ((s.range _).mpr ⟨a,rfl⟩) sub)

include Z ZE in
theorem zhu_rank_range_fn {m V:E.Domain}(s:ZhuRankRange ZE j m V)
    {a b:M.Domain}{x:E.Domain}(fn:E.IsSetFunctionFromTo JE x (j.map a) (j.map b)):
    ∃f:M.Domain,j.map f=x∧M.IsSetFunctionFromTo J f a b:=by
  obtain ⟨P,p⟩:=ZF.exists_cartesianProduct Z J a b
  have pi:=image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) j.map j.inj j.full p
  have sub:E.MemberSubset x (j.map P):=by
    intro y hy
    obtain ⟨u,v,pr⟩:=fn.1.1 y hy
    have en:Rd_entry_d u v x:=⟨y,pr,hy⟩
    exact (pi y).mpr ⟨u,fn.input_mem_of_pairMember en,v,fn.output_mem_of_pairMember en,pr⟩
  obtain ⟨f,fe⟩:=zhu_rank_range_subset ZE j s sub
  exact ⟨f,fe,fn0_function_l K ((rq_fn_image_l Z ZE j.map j.inj j.full a b f).mpr (fe.symm ▸ fn0_of_function_l KE fn))⟩

#print axioms zhu_rank_range_subset
#print axioms zhu_rank_range_fn
end UltimateL.RouteCol
