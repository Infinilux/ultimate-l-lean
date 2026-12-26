import ColumnZhuReverseLowBirth
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3500000
variable {w η C A : M.Domain} {Φ : List Lr_formula}
include CM

/-- Ordinary high-rank native name form of the reverse low birth.
The support belongs to the true high ground, not to an assumed
small original rank. The bounded vote relation is what descends. -/
theorem zhu_reverse_high_name_birth
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)(hw:M.IsOmega w)
    {L:M.Domain}(fn:M.IsSetFunctionFromTo I η w L)
    (woodin:∀i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc:∀i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    {D:M.Domain}(high:ZhuHighRankPair CM S D)
    {n P R b P0 R0 K U τ y:M.Domain}(nw:M.mem n w)
    (old:Fp_stage_d Z w η n P R b)
    (pe:Rd_entry_d P P0 S.F0)
    (pD:M.mem P0 high.old)(rD:M.mem R0 high.old)
    (order:Cond_order_d M P0 R0 P0)
    (generic:Gset_d P0 R0 P0 S.W0 K)
    (born:ZhuLowBorn CM w η S.X S.W0 S.F0 K)
    (uD:M.mem U high.old)(supp:Supp_d M P0 U)(val:Nv_value_d K U τ y)
    (rel:ZhuNatRelation w y):
    ZhuLowBorn CM w η S.X S.W0 S.F0 y:=by
  have dW:M.MemberSubset high.old S.W0:=S.W0tr high.old (S.F0iso.function.bound_l high.oldEdge).2
  have gD:Gset_d P0 R0 P0 high.old K:=
    ⟨generic.proper,generic.inhabited,generic.upward,generic.directed,
      fun p hp A aD dense=>generic.meets p hp A (dW A aD) dense⟩
  obtain ⟨raw⟩:=zhu_low_background CM high.oldtr ⟨⟨w,high.oldw⟩⟩ high.oldZF pD rD order gD
  obtain ⟨B⟩:=zhu_bg_values CM raw
  exact zhu_reverse_low_birth CM S hw fn woodin inc nw old pe B.base high.oldw dW born
    (B.value_mem CM uD supp val) rel

#print axioms zhu_reverse_high_name_birth
end UltimateL.RouteCol
