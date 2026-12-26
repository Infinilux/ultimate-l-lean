import ColumnZhuNestedPrefixProjection
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3500000
variable {w η C A : M.Domain} {Φ : List Lr_formula}
include CM in
/-- Reverse birth of an arbitrary bounded native name from a
cofinal genuinely born longer prefix. The short filter is first
computed by bounded projection in a genuine low background.
The high original name itself is not assumed to be born. -/
theorem zhu_reverse_all_prefix_names
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)(hw:M.IsOmega w)
    {L:M.Domain}(fn:M.IsSetFunctionFromTo I η w L)
    (woodin:∀i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc:∀i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    {D:M.Domain}(high:ZhuHighRankPair CM S D)
    {B V B0:M.Domain}(prod:Fp_product_d Z w η B V)(be:Rd_entry_d B B0 S.F0)
    {n P R b P0 R0 K H U τ y:M.Domain}(nw:M.mem n w)
    (old:Fp_stage_d Z w η n P R b)(pe:Rd_entry_d P P0 S.F0)
    (pD:M.mem P0 high.old)(rD:M.mem R0 high.old)
    (order:Cond_order_d M P0 R0 P0)(generic:Gset_d P0 R0 P0 S.W0 K)
    (born:ZhuLowBorn CM w η S.X S.W0 S.F0 H)
    (read:∀p,M.mem p K↔Fp_project_d I P0 (fun q=>M.mem q H) p)
    (uD:M.mem U high.old)(supp:Supp_d M P0 U)(val:Nv_value_d K U τ y)
    (rel:ZhuNatRelation w y):
    ZhuLowBorn CM w η S.X S.W0 S.F0 y:=by
  have psub:=zhu_collapsed_prefix_subset CM S prod nw old be pe
  have qr p (pp:M.mem p P0):M.IsSetRelation I p:=
    zhu_product_collapsed_condition CM S hw prod be (psub p pp)
  have kb:=zhu_born_prefix_projection CM S hw fn woodin inc nw old pe born qr read
  exact zhu_reverse_high_name_birth CM S hw fn woodin inc high nw old pe pD rD order generic kb uD supp val rel

include CM in
/-- The same receiver only needs short genericity over the true
high inaccessible rank; no genericity of a projected filter over
the entire finite elementary hull is assumed. -/
theorem zhu_reverse_all_high_prefix_names
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)(hw:M.IsOmega w)
    {L:M.Domain}(fn:M.IsSetFunctionFromTo I η w L)
    (woodin:∀i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc:∀i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    {D:M.Domain}(high:ZhuHighRankPair CM S D)
    {B V B0:M.Domain}(prod:Fp_product_d Z w η B V)(be:Rd_entry_d B B0 S.F0)
    {n P R b P0 R0 K H U τ y:M.Domain}(nw:M.mem n w)
    (old:Fp_stage_d Z w η n P R b)(pe:Rd_entry_d P P0 S.F0)
    (pD:M.mem P0 high.old)(rD:M.mem R0 high.old)
    (order:Cond_order_d M P0 R0 P0)(generic:Gset_d P0 R0 P0 high.old K)
    (born:ZhuLowBorn CM w η S.X S.W0 S.F0 H)
    (read:∀p,M.mem p K↔Fp_project_d I P0 (fun q=>M.mem q H) p)
    (uD:M.mem U high.old)(supp:Supp_d M P0 U)(val:Nv_value_d K U τ y)
    (rel:ZhuNatRelation w y):
    ZhuLowBorn CM w η S.X S.W0 S.F0 y:=by
  have psub:=zhu_collapsed_prefix_subset CM S prod nw old be pe
  have qr p (pp:M.mem p P0):M.IsSetRelation I p:=
    zhu_product_collapsed_condition CM S hw prod be (psub p pp)
  have kb:=zhu_born_prefix_projection CM S hw fn woodin inc nw old pe born qr read
  have dW:M.MemberSubset high.old S.W0:=S.W0tr high.old (S.F0iso.function.bound_l high.oldEdge).2
  obtain ⟨raw⟩:=zhu_low_background CM high.oldtr ⟨⟨w,high.oldw⟩⟩ high.oldZF pD rD order generic
  obtain ⟨BH⟩:=zhu_bg_values CM raw
  exact zhu_reverse_low_birth CM S hw fn woodin inc nw old pe BH.base high.oldw dW kb
    (BH.value_mem CM uD supp val) rel

#print axioms zhu_reverse_all_prefix_names
#print axioms zhu_reverse_all_high_prefix_names
end UltimateL.RouteCol
