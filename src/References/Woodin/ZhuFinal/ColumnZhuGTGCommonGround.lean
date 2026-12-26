import ColumnZhuCommonHighBackground
import ColumnZhuBGValues
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2000000

/-- Two actual high backgrounds on the same literal carrier have
one and the same induced membership relation, not just elementarily
equivalent structures. -/
theorem zhu_bg_relation_same {D P R H Q T G:M.Domain}
    (B:ZhuLowBackground CM D P R H)(C:ZhuLowBackground CM D Q T G):
    B.T=C.T:=
  Structure.IsSetRelation.eq_of_pairMember_iff Z.1 B.source.1.2.2.1 C.source.1.2.2.1
    (fun a b=>(B.source.2 a b).trans (C.source.2 a b).symm)

theorem zhu_bg_model_same {D P R H Q T G:M.Domain}
    (B:ZhuLowBackground CM D P R H)(C:ZhuLowBackground CM D Q T G):
    ZhuBgModel CM B=ZhuBgModel CM C:=by
  change smdl_structure_l I (R:=B.T) B.source.1.2.1=smdl_structure_l I (R:=C.T) C.source.1.2.1
  have eq:=zhu_bg_relation_same CM B C
  exact congrArg (fun r=>smdl_structure_l I (R:=r) B.source.1.2.1) eq

#print axioms zhu_bg_relation_same
#print axioms zhu_bg_model_same
end UltimateL.RouteCol
