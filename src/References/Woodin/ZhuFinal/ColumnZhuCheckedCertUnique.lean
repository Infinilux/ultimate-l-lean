import ColumnZhuActualOriginalSuccess
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
set_option maxHeartbeats 5000000

include Z ZE in
/-- Recomputing the actual class values in a different generic does
not change the checked certificate deck. Ground BAD witness choices
do not occur in the literal generic rank query. -/
theorem zhu_checked_image_unique {w U z:M.Domain}(e:FullMap M E)
    (d d':ZhuCheckedCertDeck Z w U z){r:E.Domain}
    (rr:E.IsSetFunctionFromTo JE r (e.map w) (e.map w)):
    d.image Z ZE e rr=d'.image Z ZE e rr:=by
  have eq:=zhu_deck_decode_unique Z d.decode d'.decode
  obtain ⟨_,el,ep,eq,ec,ef,et,en,eo,er,ed⟩:=eq
  cases d
  cases d'
  simp only at el ep eq ec ef et en eo er ed
  subst_vars
  rfl

#print axioms zhu_checked_image_unique
end UltimateL.RouteCol
