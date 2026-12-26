import ColumnZhuOriginalSharedTrace
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M N E:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(ZE:E.Models ZF)
local_alias "JN" => kp_pair_l (ZF.modelsKP W)
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
set_option maxHeartbeats 4500000

theorem zhu_checked_image_composed (e:FullMap M N)(t:FullMap N E)(j:FullMap M E)
    (comp:∀x,t.map (e.map x)=j.map x)
    {w U z:M.Domain}(d:ZhuCheckedCertDeck Z w U z)
    {u:N.Domain}{r:E.Domain}(ue:t.map u=r)
    (rr:N.IsSetFunctionFromTo JN u (e.map w) (e.map w))
    (rr':E.IsSetFunctionFromTo JE r (j.map w) (j.map w)):
    (d.image Z W e rr).image W ZE t=d.image Z ZE j rr':=by
  unfold ZhuJointCertDeck.image ZhuCheckedCertDeck.image
  simp only [comp,ue]

theorem zhu_checked_trace_image_composed (e:FullMap M N)(t:FullMap N E)(j:FullMap M E)
    (comp:∀x,t.map (e.map x)=j.map x)
    {w U z:M.Domain}{d:ZhuCheckedCertDeck Z w U z}(a:ZhuCheckedTraceParams Z d)
    {u:N.Domain}{r:E.Domain}(ue:t.map u=r)
    (rr:N.IsSetFunctionFromTo JN u (e.map w) (e.map w))
    (rr':E.IsSetFunctionFromTo JE r (j.map w) (j.map w)):
    (∀β X,ZhuTraceFrame.Body ZE ((a.genericImage Z W e rr).image W ZE t) β X↔
      ZhuTraceFrame.Body ZE (a.genericImage Z ZE j rr') β X)∧
    (∀b α,ZhuJointCertDeck.Hit ZE ((d.image Z W e rr).image W ZE t) b α↔
      ZhuJointCertDeck.Hit ZE (d.image Z ZE j rr') b α):=by
  have same:=zhu_checked_image_composed Z W ZE e t j comp d ue rr rr'
  exact zhu_trace_frame_equiv_of_eq ZE same _ _ (comp a.H) (comp a.h) (comp a.R)

#print axioms zhu_checked_image_composed
#print axioms zhu_checked_trace_image_composed
end UltimateL.RouteCol
