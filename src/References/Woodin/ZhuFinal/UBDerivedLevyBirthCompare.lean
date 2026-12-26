import UBDerivedLevyPrefixStageFactor
import UBDerivedLevyStandardBirth
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M E X:Structure.{0}} (ZE:E.Models ZF)(ZX:X.Models ZF)
set_option maxHeartbeats 6500000
include ZE ZX in
/-- Agreement on actual checked naturals is enough for any real image. -/
theorem zhu_real_image_agreement (k:FullMap M E)(i j:FullMap E X){w:M.Domain}{x:X.Domain}{y:E.Domain}
    (same:∀n,M.mem n w→i.map (k.map n)=j.map (k.map n))
    (xr:Fn0_d (i.map (k.map w)) (i.map (k.map w)) x)(yx:i.map y=x):j.map y=x:=by
  have fn:Fn0_d (k.map w) (k.map w) y:=(zhu_fn0_full_read ZE ZX i).mpr (yx.symm ▸ xr)
  have pins n (hn:E.mem n (k.map w)):i.map n=j.map n:=by
    obtain ⟨a,aw,rfl⟩:=(k.full w n).mp hn
    exact same a aw
  exact (zhu_full_function_equal ZE ZX i j fn pins pins).symm.trans yx
#print axioms zhu_real_image_agreement
end UltimateL.RouteCol
