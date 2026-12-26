import ColumnLCFDProxyEtaUnique
import ColumnLCFDGXLargeLogic
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Exact semantic S2' and S2 large. The witness of reflection can
use arbitrary successful program codes; only the semantic sets
must be determined in the original one-good parameter position. -/
theorem gx_strong_s2_large {φ:UnarySchema 3} {D θ R w Ar J Pack c Tfin z o h Good eη e Gstage
    B S2' S2 V V':M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (three:GXThreeLaw C w R Ar J T.Q T.H c T.len Tfin z o)
    (sub:M.MemberSubset Good T.κ)
    (gLarge:LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o Gstage)
    (refLarge:LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o B)
    (reflected:∀i,M.mem i B→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
      ∃h' Good',M.IsRestrictionOf I h' h s.a∧(∀v,M.mem v Good'↔M.mem v s.a∧M.mem v Good)∧
        LCProxyDisjoint C D s.pre s.c h' Good' eη e)
    (s2':LCStrongS2Set C D T.H T.κ h Good eη e T.len S2')
    (s2:LCStrongS2Set C D T.H T.κ h Good eη e Gstage S2)
    (pay':LCGXPayoff Z w R Ar J T.Q T.H c T.len S2' V') (det':Det_d I w R Tfin V')
    (pay:LCGXPayoff Z w R Ar J T.Q T.H c T.len S2 V) (det:Det_d I w R Tfin V):
    LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o S2'∧
    LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o S2:=by
  have ss:M.MemberSubset B S2':=by
    intro i ib
    have ii:=refLarge.1 i ib
    obtain ⟨s⟩:=T.stage i ii
    obtain ⟨h',Good',hr,gr,joint⟩:=reflected i ib s
    exact (s2' i).mpr ⟨ii,strong_s2_point_of_reflection C T ii s sub hr gr joint⟩
  have large':=gx_large_superset C three refLarge ss (fun i is=>((s2' i).mp is).1) pay' det'
  refine ⟨large',gx_large_intersection C three gLarge large' ?_ pay det⟩
  intro i
  exact (s2 i).trans ⟨fun ⟨ig,point⟩=>⟨ig,(s2' i).mpr ⟨gLarge.1 i ig,point⟩⟩,
    fun ⟨ig,is⟩=>⟨ig,((s2' i).mp is).2⟩⟩

#print axioms gx_strong_s2_large
end UltimateL.RouteCol.LCFD
