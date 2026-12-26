import ColumnLCFDFlatten
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem all_query_conjunction {w R P J L:M.Domain}
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I P w w)
    (inj:M.IsSetInjectionFromTo I J P w) (ff:M.IsSetFunctionFromTo I L w R):
    ∃r,M.mem r R∧∀B H c,
      LCAllTest (M:=M) w R P J B H c r↔
      ∀i,M.mem i w→∀x,Rd_entry_d i x L→LCAllTest (M:=M) w R P J B H c x:=by
  obtain ⟨r,rr,cover,sound⟩:=flatten_columns Z real prod inj ff
  refine ⟨r,rr,fun B H c=>⟨?_,?_⟩⟩
  · intro all i iw x ix j jw y yr read
    obtain ⟨n,nw,h⟩:=cover i j x y iw jw ix yr read
    exact all n nw y yr h
  · intro all n nw y yr read
    obtain ⟨i,j,x,iw,jw,ix,xr,h⟩:=sound n y nw yr read
    exact all i iw x ix j jw y yr h

theorem single_query {w R P J y:M.Domain}
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I P w w)
    (inj:M.IsSetInjectionFromTo I J P w) (yr:M.mem y R):
    ∃r,M.mem r R∧∀B H c,
      LCAllTest (M:=M) w R P J B H c r↔LCQuery (M:=M) B H c y:=by
  obtain ⟨F,fR,fr⟩:=ZF.exists_constantFunction Z I (source:=w) yr
  obtain ⟨r,rr,read⟩:=vp_real_sequence_code Z real prod inj fR
  refine ⟨r,rr,fun B H c=>⟨?_,?_⟩⟩
  · intro all
    obtain ⟨z,_,zw⟩:=real.1.1.1
    exact all z zw y yr ((read z y zw yr).mp ((fr z y).mpr ⟨zw,rfl⟩))
  · intro h i iw v vr hv
    have iv:=(read i v iw vr).mpr hv
    exact ((fr i v).mp iv).2 ▸ h

#print axioms all_query_conjunction
#print axioms single_query
end UltimateL.RouteCol.LCFD
