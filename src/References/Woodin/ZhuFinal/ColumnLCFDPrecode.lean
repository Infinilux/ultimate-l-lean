import ColumnLCFDJointReflection
import ColumnLCFDGoodness
import ColumnVpHODTopDegree
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCPrecode / lcPrecode_m (w R T Q J c F) in M using Z,I,Z.1 :=
  ⟪c∈R∧VpStrategicPrestrategy(w,R,T,F)∧∀y ν,∀h∈T,
    rd_entry0_sat_l(y,ν,F)→∀m,rd_entry0_sat_l(h,m,ν)↔VpFiniteRead(w,T,Q,J,c,y,h,m)⟫

set_predicate LCPrecodeCanonical / lcPrecodeCanonical_m (w R T Q J z c F) in M using Z,I,Z.1 :=
  ⟪LCPrecode(w,R,T,Q,J,c,F)∧∀n∈w,∀m,rd_entry0_sat_l(n,m,c)↔
    m∈w∧(VpFiniteLookup(w,R,T,Q,J,F,n,m)∨
      ((∀a,¬VpFiniteLookup(w,R,T,Q,J,F,n,a))∧m=z))⟫

set_predicate LCSelectorCode / lcSelectorCode_m (w R T Q J c G) in M using Z,I,Z.1 :=
  ⟪∃F,LCPrecode(w,R,T,Q,J,c,F)∧CanonSelector(w,R,T,F,G)⟫

include Z in
theorem precode_unique {w R T Q J c F F':M.Domain}
    (l:LCPrecode Z w R T Q J c F)
    (r:LCPrecode Z w R T Q J c F'):F=F':=by
  obtain ⟨V,ff,rows⟩:=l.2.1.1
  obtain ⟨V',ff',rows'⟩:=r.2.1.1
  apply (fn0_of_function_l K ff).ext_l Z.1 (fn0_of_function_l K ff')
  intro y yr
  obtain ⟨ν,νv,yν⟩:=ff.2.2 y yr
  obtain ⟨ν',ν'v,yν'⟩:=ff'.2.2 y yr
  have eq:ν=ν':=by
    apply (fn0_of_function_l K (rows ν νv)).ext_l Z.1 (fn0_of_function_l K (rows' ν' ν'v))
    intro h ht
    obtain ⟨m,_,hm⟩:=(rows ν νv).2.2 h ht
    exact ⟨m,hm,(r.2.2 y ν' h ht yν' m).mpr ((l.2.2 y ν h ht yν m).mp hm)⟩
  exact ⟨ν,yν,eq.symm ▸ yν'⟩

include Z in
theorem selector_code_unique {w R T Q J c G G':M.Domain}
    (hw:M.IsOmega w)
    (l:LCSelectorCode Z w R T Q J c G)
    (r:LCSelectorCode Z w R T Q J c G'):G=G':=by
  obtain ⟨F,fc,g⟩:=l
  obtain ⟨F',fc',g'⟩:=r
  obtain rfl:=precode_unique Z fc fc'
  exact canon_selector_unique Z hw g g'

include Z in
theorem precode_canonical_unique {w R T Q J z c c' F:M.Domain}
    (real:Baire_d I w R)
    (l:LCPrecodeCanonical Z w R T Q J z c F)
    (r:LCPrecodeCanonical Z w R T Q J z c' F):c=c':=by
  have cf: M.IsSetFunctionFromTo I c w w :=(real.2 c).mp l.1.1
  have cf': M.IsSetFunctionFromTo I c' w w :=(real.2 c').mp r.1.1
  apply (fn0_of_function_l K cf).ext_l Z.1 (fn0_of_function_l K cf')
  intro n nw
  obtain ⟨m,_,nm⟩:=cf.2.2 n nw
  exact ⟨m,nm,(r.2 n nw m).mpr ((l.2 n nw m).mp nm)⟩

#print axioms precode_unique
#print axioms selector_code_unique
#print axioms precode_canonical_unique
end UltimateL.RouteCol.LCFD
