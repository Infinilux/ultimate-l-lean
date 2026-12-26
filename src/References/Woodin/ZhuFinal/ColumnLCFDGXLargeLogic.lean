import ColumnLCFDStrongNormalityGood
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- The actual three-large fact proved by gx_three_intersect, packaged
    only to shorten the concrete finite set arguments below. -/
def GXThreeLaw (w R Ar J Q H c len Tfin z o:M.Domain):Prop:=
  ∀A B E,LCGXLarge C w R Ar J Q H c len Tfin z o A→LCGXLarge C w R Ar J Q H c len Tfin z o B→
    LCGXLarge C w R Ar J Q H c len Tfin z o E→∃i,M.mem i len∧M.mem i A∧M.mem i B∧M.mem i E

include C in
theorem gx_large_intersection {w R Ar J Q H c len Tfin z o A B E V:M.Domain}
    (three:GXThreeLaw C w R Ar J Q H c len Tfin z o)
    (la:LCGXLarge C w R Ar J Q H c len Tfin z o A)
    (lb:LCGXLarge C w R Ar J Q H c len Tfin z o B)
    (read:∀i,M.mem i E↔M.mem i A∧M.mem i B)
    (pay:LCGXPayoff Z w R Ar J Q H c len E V) (det:Det_d I w R Tfin V):
    LCGXLarge C w R Ar J Q H c len Tfin z o E:=by
  obtainₛ E',er:=⟪i∈len | i∉E⟫
  rcases gx_determined_large C (fun i ie=>la.1 i ((read i).mp ie).1) er pay det with l|l
  · exact l
  · obtain ⟨i,_,ia,ib,ie⟩:=three A B E' la lb l
    exact (((er i).mp ie).2 ((read i).mpr ⟨ia,ib⟩)).elim

include C in
theorem gx_large_superset {w R Ar J Q H c len Tfin z o A B V:M.Domain}
    (three:GXThreeLaw C w R Ar J Q H c len Tfin z o)
    (la:LCGXLarge C w R Ar J Q H c len Tfin z o A)
    (sub:M.MemberSubset A B) (bs:M.MemberSubset B len)
    (pay:LCGXPayoff Z w R Ar J Q H c len B V) (det:Det_d I w R Tfin V):
    LCGXLarge C w R Ar J Q H c len Tfin z o B:=by
  obtainₛ B',br:=⟪i∈len | i∉B⟫
  rcases gx_determined_large C bs br pay det with l|l
  · exact l
  · obtain ⟨i,_,ia,_,ib⟩:=three A A B' la la l
    exact (((br i).mp ib).2 (sub i ia)).elim

include C in
theorem gx_good_large {w R Ar J Q H c len Tfin z o S1 Bad Gstage V W:M.Domain}
    (three:GXThreeLaw C w R Ar J Q H c len Tfin z o)
    (ls:LCGXLarge C w R Ar J Q H c len Tfin z o S1)
    (bs:M.MemberSubset Bad len)
    (no:¬LCGXLarge C w R Ar J Q H c len Tfin z o Bad)
    (read:∀i,M.mem i Gstage↔M.mem i S1∧¬M.mem i Bad)
    (pay:LCGXPayoff Z w R Ar J Q H c len Bad V) (det:Det_d I w R Tfin V)
    (pay':LCGXPayoff Z w R Ar J Q H c len Gstage W) (det':Det_d I w R Tfin W):
    LCGXLarge C w R Ar J Q H c len Tfin z o Gstage:=by
  obtainₛ B,br:=⟪i∈len | i∉Bad⟫
  rcases gx_determined_large C bs br pay det with bad|lb
  · exact (no bad).elim
  · apply gx_large_intersection C three ls lb _ pay' det'
    intro i
    exact (read i).trans ⟨fun ⟨is,nb⟩=>⟨is,(br i).mpr ⟨ls.1 i is,nb⟩⟩,
      fun ⟨is,ib⟩=>⟨is,((br i).mp ib).2⟩⟩

#print axioms gx_large_intersection
#print axioms gx_large_superset
#print axioms gx_good_large
end UltimateL.RouteCol.LCFD
