import ColumnZhuBackgroundValues

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3000000
include CM

/-- Accepted recursion on a genuine child-closed smaller support is the
literal restriction of the complete actual background valuation table.
Thus arbitrary real-name values agree with the native low forcing
extension without any external Acc assumption. -/
theorem zhu_background_name_restrict
    {K A R B F S τ y : M.Domain}
    (ed : Nv_edges_d K A R) (ev : Wc_map_d A R B F)
    (sa : M.MemberSubset S A)
    (closed : ∀ t,M.mem t S→∀ u p,M.mem p K→Rd_entry_d u p t→M.mem u S)
    (val : Nv_value_d K S τ y) :
    Rd_entry_d τ y F := by
  obtain ⟨τS,R0,B0,F0,ed0,ev0,ty⟩ := val
  obtainₛ J,jr := ⟪p ∈ F | ∃ x ∈ S,∃ y ∈ B,kpair0_sat_l(p,x,y)⟫
  have read x y : Rd_entry_d x y J↔M.mem x S∧Rd_entry_d x y F := by
    constructor
    · rintro ⟨p,pp,pJ⟩
      obtain ⟨pF,u,us,v,vB,qp⟩ := (jr p).mp pJ
      obtain ⟨rfl,rfl⟩:=kpair_injective_l M pp qp
      exact ⟨us,p,pp,pF⟩
    · rintro ⟨xs,⟨p,pp,pf⟩⟩
      exact ⟨p,pp,(jr p).mpr ⟨pf,x,xs,y,(ev.function.bound_l (show Rd_entry_d x y F from ⟨p,pp,pf⟩)).2,pp⟩⟩
  have fn : Fn0_d S B J := by
    refine ⟨fun p hp=>((jr p).mp hp).2,?_,?_⟩
    · intro x xs
      obtain ⟨y,yB,xy⟩ := ev.function.2.1 x (sa x xs)
      exact ⟨y,yB,(read x y).mpr ⟨xs,xy⟩⟩
    · intro x xs y yB z zB xy xz
      exact ev.function.2.2 x (sa x xs) y yB z zB ((read x y).mp xy).2 ((read x z).mp xz).2
  obtain ⟨C,cr⟩ := ZF.exists_range_of_setFunction Z I (fn0_function_l (ZF.modelsKP Z) fn).1 (fn0_function_l (ZF.modelsKP Z) fn).2.1
  have cb : M.MemberSubset C B := fun z hz=>(fn.bound_l ((cr z).mp hz).choose_spec).2
  have jfn : Fn0_d S C J := by
    refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨x,xs,y,_,pp⟩:=fn.1 p hp
      exact ⟨x,xs,y,(cr y).mpr ⟨x,p,pp,hp⟩,pp⟩
    · intro x xs
      obtain ⟨y,_,xy⟩ := fn.2.1 x xs
      exact ⟨y,(cr y).mpr ⟨x,xy⟩,xy⟩
    · exact fun x xs y hy z hz xy xz=>fn.2.2 x xs y (cb y hy) z (cb z hz) xy xz
  have ctrans : M.TransitiveSet C := by
    intro y yC z zy
    obtain ⟨x,xy⟩ := (cr y).mp yC
    obtain ⟨u,uA,ux,uz⟩ := ((ev.graph_l.2 x y ((read x y).mp xy).2).2.2 z).mp zy
    obtain ⟨_,_,p,pK,pu⟩ := (ed.read u x).mp ux
    have us := closed x (fn.bound_l xy).1 u p pK pu
    exact (cr z).mpr ⟨u,(read u z).mpr ⟨us,uz⟩⟩
  have wmap : Wc_map_d S R0 C J := by
    refine ⟨ctrans,jfn,fun y hy=>(cr y).mp hy |>.imp (fun x xy=>⟨(fn.bound_l xy).1,xy⟩),?_⟩
    intro x xs v vC xv y yC
    constructor
    · intro hy
      obtain ⟨u,uA,ux,uy⟩ := ((ev.graph_l.2 x v ((read x v).mp xv).2).2.2 y).mp hy
      obtain ⟨_,_,p,pK,pu⟩ := (ed.read u x).mp ux
      have us := closed x xs u p pK pu
      exact ⟨u,us,(ed0.read u x).mpr ⟨us,xs,p,pK,pu⟩,(read u y).mpr ⟨us,uy⟩⟩
    · rintro ⟨u,us,ux,uy⟩
      obtain ⟨_,_,p,pK,pu⟩ := (ed0.read u x).mp ux
      exact ((ev.graph_l.2 x v ((read x v).mp xv).2).2.2 y).mpr
        ⟨u,sa u us,(ed.read u x).mpr ⟨sa u us,sa x xs,p,pK,pu⟩,((read u y).mp uy).2⟩
  obtain ⟨rfl,rfl⟩ := Wc_map_d.graph_unique_l Z wmap ev0
  exact ((read τ y).mp ty).2

#print axioms zhu_background_name_restrict
end UltimateL.RouteCol
