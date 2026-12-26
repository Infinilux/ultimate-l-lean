import AvgTreeTagCode

namespace UltimateL.RouteCol.AvgTree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.RouteOrdGame UltimateL.Sealing.Measure
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

set_predicate AvgFinalTree / avgFinalTree_m (G s w FY d g F T) in M using Z,J,Z.1 :=
  ⟪∀p,p∈T↔p∈F∧∃U,AvgTaggedUnion(G,s,w,FY,d,U)∧
     ∃q∈U,fseq_recode_sat_l(g,q,p)⟫

theorem avg_final_tree_unique {G s w FY d g F T V:M.Domain}
    (a:AvgFinalTree Z G s w FY d g F T)
    (b:AvgFinalTree Z G s w FY d g F V):T=V:=
  Z.1.eq_of_same_members T V (fun p=>(a p).trans (b p).symm)

theorem avg_final_tree_spec {w G s PX Ω Y Q FY F d i g U:M.Domain}
    (hw:M.IsOmega w)(ci:CoordInj Z w PX Ω Y Q i g)
    (fy:Fseq_space_d J w Y FY)(fs:Fseq_space_d J w Q F)
    (a:AvgTaggedUnion Z G s w FY d U)(ut:Tree_d FY U):
    ∃T,AvgFinalTree Z G s w FY d g F T∧Tree_d F T∧
      ∀x,Tp_projection_d J w w Q F T x↔Tp_projection_d J w w Y FY U x:=by
  obtain ⟨T,tt,read,all⟩:=recode_tree_of_inj Z hw ci fy fs ut
  refine ⟨T,?_,tt,all⟩
  intro p
  refine (read p).trans ⟨?_,?_⟩
  · rintro ⟨pf,q,qu,rec⟩
    exact ⟨pf,U,a,q,qu,rec⟩
  · rintro ⟨pf,V,b,q,qv,rec⟩
    have eq:=Z.1.eq_of_same_members V U (fun r=>(b r).trans (a r).symm)
    exact ⟨pf,q,eq▸qv,rec⟩

/-- Every stem has one genuine tree on a SINGLE ordinal alphabet, for
    the union of all its internally-finite iterated average rows.
    The whole family is constructed by native unique Replacement. -/
theorem avg_ordinal_union_family {w G C P I :M.Domain}
    (hw:M.IsOmega w)(gf:M.IsSetFunctionFromTo J G C P)
    (prod:M.IsCartesianProduct J C I w)
    (full:∀i,M.mem i C→∃δ B FB T,AvgFields G i δ B FB T)
    (rows:∀i δ B FB T,AvgFields G i δ B FB T→
      M.IsOrdinal δ∧M.IsCartesianProduct J B w δ∧Fseq_space_d J w B FB∧Tree_d FB T):
    ∃Ω Q F V H,M.IsOrdinal Ω∧M.IsCartesianProduct J Q w Ω∧Fseq_space_d J w Q F∧
      M.IsSetFunctionFromTo J H I V∧
      (∀s T,Rd_entry_d s T H→Tree_d F T∧
        ∀x,Tp_projection_d J w w Q F T x↔
          ∃n i δ B FB Vt,M.mem n w∧KPair_d M i s n∧AvgFields G i δ B FB Vt∧
            Tp_projection_d J w w B FB Vt x):=by
  obtain ⟨Γ,oΓ,bound⟩:=avg_fields_bound Z gf full (fun i δ B FB T a=>(rows i δ B FB T a).1)
  obtain ⟨PX,px⟩:=ZF.exists_cartesianProduct Z J w Γ
  obtain ⟨Y,yp⟩:=ZF.exists_cartesianProduct Z J w PX
  obtain ⟨X,xp⟩:=ZF.exists_cartesianProduct Z J w Γ
  obtain ⟨FY,fy⟩:=ZF.fseq_space_exists_l J Z hw Y
  obtain ⟨FX,fx⟩:=ZF.fseq_space_exists_l J Z hw X
  obtain ⟨d,drop⟩:=tv_drop_l J Z px yp xp
  obtain ⟨Ω,i,ord,inj⟩:=avg_tag_code_injection Z hw oΓ px
  obtain ⟨Q,qp⟩:=ZF.exists_cartesianProduct Z J w Ω
  obtain ⟨F,fs⟩:=ZF.fseq_space_exists_l J Z hw Q
  obtain ⟨g,coord⟩:=exists_coord_inj Z yp qp inj
  have all s (ss:M.mem s I):∃T,AvgFinalTree Z G s w FY d g F T∧Tree_d F T∧
      ∀x,Tp_projection_d J w w Q F T x↔
        ∃n i δ B FB Vt,M.mem n w∧KPair_d M i s n∧AvgFields G i δ B FB Vt∧
          Tp_projection_d J w w B FB Vt x:=by
    obtain ⟨U,a,ut,up⟩:=avg_tagged_union Z hw gf prod ss full
      (fun i δ B FB T a=>⟨bound i δ B FB T a,(rows i δ B FB T a).2⟩)
      px yp xp fy fx drop
    obtain ⟨T,sp,tt,read⟩:=avg_final_tree_spec Z hw coord fy fs a ut
    exact ⟨T,sp,tt,fun x=>(read x).trans (up x)⟩
  obtainₛ V,vr,H,hf,hr:=⟪s∈I ↦ T| AvgFinalTree(G,s,w,FY,d,g,F,T)⟫ using J
  case unique=>
    intro s ss T Vt a b
    exact avg_final_tree_unique Z a b
  refine ⟨Ω,Q,F,V,H,ord,qp,fs,hf,?_⟩
  intro s T st
  obtain ⟨ss,a⟩:=(hr s T).mp st
  obtain ⟨T',b,tt,read⟩:=all s ss
  exact (avg_final_tree_unique Z b a) ▸ ⟨tt,read⟩

#print axioms avg_final_tree_unique
#print axioms avg_final_tree_spec
#print axioms avg_ordinal_union_family
end UltimateL.RouteCol.AvgTree
