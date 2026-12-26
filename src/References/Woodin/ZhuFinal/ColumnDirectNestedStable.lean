import ColumnDirectSubimage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

include Z in
theorem vp_direct_nested_sections {D U V F F' C X X' o:M.Domain}
    (ultra:Maximal_d (ℳ:=M) D U)
    (ff:M.IsSetFunctionFromTo J F D C)
    (secs:RelSectionSet D F V X) (secs':RelSectionSet D F' V X')
    (cover:∀d T,Rd_entry_d d T F→M.MemberSubset T V)
    (trans:∀d T,Rd_entry_d d T F→M.TransitiveSet T)
    (all:∀d T,Rd_entry_d d T F→M.mem o T)
    (nested:∀d T T',Rd_entry_d d T F→Rd_entry_d d T' F'→M.MemberSubset T T'):
    M.MemberSubset X X'∧∀f g,M.mem f X'→M.mem g X→RelLt U f g→
      ∃t,M.mem t X∧RelEq U f t := by
  have sub:M.MemberSubset X X':=by
    intro f fx
    obtain ⟨fn,law⟩:=(secs f).mp fx
    refine (secs' f).mpr ⟨fn,?_⟩
    intro d T' v dt' dv
    have dd:M.mem d D:=(fn0_function_l K fn).input_mem_of_pairMember dv
    obtain ⟨T,_,dt⟩:=ff.2.2 d dd
    exact nested d T T' dt dt' v (law d T v dt dv)
  refine ⟨sub,?_⟩
  intro f g fx gx rel
  obtain ⟨A,au,rr⟩:=rel
  have subA:=ultra.1.1 A au
  have op d T (dt:Rd_entry_d d T F):M.mem o V:=cover d T dt o (all d T dt)
  have ffn:=fn0_function_l K ((secs' f).mp fx).1
  have gfn:=fn0_function_l K ((secs g).mp gx).1
  have hit d T (dt:Rd_entry_d d T F) (da:M.mem d A):
      ∃u,M.mem u T∧Rd_entry_d d u f:=by
    obtain ⟨u,v,fu,gv,uv⟩:=rr d da
    exact ⟨u,trans d T dt v ((secs g).mp gx |>.2 d T v dt gv) u uv,fu⟩
  obtainₛ (point) t,tf,tr:=⟪d ∈ D ↦ v ∈ V | (d∈A∧rd_entry0_sat_l(d,v,f))∨(d∉A∧v=o)⟫ using J
  case value =>
    intro d dd
    obtain ⟨T,_,dt⟩:=ff.2.2 d dd
    by_cases da:M.mem d A
    · obtain ⟨v,vt,dv⟩:=hit d T dt da
      exact ⟨v,cover d T dt v vt,.inl ⟨da,dv⟩,fun b h=>h.elim (fun h=>ffn.1.2 d v b dv h.2) (fun h=>(h.1 da).elim)⟩
    · exact ⟨o,op d T dt,.inr ⟨da,rfl⟩,fun b h=>h.elim (fun h=>(da h.1).elim) (fun h=>h.2.symm)⟩
  have tx:M.mem t X:=(secs t).mpr ⟨fn0_of_function_l K tf,fun d T v dt dv=>by
    rcases ((tr d v).mp dv).2 with ⟨da,df⟩|⟨_,vo⟩
    · obtain ⟨u,ut,du⟩:=hit d T dt da
      exact (ffn.1.2 d u v du df) ▸ ut
    · exact vo.symm ▸ all d T dt⟩
  refine ⟨t,tx,A,au,?_⟩
  intro d da
  obtain ⟨u,_,du⟩:=tf.2.2 d (subA d da)
  rcases ((tr d u).mp du).2 with ⟨_,fu⟩|⟨no,_⟩
  · exact ⟨u,fu,du⟩
  · exact (no da).elim

include Z in
theorem vp_direct_nested_stable {D U V F F' C X X' o Q Q' h h' B B':M.Domain}
    (ultra:Maximal_d (ℳ:=M) D U) (ff:M.IsSetFunctionFromTo J F D C)
    (secs:RelSectionSet D F V X) (secs':RelSectionSet D F' V X')
    (cover:∀d T,Rd_entry_d d T F→M.MemberSubset T V)
    (trans:∀d T,Rd_entry_d d T F→M.TransitiveSet T)
    (all:∀d T,Rd_entry_d d T F→M.mem o T)
    (nested:∀d T T',Rd_entry_d d T F→Rd_entry_d d T' F'→M.MemberSubset T T')
    (r:VpDirectRead U X Q h B) (s:VpDirectRead U X' Q' h' B'):
    M.MemberSubset B B'∧∀f a b,M.mem f X→VpDirectValue Q h f a→VpDirectValue Q' h' f b→a=b := by
  obtain ⟨sub,down⟩:=vp_direct_nested_sections Z ultra ff secs secs' cover trans all nested
  have stable:=vp_direct_subimage_stable Z r s (fun _ h=>h) sub
    (fun f g fx _ _=>⟨f,fx,relEq_refl Z ultra.1 (fn0_function_l K ((secs f).mp fx).1)⟩) down
  refine ⟨?_,stable⟩
  intro a ab
  obtain ⟨f,fx,fa⟩:=r.onto a ab
  obtain ⟨b,bb,fb⟩:=s.total f (sub f fx)
  exact (stable f a b fx fa fb).symm ▸ bb

#print axioms vp_direct_nested_sections
#print axioms vp_direct_nested_stable
end UltimateL.RouteCol

