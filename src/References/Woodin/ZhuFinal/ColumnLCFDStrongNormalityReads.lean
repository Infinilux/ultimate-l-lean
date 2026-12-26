import ColumnLCFDStrongNormalityQueries
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include C in
theorem proxy_fibre_typed {D D0 ext w R θ A P a b t u extra c e α r:M.Domain}
    (pad:KPair_d M D D0 ext) (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (h:LCProxyFibreMember C D c e α r):M.mem r R:=by
  obtain ⟨sel,D0',ext',w',R',θ',A',P',a',b',t',u',extra',F',G',U',pad',pkt',ct',ac,rr,pc',ra⟩:=h
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pkt pkt'
  exact rr

theorem proxy_fibre_set_exists {D D0 ext w R θ A P a b t u extra c e α:M.Domain}
    (pad:KPair_d M D D0 ext) (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra):
    ∃Q,LCProxyFibreSet C D c e α Q∧M.MemberSubset Q R:=by
  obtainₛ Q,qr:=⟪r∈R | LCProxyFibreMember(D,c,e,α,r)⟫
  exact ⟨Q,fun r=>(qr r).trans ⟨And.right,fun h=>⟨proxy_fibre_typed C pad pkt h,h⟩⟩,fun r rq=>((qr r).mp rq).1⟩

theorem proxy_past_set_exists {D D0 ext w R θ A P a b t u extra H h Good eη e:M.Domain}
    (pad:KPair_d M D D0 ext) (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra):
    ∃Past,LCProxyPastSet C D H h Good eη e Past∧M.MemberSubset Past R:=by
  obtainₛ B,br:=⟪r∈R | LCProxyEarlierTail(D,H,h,Good,eη,e,r)⟫
  refine ⟨B,fun r=>(br r).trans ⟨And.right,fun h=>⟨?_,h⟩⟩,fun r rb=>((br r).mp rb).1⟩
  obtain ⟨j,a,c,g,η,α,prior,ag,ga,et,al,ge,mem⟩:=h
  exact proxy_fibre_typed C pad pkt mem

include C in
theorem proxy_prior_stage {φ:UnarySchema 3} {D θ R w Ar J j a c:M.Domain}
    (T:FixedReflection C φ D θ R w Ar J)
    (_jj:M.mem j T.len) (s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ j)
    (at':M.mem a θ):
    LCProxyPriorClock (M:=M) T.H j a c↔a=s.a∧c=s.c:=by
  refine ⟨?_,fun h=>by obtain ⟨rfl,rfl⟩:=h;exact ⟨s.e,s.U,s.pre,s.at',s.prev,s.clock⟩⟩
  rintro ⟨fin,U,pre,atp,pr,clock⟩
  obtain ⟨_,ce,_⟩:=stamped_at_unique C T.hf.1 atp s.at'
  have preEq:=vp_graph_eq_of_read Z pr.1 s.prev.1 (fun i y=>(pr.2 i y).trans (s.prev.2 i y).symm)
  exact ⟨clock_compare C T.oθ at' s.aθ (preEq ▸ clock) s.clock,ce⟩

include C in
theorem proxy_prior_prefix {φ:UnarySchema 3} {D θ R w Ar J i j a c:M.Domain}
    (T:FixedReflection C φ D θ R w Ar J)
    (s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i):
    LCProxyPriorClock (M:=M) s.pre j a c↔M.mem j i∧LCProxyPriorClock (M:=M) T.H j a c:=by
  refine ⟨?_,?_⟩
  · rintro ⟨fin,U,pre,⟨v,jv,row⟩,pr,clock⟩
    obtain ⟨ji,jvH⟩:=(s.prev.2 j v).mp jv
    have rr:VpGrowRestriction (M:=M) pre T.H j:=by
      refine ⟨pr.1,fun k y=>(pr.2 k y).trans ?_⟩
      refine ⟨fun ⟨kj,ky⟩=>⟨kj,((s.prev.2 k y).mp ky).2⟩,fun ⟨kj,ky⟩=>?_⟩
      have ki: M.mem k i:= (T.oθ.mem (T.oθ.transitive T.len T.lt i (s.at'.elim (fun v h=>T.hf.input_mem_of_pairMember h.1)))).transitive j ji k kj
      exact ⟨kj,(s.prev.2 k y).mpr ⟨ki,ky⟩⟩
    exact ⟨ji,fin,U,pre,⟨v,jvH,row⟩,rr,clock⟩
  · rintro ⟨ji,fin,U,pre,⟨v,jv,row⟩,pr,clock⟩
    have rr:VpGrowRestriction (M:=M) pre s.pre j:=by
      refine ⟨pr.1,fun k y=>(pr.2 k y).trans ?_⟩
      refine ⟨fun ⟨kj,ky⟩=>?_,fun ⟨kj,ky⟩=>⟨kj,((s.prev.2 k y).mp ky).2⟩⟩
      have ki: M.mem k i:= (T.oθ.mem (T.oθ.transitive T.len T.lt i (s.at'.elim (fun v h=>T.hf.input_mem_of_pairMember h.1)))).transitive j ji k kj
      exact ⟨kj,(s.prev.2 k y).mpr ⟨ki,ky⟩⟩
    exact ⟨fin,U,pre,⟨v,(s.prev.2 j v).mpr ⟨ji,jv⟩,row⟩,rr,clock⟩

#print axioms proxy_fibre_set_exists
#print axioms proxy_past_set_exists
#print axioms proxy_prior_stage
#print axioms proxy_prior_prefix
end UltimateL.RouteCol.LCFD
