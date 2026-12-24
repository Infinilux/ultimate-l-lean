import RouteADecoderDefs
/- Inside original project replace above line by import UltimateL_WoodinGHReadySyntaxTape. -/
namespace UltimateL.RouteAOriginal.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

theorem routeA_step_up {D T F H c : M.Domain} (sub : M.MemberSubset D T)
    (h : GhStepTape Z D F H c) : GhStepTape Z T F H c := by
  rcases h with ⟨b,a,h,pc⟩|no
  · exact .inl ⟨b,a,h,gh_pair_cert_up Z sub pc⟩
  · exact .inr no

theorem routeA_seq_up {D T w F c : M.Domain} (sub : M.MemberSubset D T)
    (tape : GhSeqTape Z D w F c) : GhSeqTape Z T w F c := by
  obtain ⟨n,b,H,hd,nw,fs,hs,rows,last,pc⟩ := tape
  refine ⟨n,b,H,sub H hd,nw,fs,hs,?_,routeA_step_up Z sub last,gh_pair_cert_up Z sub pc⟩
  intro i hin y iy
  obtain ⟨L,rs,st⟩ := rows i hin y iy
  exact ⟨L,rs,routeA_step_up Z sub st⟩

theorem routeA_node_up {D T c z : M.Domain} (sub : M.MemberSubset D T)
    (h : GhNodeTape Z D c z) : GhNodeTape Z T c z := by
  obtain ⟨k,p,i,j,t,kp,ij,pair1,pair2⟩ := h
  exact ⟨k,p,i,j,t,kp,ij,gh_pair_cert_up Z sub pair1,gh_pair_cert_up Z sub pair2⟩

theorem routeA_syntax_up {D T w a z : M.Domain} (sub : M.MemberSubset D T)
    (h : GhSyntaxTape Z D w a z) : GhSyntaxTape Z T w a z := by
  obtain ⟨n,F,k,G,c,nd,fd,gd,form,rs,rows,seq,pc⟩ := h
  refine ⟨n,F,k,G,c,sub n nd,sub F fd,sub G gd,form,rs,?_,routeA_seq_up Z sub seq,
    gh_pair_cert_up Z sub pc⟩
  intro r y ry
  obtain ⟨d,rd,h⟩ := rows r y ry
  exact ⟨d,rd,routeA_node_up Z sub h⟩

#print axioms routeA_step_up
#print axioms routeA_seq_up
#print axioms routeA_node_up
#print axioms routeA_syntax_up
end UltimateL.RouteAOriginal.RankMarker
