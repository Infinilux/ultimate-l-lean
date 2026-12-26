import ColumnLCFDTailGrid
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include C in
theorem tail_last_exact {D D0 ext w R θ A Resp a b t u extra H c h Good eη e e1 α η Past Q:M.Domain}
    (pad:KPair_d M D D0 ext) (pkt:LCProgramPacket (M:=M) D0 w R θ A Resp a b t u extra)
    (eta:LCProxyEtaRank C D c eη η) (euniq:∀η',LCProxyEtaRank C D c eη η'→η'=η)
    (past:LCProxyPastSet C D H h Good eη e Past) (fib:LCProxyFibreSet C D c e α Q):
    LCProxyTailLast C D H c h Good eη e e1 α↔M.mem α η∧¬LCTailHit C w R Past Q Resp a b t u e1∧
      ∀β,M.mem β η→M.mem α β→∃Q',LCProxyFibreSet C D c e β Q'∧LCTailHit C w R Past Q' Resp a b t u e1:=by
  refine ⟨?_,fun h=>⟨D0,ext,w,R,θ,A,Resp,a,b,t,u,extra,Past,Q,η,pad,pkt,eta,h.1,past,fib,h.2.1,h.2.2⟩⟩
  rintro ⟨D0',ext',w',R',θ',A',Resp',a',b',t',u',extra',Past',Q',η',pad',pkt',et',ae,pst',fb',miss,all⟩
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pkt pkt'
  obtain rfl:=euniq η' et'
  obtain rfl:=Z.1.eq_of_same_members _ _ fun r=>(past r).trans (pst' r).symm
  obtain rfl:=Z.1.eq_of_same_members _ _ fun r=>(fib r).trans (fb' r).symm
  exact ⟨ae,miss,all⟩

include C in
theorem tail_last_unique {D D0 ext w R θ A Resp a b t u extra H c h Good eη e e1 α β η:M.Domain}
    (pad:KPair_d M D D0 ext) (pkt:LCProgramPacket (M:=M) D0 w R θ A Resp a b t u extra)
    (oη:M.IsOrdinal η) (eta:LCProxyEtaRank C D c eη η) (euniq:∀η',LCProxyEtaRank C D c eη η'→η'=η)
    (l:LCProxyTailLast C D H c h Good eη e e1 α) (r:LCProxyTailLast C D H c h Good eη e e1 β):α=β:=by
  obtain ⟨Past,past,_⟩:=proxy_past_set_exists C (H:=H) (h:=h) (Good:=Good) (eη:=eη) (e:=e) pad pkt
  obtain ⟨Qa,fa,_⟩:=proxy_fibre_set_exists C (c:=c) (e:=e) (α:=α) pad pkt
  obtain ⟨Qb,fb,_⟩:=proxy_fibre_set_exists C (c:=c) (e:=e) (α:=β) pad pkt
  obtain ⟨ae,missA,allA⟩:=(tail_last_exact C pad pkt eta euniq past fa).mp l
  obtain ⟨be,missB,allB⟩:=(tail_last_exact C pad pkt eta euniq past fb).mp r
  rcases oη.wellOrder.linear.compare α ae β be with eq|ab|ba
  · exact Z.1.eq_of_same_members _ _ eq
  · obtain ⟨Q,fq,hit⟩:=allA β be ab
    obtain rfl:=Z.1.eq_of_same_members _ _ fun r=>(fb r).trans (fq r).symm
    exact (missB hit).elim
  · obtain ⟨Q,fq,hit⟩:=allB α ae ba
    obtain rfl:=Z.1.eq_of_same_members _ _ fun r=>(fa r).trans (fq r).symm
    exact (missA hit).elim

include C in
theorem claimC_missing_read {D D0 ext w R θ A Resp a b t u extra H c h Good v eη e e1 q κ E2:M.Domain}
    (real:Baire_d I w R) (pad:KPair_d M D D0 ext)
    (pack:LCProgramPacket (M:=M) D0 w R θ A Resp a b t u extra)
    (er:M.mem e R) (etar:M.mem eη R) (e1r:M.mem e1 R) (qr:M.mem q R)
    (spl:GhSplit Z w v eη q) (spl':GhSplit Z w q e e1):
    claimC_missing_schema.denote (⟨fun i=>[κ,c,v,extra,H,D,Good,E2].get i,fun _=>D⟩:Env M 8) h↔
      ¬∃α,LCProxyTailLast C D H c h Good eη e e1 α:=by
  have read:claimC_missing_schema.denote (⟨fun i=>[κ,c,v,extra,H,D,Good,E2].get i,fun _=>D⟩:Env M 8) h↔LCProxyClaimCMissing C D H c h Good v:=by
    simp only [claimC_missing_schema,schema_eval,lcProxyClaimCMissing_sat_l C];rfl
  refine read.trans ⟨?_,fun h=>⟨D0,ext,w,R,θ,A,Resp,a,b,t,u,extra,eη,etar,e,er,e1,e1r,q,qr,pad,pack,spl,spl',h⟩⟩
  rintro ⟨D0',ext',w',R',θ',A',Resp',a',b',t',u',extra',eta',_,e',_,e1',_,q',_,pad',pack',spl0,spl1,h⟩
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pack pack'
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 spl spl0
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 spl' spl1
  exact h

include C in
theorem claimC_read_read {D D0 ext w R θ A Resp a b t u extra H c h Good v eη e e1 fc q r κ E2:M.Domain}
    (real:Baire_d I w R) (pad:KPair_d M D D0 ext)
    (pack:LCProgramPacket (M:=M) D0 w R θ A Resp a b t u extra)
    (er:M.mem e R) (etar:M.mem eη R) (e1r:M.mem e1 R) (fcr:M.mem fc R) (qr:M.mem q R) (rr:M.mem r R)
    (spl:GhSplit Z w v eη q) (spl':GhSplit Z w q e r) (spl'':GhSplit Z w r e1 fc):
    claimC_read_schema.denote (⟨fun i=>[κ,c,v,extra,H,D,Good,E2].get i,fun _=>D⟩:Env M 8) h↔
      ∃α,LCProxyTailLast C D H c h Good eη e e1 α∧LCProxyCodeRank C D c fc α:=by
  have read:claimC_read_schema.denote (⟨fun i=>[κ,c,v,extra,H,D,Good,E2].get i,fun _=>D⟩:Env M 8) h↔LCProxyClaimCRead C D H c h Good v:=by
    simp only [claimC_read_schema,schema_eval,lcProxyClaimCRead_sat_l C];rfl
  refine read.trans ⟨?_,fun h=>⟨D0,ext,w,R,θ,A,Resp,a,b,t,u,extra,eη,etar,e,er,e1,e1r,fc,fcr,q,qr,r,rr,pad,pack,spl,spl',spl'',h⟩⟩
  rintro ⟨D0',ext',w',R',θ',A',Resp',a',b',t',u',extra',eta',_,e',_,e1',_,fc',_,q',_,r',_,pad',pack',s0,s1,s2,h⟩
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pack pack'
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 spl s0
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 spl' s1
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 spl'' s2
  exact h

#print axioms tail_last_exact
#print axioms tail_last_unique
#print axioms claimC_missing_read
#print axioms claimC_read_read
end UltimateL.RouteCol.LCFD
