import ColumnLCFDProxyCompareLarge
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- LCFD 5.32 (7.3): collect the selected program rows over Btop.
The basis predicate is an actual fixed argument, not silently enlarged
to all reals in the local constructibility model. -/
set_predicate LCProxySelectedRow / lcProxySelectedRow_m (D c code r) in M using C,Z,I,Z.1 :=
  ⟪∃D0 ext w R θ A P a b t u extra B T Q J N G U Sel,
    kpair0_sat_l(D,D0,ext)∧LCProgramPacket(D0,w,R,θ,A,P,a,b,t,u,extra)∧
    LCSelectorMeta(ext,B,T,Q,J)∧c∈θ∧LCProxyCoding(w,R,A,c,P,a,b,t,u,N,G,U)∧
    LCSelectorCode(w,R,T,Q,J,code,Sel)∧r∈R∧∃y∈B,∃p∈R,
      rd_entry0_sat_l(y,p,Sel)∧rd_entry0_sat_l(p,r,U)⟫

include C in
theorem proxy_selected_row_read {D D0 ext w R θ A P a b t u extra B T Q J N G U Sel c code r:M.Domain}
    (hw:M.IsOmega w) (af:M.IsSetFunction I A)
    (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (md:LCSelectorMeta (M:=M) ext B T Q J)
    (ct:M.mem c θ)
    (pc:LCProxyCoding C w R A c P a b t u N G U)
    (sc:LCSelectorCode Z w R T Q J code Sel):
    LCProxySelectedRow C D c code r↔M.mem r R∧
      ∃y,M.mem y B∧∃p,M.mem p R∧Rd_entry_d y p Sel∧Rd_entry_d p r U:=by
  refine ⟨?_,fun ⟨rr,y,yb,p,pr,yp,ent⟩=>
    ⟨D0,ext,w,R,θ,A,P,a,b,t,u,extra,B,T,Q,J,N,G,U,Sel,pad,pkt,md,ct,pc,sc,rr,y,yb,p,pr,yp,ent⟩⟩
  rintro ⟨D0',ext',w',R',θ',A',P',a',b',t',u',extra',B',T',Q',J',N',G',U',Sel',pad',pkt',md',_,pc',sc',rr,y,yb,p,pr,yp,ent⟩
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pkt pkt'
  obtain ⟨rfl,rfl,rfl,rfl⟩:=selector_meta_unique C md md'
  obtain ⟨rfl,rfl,rfl⟩:=proxy_coding_unique C af pc pc'
  obtain rfl:=selector_code_unique Z hw sc sc'
  exact ⟨rr,y,yb,p,pr,yp,ent⟩

set_predicate LCProgramGoodTarget / lcProgramGoodTarget_m (R c G U A X) in M :=
  ⟪∀p,p∈X↔p∈R∧GhSafe(R,U,A,p)∧∀i∈c,GhMeets(R,G,U,p,i)⟫

include C in
theorem proxy_selected_safe_hit {D D0 ext w R θ A P a b t u extra B T Q J N G U Sel c code X target:M.Domain}
    (hw:M.IsOmega w) (af:M.IsSetFunction I A)
    (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (md:LCSelectorMeta (M:=M) ext B T Q J)
    (ct:M.mem c θ)
    (pc:LCProxyCoding C w R A c P a b t u N G U)
    (sc:LCSelectorCode Z w R T Q J code Sel)
    (sf:M.IsSetFunctionFromTo I Sel R R)
    (bs:M.MemberSubset B R) (bn:∃y,M.mem y B)
    (tgt:LCProgramGoodTarget (M:=M) R c G U target X)
    (hits:∀y,M.mem y B→∀p,Rd_entry_d y p Sel→M.mem p X):
    (∀r,LCProxySelectedRow C D c code r→M.mem r target)∧
    ∀i,M.mem i c→∃r,M.mem r R∧Rd_entry_d r i G∧LCProxySelectedRow C D c code r:=by
  have read r:=proxy_selected_row_read C hw af pad pkt md ct pc sc (r:=r)
  refine ⟨?_,?_⟩
  · intro r hr
    obtain ⟨rr,y,yb,p,pr,yp,ent⟩:=(read r).mp hr
    exact ((tgt p).mp (hits y yb p yp)).2.1 r rr ent
  · intro i ic
    obtain ⟨y,yb⟩:=bn
    obtain ⟨p,pr,yp⟩:=sf.2.2 y (bs y yb)
    obtain ⟨r,rr,ent,ri⟩:=((tgt p).mp (hits y yb p yp)).2.2 i ic
    exact ⟨r,rr,ri,(read r).mpr ⟨rr,y,yb,p,pr,yp,ent⟩⟩

#print axioms proxy_selected_row_read
#print axioms proxy_selected_safe_hit
end UltimateL.RouteCol.LCFD
