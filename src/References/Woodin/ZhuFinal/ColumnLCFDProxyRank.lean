import ColumnLCFDPrecode
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCSelectorMeta / lcSelectorMeta_m (ext B T Q J) in M :=
  ⟪∃v u,kpair0_sat_l(ext,B,v)∧kpair0_sat_l(v,T,u)∧kpair0_sat_l(u,Q,J)⟫

include C in
theorem selector_meta_exists (B T Q J:M.Domain):∃ext,LCSelectorMeta (M:=M) ext B T Q J:=by
  obtain ⟨u,up⟩:=I.total Q J
  obtain ⟨v,vp⟩:=I.total T u
  obtain ⟨ext,ep⟩:=I.total B v
  exact ⟨ext,v,u,ep,vp,up⟩

include C in
theorem selector_meta_unique {ext B T Q J B' T' Q' J':M.Domain}
    (l:LCSelectorMeta (M:=M) ext B T Q J)
    (r:LCSelectorMeta (M:=M) ext B' T' Q' J'):
    B=B'∧T=T'∧Q=Q'∧J=J':=by
  obtain ⟨v,u,ep,vp,up⟩:=l
  obtain ⟨v',u',ep',vp',up'⟩:=r
  obtain ⟨rfl,rfl⟩:=I.injective ep ep'
  obtain ⟨rfl,rfl⟩:=I.injective vp vp'
  exact ⟨rfl,rfl,I.injective up up'⟩

set_predicate LCProxyCodeRank / lcProxyCodeRank_m (D c code i) in M using C,Z,I,Z.1 :=
  ⟪∃D0 ext w R θ A P a b t u extra B T Q J N G,
    kpair0_sat_l(D,D0,ext)∧LCProgramPacket(D0,w,R,θ,A,P,a,b,t,u,extra)∧
    LCSelectorMeta(ext,B,T,Q,J)∧c∈θ∧i∈c∧rd_entry0_sat_l(c,N,A)∧
    LCSelectorCode(w,R,T,Q,J,code,G)∧
    ∀y∈B,∀v,rd_entry0_sat_l(y,v,G)→rd_entry0_sat_l(v,i,N)⟫

set_predicate LCProxyEtaRank / lcProxyEtaRank_m (D c code i) in M using C,Z,I,Z.1 :=
  ⟪∃D0 ext w R θ A P a b t u extra Ar J idx z o,∃k∈R,∃f∈R,
    kpair0_sat_l(D,D0,ext)∧LCProgramPacket(D0,w,R,θ,A,P,a,b,t,u,extra)∧
    LCGXArithmetic(extra,Ar,J,idx,z,o)∧code∈R∧c∈θ∧GhSplit(w,code,k,f)∧
      ((rd_entry0_sat_l(z,z,k)∧i=c)∨(rd_entry0_sat_l(z,o,k)∧LCProxyCodeRank(D,c,f,i)))⟫

include C in
theorem proxy_code_rank_read {D D0 ext w R θ A P a b t u extra B T Q J N G c code i:M.Domain}
    (hw:M.IsOmega w) (af:M.IsSetFunction I A)
    (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (md:LCSelectorMeta (M:=M) ext B T Q J)
    (ct:M.mem c θ) (cn:Rd_entry_d c N A)
    (sc:LCSelectorCode Z w R T Q J code G):
    LCProxyCodeRank C D c code i↔M.mem i c∧∀y,M.mem y B→∀v,Rd_entry_d y v G→Rd_entry_d v i N:=by
  refine ⟨?_,fun ⟨ic,rows⟩=>⟨D0,ext,w,R,θ,A,P,a,b,t,u,extra,B,T,Q,J,N,G,pad,pkt,md,ct,ic,cn,sc,rows⟩⟩
  rintro ⟨D0',ext',w',R',θ',A',P',a',b',t',u',extra',B',T',Q',J',N',G',pad',pkt',md',_,ic,cn',sc',rows⟩
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pkt pkt'
  obtain ⟨rfl,rfl,rfl,rfl⟩:=selector_meta_unique C md md'
  obtain rfl:=af.2 c N N' cn cn'
  obtain rfl:=selector_code_unique Z hw sc sc'
  exact ⟨ic,rows⟩

include C in
theorem proxy_code_rank_unique {D D0 ext w R θ A P a b t u extra B T Q J N G c code i j:M.Domain}
    (hw:M.IsOmega w) (af:M.IsSetFunction I A)
    (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (md:LCSelectorMeta (M:=M) ext B T Q J)
    (ct:M.mem c θ) (cn:Rd_entry_d c N A)
    (sc:LCSelectorCode Z w R T Q J code G)
    (nf:M.IsSetFunction I N)
    (gf:M.IsSetFunctionFromTo I G R R)
    (bs:M.MemberSubset B R) (bn:∃y,M.mem y B)
    (l:LCProxyCodeRank C D c code i) (r:LCProxyCodeRank C D c code j):i=j:=by
  obtain ⟨y,yb⟩:=bn
  obtain ⟨v,_,yv⟩:=gf.2.2 y (bs y yb)
  exact nf.2 v i j (((proxy_code_rank_read C hw af pad pkt md ct cn sc).mp l).2 y yb v yv)
    (((proxy_code_rank_read C hw af pad pkt md ct cn sc).mp r).2 y yb v yv)

#print axioms selector_meta_exists
#print axioms selector_meta_unique
#print axioms proxy_code_rank_read
#print axioms proxy_code_rank_unique
end UltimateL.RouteCol.LCFD
