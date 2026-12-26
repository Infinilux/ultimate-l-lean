import ColumnLCFDSelectedCoverage
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCAboveSet / lcAboveSet_m (D H len Clock fc g E) in M using C,Z,I,Z.1 :=
  ⟪∀j,j∈E↔j∈len∧∃a e c U β val,
    rd_entry0_sat_l(j,a,Clock)∧LCAt(H,j,e,c,U)∧
    LCProxyCodeRank(D,c,fc,β)∧rd_entry0_sat_l(a,val,g)∧β∈val⟫

theorem above_set_exists (D H len Clock fc g:M.Domain):
    ∃E,LCAboveSet C D H len Clock fc g E:=by
  obtainₛ E,er:=⟪j∈len | ∃a e c U β val,rd_entry0_sat_l(j,a,Clock)∧LCAt(H,j,e,c,U)∧
    LCProxyCodeRank(D,c,fc,β)∧rd_entry0_sat_l(a,val,g)∧β∈val⟫
  exact ⟨E,er⟩

set_predicate LCProxyRangeRank / lcProxyRangeRank_m (D c fc α x) in M using C,Z,I,Z.1 :=
  ⟪LCProxyCodeRank(D,c,fc,α)∧∃D0 ext w R θ A P a b t u extra B T Qf Jf Sel,
    kpair0_sat_l(D,D0,ext)∧LCProgramPacket(D0,w,R,θ,A,P,a,b,t,u,extra)∧LCSelectorMeta(ext,B,T,Qf,Jf)∧
    LCSelectorCode(w,R,T,Qf,Jf,fc,Sel)∧x∈R∧∃y∈B,rd_entry0_sat_l(y,x,Sel)⟫

include C in
theorem proxy_range_rank_read {D D0 ext w R θ A P a b t u extra B T Qf Jf Sel c fc α x:M.Domain}
    (hw:M.IsOmega w)
    (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (md:LCSelectorMeta (M:=M) ext B T Qf Jf)
    (sc:LCSelectorCode Z w R T Qf Jf fc Sel):
    LCProxyRangeRank C D c fc α x↔LCProxyCodeRank C D c fc α∧M.mem x R∧
      ∃y,M.mem y B∧Rd_entry_d y x Sel:=by
  refine ⟨?_,fun ⟨rank,xr,y,yb,yx⟩=>
    ⟨rank,D0,ext,w,R,θ,A,P,a,b,t,u,extra,B,T,Qf,Jf,Sel,pad,pkt,md,sc,xr,y,yb,yx⟩⟩
  rintro ⟨rank,D0',ext',w',R',θ',A',P',a',b',t',u',extra',B',T',Qf',Jf',Sel',pad',pkt',md',sc',xr,y,yb,yx⟩
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pkt pkt'
  obtain ⟨rfl,rfl,rfl,rfl⟩:=selector_meta_unique C md md'
  obtain rfl:=selector_code_unique Z hw sc sc'
  exact ⟨rank,xr,y,yb,yx⟩

set_predicate LCStrongRow / lcStrongRow_m (D Q H len Clock c g eta r) in M using C,Z,I,Z.1 :=
  ⟪∃D0 ext w R θ A P a b t u extra Ar J idx z o B T Qf Jf N G U,
    kpair0_sat_l(D,D0,ext)∧LCProgramPacket(D0,w,R,θ,A,P,a,b,t,u,extra)∧
    LCGXArithmetic(extra,Ar,J,idx,z,o)∧LCSelectorMeta(ext,B,T,Qf,Jf)∧
    c∈θ∧LCProxyCoding(w,R,A,c,P,a,b,t,u,N,G,U)∧r∈R∧
    ∃x∈R,∃v∈R,∃fc∈R,∃scode∈R,∃i∈c,GhSplit(w,r,x,v)∧GhSplit(w,v,fc,scode)∧
      rd_entry0_sat_l(r,i,G)∧
      ((i∈eta∧LCProxyRangeRank(D,c,fc,i,x)∧∃E,LCAboveSet(D,H,len,Clock,fc,g,E)∧
        LCGXWitnessCode(w,R,Ar,J,Q,H,c,len,T,idx,z,o,E,scode))∨
       (i∉eta∧LCGXWitnessCode(w,R,Ar,J,Q,H,c,len,T,idx,z,o,len,scode)))⟫

/-- The target omits the syntactic adjective "good" but retains
the actual comparison-game winner and generator range. These are
exactly the data used by the disjointness proof. -/
set_predicate LCStrongTarget / lcStrongTarget_m (D Q H len Clock c g eta A) in M using C,Z,I,Z.1 :=
  ⟪∀r,r∈A↔LCStrongRow(D,Q,H,len,Clock,c,g,eta,r)⟫

include C in
theorem strong_row_read {D D0 ext w R θ A P a b t u extra Ar J idx z o B T Qf Jf N G U
    Q H len Clock c g eta r:M.Domain}
    (af:M.IsSetFunction I A) (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (md:LCSelectorMeta (M:=M) ext B T Qf Jf)
    (ct:M.mem c θ) (pc:LCProxyCoding C w R A c P a b t u N G U):
    LCStrongRow C D Q H len Clock c g eta r↔
    M.mem r R∧∃x,M.mem x R∧∃v,M.mem v R∧∃fc,M.mem fc R∧∃scode,M.mem scode R∧
      ∃i,M.mem i c∧GhSplit Z w r x v∧GhSplit Z w v fc scode∧Rd_entry_d r i G∧
      ((M.mem i eta∧LCProxyRangeRank C D c fc i x∧∃E,LCAboveSet C D H len Clock fc g E∧
        LCGXWitnessCode C w R Ar J Q H c len T idx z o E scode)∨
       (¬M.mem i eta∧LCGXWitnessCode C w R Ar J Q H c len T idx z o len scode)):=by
  refine ⟨?_,fun ⟨rr,rest⟩=>⟨D0,ext,w,R,θ,A,P,a,b,t,u,extra,Ar,J,idx,z,o,B,T,Qf,Jf,N,G,U,
    pad,pkt,arith,md,ct,pc,rr,rest⟩⟩
  rintro ⟨D0',ext',w',R',θ',A',P',a',b',t',u',extra',Ar',J',idx',z',o',B',T',Qf',Jf',N',G',U',
    pad',pkt',ar',md',_,pc',rr,rest⟩
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pkt pkt'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=gx_arithmetic_unique C arith ar'
  obtain ⟨rfl,rfl,rfl,rfl⟩:=selector_meta_unique C md md'
  obtain ⟨rfl,rfl,rfl⟩:=proxy_coding_unique C af pc pc'
  exact ⟨rr,rest⟩

#print axioms above_set_exists
#print axioms proxy_range_rank_read
#print axioms strong_row_read
end UltimateL.RouteCol.LCFD
