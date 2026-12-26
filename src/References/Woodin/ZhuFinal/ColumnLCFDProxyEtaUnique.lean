import ColumnLCFDStrongFirstLarge
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include C in
theorem proxy_code_rank_unique_native {D D0 ext w R θ A P a b t u extra B T Qf Jf c code i j:M.Domain}
    (real:Baire_d I w R) (finite:Fseq_space_d I w w T)
    (af:M.IsSetFunction I A)
    (rows:∀e N,Rd_entry_d e N A→(∃v,M.mem v e)→M.IsSetFunctionFromTo I N R e∧M.IsSetSurjectiveOnto I N R e)
    (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (md:LCSelectorMeta (M:=M) ext B T Qf Jf)
    (bs:M.MemberSubset B R) (bn:∃y,M.mem y B)
    (ct:M.mem c θ)
    (l:LCProxyCodeRank C D c code i) (r:LCProxyCodeRank C D c code j):i=j:=by
  obtain ⟨D0',ext',w',R',θ',A',P',a',b',t',u',extra',B',T',Qf',Jf',N,Sel,pad',pkt',md',_,ic,cn,sc,hit⟩:=l
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pkt pkt'
  obtain ⟨rfl,rfl,rfl,rfl⟩:=selector_meta_unique C md md'
  have nf:=(rows c N cn ⟨i,ic⟩).1.1
  obtain ⟨F,pc,selector⟩:=sc
  obtain ⟨V,ff,fs⟩:=pc.2.1.1
  obtain ⟨Sel',sf,sel⟩:=canon_selector_total Z real finite ff fs
  obtain rfl:=canon_selector_unique Z real.1 selector sel
  exact proxy_code_rank_unique C real.1 af pad pkt md ct cn ⟨F,pc,selector⟩ nf sf bs bn
    ⟨D0,ext,w,R,θ,A,P,a,b,t,u,extra,B,T,Qf,Jf,N,Sel,pad,pkt,md,ct,ic,cn,⟨F,pc,selector⟩,hit⟩ r

include C in
theorem proxy_eta_unique_native {D D0 ext w R θ A P a b t u extra Ar J idx z o B T Qf Jf c code i j:M.Domain}
    (real:Baire_d I w R) (finite:Fseq_space_d I w w T)
    (af:M.IsSetFunction I A)
    (rows:∀e N,Rd_entry_d e N A→(∃v,M.mem v e)→M.IsSetFunctionFromTo I N R e∧M.IsSetSurjectiveOnto I N R e)
    (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (md:LCSelectorMeta (M:=M) ext B T Qf Jf) (bs:M.MemberSubset B R) (bn:∃y,M.mem y B)
    (ne:z≠o) (ct:M.mem c θ)
    (l:LCProxyEtaRank C D c code i) (r:LCProxyEtaRank C D c code j):i=j:=by
  obtain ⟨D0',ext',w',R',θ',A',P',a',b',t',u',extra',Ar',J',idx',z',o',k,kr,f,fr,pad',pkt',ar',cr,_,spl,left⟩:=l
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pkt pkt'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=gx_arithmetic_unique C arith ar'
  have right:=(proxy_eta_read C real pad pkt arith ct cr kr fr spl (i:=j)).mp r
  rcases left with ⟨mz,eq⟩|⟨mo,ri⟩
  · rcases right with ⟨_,eq'⟩|⟨mo,_⟩
    · exact (Z.1.eq_of_same_members _ _ eq).trans (Z.1.eq_of_same_members _ _ eq').symm
    · exact (ne (((real.2 k).mp kr).1.2 z z o mz mo)).elim
  · rcases right with ⟨mz,_⟩|⟨_,rj⟩
    · exact (ne (((real.2 k).mp kr).1.2 z z o mz mo)).elim
    · exact proxy_code_rank_unique_native C real finite af rows pad pkt md bs bn ct ri rj

#print axioms proxy_code_rank_unique_native
#print axioms proxy_eta_unique_native
end UltimateL.RouteCol.LCFD
