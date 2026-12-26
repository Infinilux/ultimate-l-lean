import ColumnLCFDProxyClockSection
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include C in
theorem proxy_eta_read {D D0 ext w R θ A P a b t u extra Ar J idx z o c code k f i:M.Domain}
    (real:Baire_d I w R)
    (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (ct:M.mem c θ) (cr:M.mem code R) (kr:M.mem k R) (fr:M.mem f R)
    (split:GhSplit Z w code k f):
    LCProxyEtaRank C D c code i↔
      (Rd_entry_d z z k∧M.SameMembers i c)∨(Rd_entry_d z o k∧LCProxyCodeRank C D c f i):=by
  refine ⟨?_,fun h=>⟨D0,ext,w,R,θ,A,P,a,b,t,u,extra,Ar,J,idx,z,o,k,kr,f,fr,pad,pkt,arith,cr,ct,split,h⟩⟩
  rintro ⟨D0',ext',w',R',θ',A',P',a',b',t',u',extra',Ar',J',idx',z',o',k',_,f',_,pad',pkt',ar',_,_,sp',h⟩
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pkt pkt'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=gx_arithmetic_unique C arith ar'
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 split sp'
  exact h

include C in
theorem proxy_eta_full_read {D D0 ext w R θ A P a b t u extra Ar J idx z o c code k f i:M.Domain}
    (real:Baire_d I w R)
    (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (ct:M.mem c θ) (cr:M.mem code R) (kr:M.mem k R) (fr:M.mem f R)
    (split:GhSplit Z w code k f) (mark:Rd_entry_d z z k) (ne:z≠o):
    LCProxyEtaRank C D c code i↔i=c:=by
  refine (proxy_eta_read C real pad pkt arith ct cr kr fr split).trans ⟨?_,fun eq=>.inl ⟨mark,eq ▸ fun _=>Iff.rfl⟩⟩
  rintro (⟨_,eq⟩|⟨bad,_⟩)
  · exact Z.1.eq_of_same_members _ _ eq
  · exact (ne (((real.2 k).mp kr).1.2 z z o mark bad)).elim

include C in
theorem proxy_eta_proper_read {D D0 ext w R θ A P a b t u extra Ar J idx z o c code k f i:M.Domain}
    (real:Baire_d I w R)
    (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (ct:M.mem c θ) (cr:M.mem code R) (kr:M.mem k R) (fr:M.mem f R)
    (split:GhSplit Z w code k f) (mark:Rd_entry_d z o k) (ne:z≠o):
    LCProxyEtaRank C D c code i↔LCProxyCodeRank C D c f i:=by
  refine (proxy_eta_read C real pad pkt arith ct cr kr fr split).trans ⟨?_,fun h=>.inr ⟨mark,h⟩⟩
  rintro (⟨bad,_⟩|⟨_,h⟩)
  · exact (ne (((real.2 k).mp kr).1.2 z z o bad mark)).elim
  · exact h

set_predicate LCProxyPairTest / lcProxyPairTest_m (D c r) in M using C,Z,I,Z.1 :=
  ⟪∃D0 ext w R θ A P a b t u extra Ar J idx z o,∃k∈R,∃p∈R,∃f∈R,∃g∈R,∃i j,
    kpair0_sat_l(D,D0,ext)∧LCProgramPacket(D0,w,R,θ,A,P,a,b,t,u,extra)∧
    LCGXArithmetic(extra,Ar,J,idx,z,o)∧GhSplit(w,r,k,p)∧GhSplit(w,p,f,g)∧
    LCProxyCodeRank(D,c,f,i)∧LCProxyCodeRank(D,c,g,j)∧
      ((rd_entry0_sat_l(z,z,k)∧i=j)∨(rd_entry0_sat_l(z,o,k)∧i∈j))⟫

noncomputable def proxy_rank_less_formula:Formula 1 4:=lcProxyPairTest_m (.bound 3) (.bound 2) .newest
theorem proxy_rank_less_closed:proxy_rank_less_formula.FreeClosed:=lcProxyPairTest_m_freeClosed _ _ _ rfl rfl rfl

include C in
theorem proxy_pair_read {D D0 ext w R θ A P a b t u extra Ar J idx z o c r k p f g H:M.Domain}
    (real:Baire_d I w R)
    (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (kr:M.mem k R) (pr:M.mem p R) (fr:M.mem f R) (gr:M.mem g R)
    (s1:GhSplit Z w r k p) (s2:GhSplit Z w p f g):
    Formula.satisfies (⟨fun i=>[r,H,c,D].get i,fun _=>D⟩:Env M 4) proxy_rank_less_formula↔
    ∃i j,LCProxyCodeRank C D c f i∧LCProxyCodeRank C D c g j∧
      ((Rd_entry_d z z k∧M.SameMembers i j)∨(Rd_entry_d z o k∧M.mem i j)):=by
  have read:Formula.satisfies (⟨fun i=>[r,H,c,D].get i,fun _=>D⟩:Env M 4) proxy_rank_less_formula↔LCProxyPairTest C D c r:=by
    simp only [proxy_rank_less_formula,lcProxyPairTest_sat_l C];rfl
  refine read.trans ⟨?_,fun ⟨i,j,rank1,rank2,cmp⟩=>
    ⟨D0,ext,w,R,θ,A,P,a,b,t,u,extra,Ar,J,idx,z,o,k,kr,p,pr,f,fr,g,gr,i,j,pad,pkt,arith,s1,s2,rank1,rank2,cmp⟩⟩
  rintro ⟨D0',ext',w',R',θ',A',P',a',b',t',u',extra',Ar',J',idx',z',o',k',_,p',_,f',_,g',_,i,j,pad',pkt',ar',s1',s2',rank1,rank2,cmp⟩
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pkt pkt'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=gx_arithmetic_unique C arith ar'
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 s1 s1'
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 s2 s2'
  exact ⟨i,j,rank1,rank2,cmp⟩

#print axioms proxy_eta_read
#print axioms proxy_eta_full_read
#print axioms proxy_eta_proper_read
#print axioms proxy_pair_read
end UltimateL.RouteCol.LCFD
