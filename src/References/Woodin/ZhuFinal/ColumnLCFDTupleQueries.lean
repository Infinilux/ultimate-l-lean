import ColumnLCFDTupleCode
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- All comparisons between two countable ordinal vectors are coded
    by the TWO actual natural-valued Boolean tables. -/
set_predicate LCTupleDiagram / lcTupleDiagram_m (w Ar J z F G eq lt) in M :=
  ⟪∀i∈w,∀j∈w,∀p k α β,kpair0_sat_l(p,i,j)→rd_entry0_sat_l(p,k,J)→
    rd_entry0_sat_l(i,α,F)→rd_entry0_sat_l(j,β,G)→
      ((rd_entry0_sat_l(k,z,eq)↔α=β)∧(rd_entry0_sat_l(k,z,lt)↔α∈β))⟫
set_predicate LCTupleCompareQuery / lcTupleCompareQuery_m (Dhat c u) in M using C,Z,I,Z.1 :=
  ⟪∃D Ttarget D0 ext w R θ A P a b t v extra Ar J idx z o,
    kpair0_sat_l(Dhat,D,Ttarget)∧kpair0_sat_l(D,D0,ext)∧
    LCProgramPacket(D0,w,R,θ,A,P,a,b,t,v,extra)∧LCGXArithmetic(extra,Ar,J,idx,z,o)∧
    ∃f∈R,∃g∈R,∃eq∈R,∃lt∈R,∃r∈R,∃s∈R,
    GhSplit(w,u,f,r)∧GhSplit(w,r,g,s)∧GhSplit(w,s,eq,lt)∧
      ∃F G,LCTupleRank(D,c,f,F)∧LCTupleRank(D,c,g,G)∧LCTupleDiagram(w,Ar,J,z,F,G,eq,lt)⟫

/-- A coherent lower-clock name pins the actual small ordinal, not
    a separately selected proxy rank. -/
set_predicate LCProxyAnchorQuery / lcProxyAnchorQuery_m (Dhat H c u) in M using C,Z,I,Z.1 :=
  ⟪∃D Ttarget D0 ext w R θ A P a b t v extra,
    kpair0_sat_l(Dhat,D,Ttarget)∧kpair0_sat_l(D,D0,ext)∧
    LCProgramPacket(D0,w,R,θ,A,P,a,b,t,v,extra)∧
    ∃f∈R,∃r∈R,GhSplit(w,u,f,r)∧∃α,LCCoherentRead(w,R,A,H,r,α)∧LCProxyCodeRank(D,c,f,α)⟫

/-- A target ordinal subset is a fixed actual parameter of the stopped
    run. Both signs of its singleton tests are required. -/
set_predicate LCProxySignQuery / lcProxySignQuery_m (Dhat c u) in M using C,Z,I,Z.1 :=
  ⟪∃D Ttarget D0 ext w R θ A P a b t v extra Ar J idx z o,
    kpair0_sat_l(Dhat,D,Ttarget)∧kpair0_sat_l(D,D0,ext)∧
    LCProgramPacket(D0,w,R,θ,A,P,a,b,t,v,extra)∧LCGXArithmetic(extra,Ar,J,idx,z,o)∧
    ∃f∈R,∃tag∈R,GhSplit(w,u,f,tag)∧∃α,LCProxyCodeRank(D,c,f,α)∧
      ((rd_entry0_sat_l(z,z,tag)∧α∈Ttarget)∨(rd_entry0_sat_l(z,o,tag)∧α∉Ttarget))⟫

noncomputable def tuple_compare_formula:Formula 1 4:=lcTupleCompareQuery_m (.bound 3) (.bound 2) .newest
theorem tuple_compare_closed:tuple_compare_formula.FreeClosed:=lcTupleCompareQuery_m_freeClosed _ _ _ rfl rfl rfl
noncomputable def proxy_anchor_formula:Formula 1 4:=lcProxyAnchorQuery_m (.bound 3) (.bound 1) (.bound 2) .newest
theorem proxy_anchor_closed:proxy_anchor_formula.FreeClosed:=lcProxyAnchorQuery_m_freeClosed _ _ _ _ rfl rfl rfl rfl
noncomputable def proxy_sign_formula:Formula 1 4:=lcProxySignQuery_m (.bound 3) (.bound 2) .newest
theorem proxy_sign_closed:proxy_sign_formula.FreeClosed:=lcProxySignQuery_m_freeClosed _ _ _ rfl rfl rfl

include C in
theorem tuple_compare_read {Dhat D target D0 ext w R θ A P a b t u extra Ar J idx z o f g eq lt r s v c H:M.Domain}
    (real:Baire_d I w R) (hat:KPair_d M Dhat D target) (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (fr:M.mem f R) (gr:M.mem g R) (er:M.mem eq R) (lr:M.mem lt R) (rr:M.mem r R) (sr:M.mem s R)
    (s0:GhSplit Z w v f r) (s1:GhSplit Z w r g s) (s2:GhSplit Z w s eq lt):
    Formula.satisfies (⟨fun i=>[v,H,c,Dhat].get i,fun _=>Dhat⟩:Env M 4) tuple_compare_formula↔
      ∃F G,LCTupleRank C D c f F∧LCTupleRank C D c g G∧LCTupleDiagram (M:=M) w Ar J z F G eq lt:=by
  have rd:Formula.satisfies (⟨fun i=>[v,H,c,Dhat].get i,fun _=>Dhat⟩:Env M 4) tuple_compare_formula↔LCTupleCompareQuery C Dhat c v:=by
    simp only [tuple_compare_formula,lcTupleCompareQuery_sat_l C];rfl
  refine rd.trans ⟨?_,fun ⟨F,G,rf,rg,dia⟩=>⟨D,target,D0,ext,w,R,θ,A,P,a,b,t,u,extra,Ar,J,idx,z,o,hat,pad,pkt,arith,
    f,fr,g,gr,eq,er,lt,lr,r,rr,s,sr,s0,s1,s2,F,G,rf,rg,dia⟩⟩
  rintro ⟨D',tar',D0',ext',w',R',θ',A',P',a',b',t',u',extra',Ar',J',idx',z',o',hat',pad',pkt',arith',
    f',_,g',_,eq',_,lt',_,r',_,s',_,sp0,sp1,sp2,F,G,rf,rg,diag⟩
  obtain ⟨rfl,rfl⟩:=I.injective hat hat'
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pkt pkt'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=gx_arithmetic_unique C arith arith'
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 s0 sp0
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 s1 sp1
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 s2 sp2
  exact ⟨F,G,rf,rg,diag⟩

include C in
theorem proxy_anchor_read {Dhat D target D0 ext w R θ A P a b t u extra f r v c H:M.Domain}
    (real:Baire_d I w R) (hat:KPair_d M Dhat D target) (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (fr:M.mem f R) (rr:M.mem r R) (sp:GhSplit Z w v f r):
    Formula.satisfies (⟨fun i=>[v,H,c,Dhat].get i,fun _=>Dhat⟩:Env M 4) proxy_anchor_formula↔
      ∃α,LCCoherentRead C w R A H r α∧LCProxyCodeRank C D c f α:=by
  have rd:Formula.satisfies (⟨fun i=>[v,H,c,Dhat].get i,fun _=>Dhat⟩:Env M 4) proxy_anchor_formula↔LCProxyAnchorQuery C Dhat H c v:=by
    simp only [proxy_anchor_formula,lcProxyAnchorQuery_sat_l C];rfl
  refine rd.trans ⟨?_,fun ⟨α,cr,rank⟩=>⟨D,target,D0,ext,w,R,θ,A,P,a,b,t,u,extra,hat,pad,pkt,f,fr,r,rr,sp,α,cr,rank⟩⟩
  rintro ⟨D',tar',D0',ext',w',R',θ',A',P',a',b',t',u',extra',hat',pad',pkt',f',_,r',_,sp',α,cr,rank⟩
  obtain ⟨rfl,rfl⟩:=I.injective hat hat'
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pkt pkt'
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 sp sp'
  exact ⟨α,cr,rank⟩

include C in
theorem proxy_sign_read {Dhat D target D0 ext w R θ A P a b t u extra Ar J idx z o f tag v c H:M.Domain}
    (real:Baire_d I w R) (hat:KPair_d M Dhat D target) (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (fr:M.mem f R) (tr:M.mem tag R) (sp:GhSplit Z w v f tag):
    Formula.satisfies (⟨fun i=>[v,H,c,Dhat].get i,fun _=>Dhat⟩:Env M 4) proxy_sign_formula↔
      ∃α,LCProxyCodeRank C D c f α∧((Rd_entry_d z z tag∧M.mem α target)∨(Rd_entry_d z o tag∧¬M.mem α target)):=by
  have rd:Formula.satisfies (⟨fun i=>[v,H,c,Dhat].get i,fun _=>Dhat⟩:Env M 4) proxy_sign_formula↔LCProxySignQuery C Dhat c v:=by
    simp only [proxy_sign_formula,lcProxySignQuery_sat_l C];rfl
  refine rd.trans ⟨?_,fun ⟨α,rank,sign⟩=>⟨D,target,D0,ext,w,R,θ,A,P,a,b,t,u,extra,Ar,J,idx,z,o,hat,pad,pkt,arith,f,fr,tag,tr,sp,α,rank,sign⟩⟩
  rintro ⟨D',tar',D0',ext',w',R',θ',A',P',a',b',t',u',extra',Ar',J',idx',z',o',hat',pad',pkt',arith',f',_,tag',_,sp',α,rank,sign⟩
  obtain ⟨rfl,rfl⟩:=I.injective hat hat'
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pkt pkt'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=gx_arithmetic_unique C arith arith'
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 sp sp'
  exact ⟨α,rank,sign⟩

#print axioms tuple_compare_read
#print axioms proxy_anchor_read
#print axioms proxy_sign_read
end UltimateL.RouteCol.LCFD
