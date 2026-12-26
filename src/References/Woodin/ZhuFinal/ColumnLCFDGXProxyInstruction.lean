import ColumnLCFDGXRankedInstruction
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- The two actual strategy sources in the strong-normality disjointness
    argument: the counterstrategy and the last real component of a row
    of the selected program on the reflected proxy norm. -/
set_predicate LCProxyRoleCode / lcProxyRoleCode_m (w R idx z o code role σ) in M using C,Z,I,Z.1 :=
  ⟪∃r∈R,∃v∈R,GhSplit(w,code,r,v)∧rd_entry0_sat_l(z,role,r)∧
    (role=z∨role=o)∧re_sat_l(idx,v,σ)⟫

set_predicate LCProxyStrategy / lcProxyStrategy_m (D c F role σ) in M using C,Z,I,Z.1 :=
  ⟪∃w R θ A P a b t u extra Ar J idx z o,LCProgramPacket(D,w,R,θ,A,P,a,b,t,u,extra)∧
    LCGXArithmetic(extra,Ar,J,idx,z,o)∧∃e∈R,∃bcode∈R,GhSplit(w,F,e,bcode)∧
    (LCProxyRoleCode(w,R,idx,z,o,bcode,role,σ)∨(∃N G U,rd_entry0_sat_l(c,N,A)∧VpPairNorm(w,R,c,N,G)∧
      VpProgramChart(w,R,c,G,P,a,b,t,u,U)∧∃r∈R,∃i∈c,rd_entry0_sat_l(r,i,G)∧
        rd_entry0_sat_l(e,r,U)∧∃x∈R,∃v∈R,GhSplit(w,r,x,v)∧
        ∃fcode∈R,∃scode∈R,GhSplit(w,v,fcode,scode)∧LCProxyRoleCode(w,R,idx,z,o,scode,role,σ)))⟫

set_predicate LCGXProxyOutput / lcGXProxyOutput_m (D c w R Ar J z o F p n u) in M using C,Z,I,Z.1 :=
  ⟪u∈R∧∃r∈R,∃x∈R,∃y∈R,GhSplit(w,r,x,y)∧
    ((∃σ,LCProxyStrategy(D,c,F,z,σ)∧Gm_follows_d[true] (w,σ,r)∧
      LCGXPrefixMatch(w,R,Ar,J,p,n,y)∧VpSequenceRead(w,Ar,J,x,n,u))∨
     (∃σ,LCProxyStrategy(D,c,F,o,σ)∧Gm_follows_d[false] (w,σ,r)∧
      LCGXPrefixMatch(w,R,Ar,J,p,n,x)∧∃m∈n,Formula.satisfies_isSuccessor_iff(n,m)∧
      VpSequenceRead(w,Ar,J,y,m,u)))⟫

set_predicate LCGXProxyChild / lcGXProxyChild_m (D c r) in M using C,Z,I,Z.1 :=
  ⟪∃w R θ A P a b t u extra Ar J idx z o,
    LCProgramPacket(D,w,R,θ,A,P,a,b,t,u,extra)∧LCGXArithmetic(extra,Ar,J,idx,z,o)∧
    ∃q∈R,∃s∈R,GhSplit(w,r,q,s)∧∃F p n,LCGXCountedParameter(w,R,z,F,p,n,q)∧
      ∃v∈R,LCGXProxyOutput(D,c,w,R,Ar,J,z,o,F,p,n,v)∧
        ∃i∈w,VpSequenceRead(w,Ar,J,v,i,s)⟫

noncomputable def proxy_child_formula:Formula 1 4:=lcGXProxyChild_m (.bound 3) (.bound 2) (.bound 0)
theorem proxy_child_closed:proxy_child_formula.FreeClosed:=lcGXProxyChild_m_freeClosed _ _ _ rfl rfl rfl

include C in
theorem gx_proxy_child_read {w R θ A P a b t u extra Ar J idx z o F p n q s r D H c:M.Domain}
    (real:Baire_d I w R)
    (pack:LCProgramPacket (M:=M) D w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (parameter:LCGXCountedParameter C w R z F p n q)
    (qr:M.mem q R) (sr:M.mem s R) (split:GhSplit Z w r q s):
    Formula.satisfies (⟨fun i=>[r,H,c,D].get i,fun _=>D⟩:Env M 4) proxy_child_formula↔
      ∃v,M.mem v R∧LCGXProxyOutput C D c w R Ar J z o F p n v∧
        ∃i,M.mem i w∧VpSequenceRead (M:=M) w Ar J v i s:=by
  have read:Formula.satisfies (⟨fun i=>[r,H,c,D].get i,fun _=>D⟩:Env M 4) proxy_child_formula↔LCGXProxyChild C D c r:=by
    simp only [proxy_child_formula,lcGXProxyChild_sat_l C];rfl
  refine read.trans ⟨?_,?_⟩
  · rintro ⟨w',R',θ',A',P',a',b',t',u',ex',Ar',J',idx',z',o',pk',ar',q',_,s',_,spl',F',p',n',param',v,vr,out,i,iw,rd⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pack pk'
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=gx_arithmetic_unique C arith ar'
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 split spl'
    obtain ⟨rfl,rfl,rfl⟩:=gx_counted_parameter_unique C real parameter param'
    exact ⟨v,vr,out,i,iw,rd⟩
  · rintro ⟨v,vr,out,i,iw,rd⟩
    exact ⟨w,R,θ,A,P,a,b,t,u,extra,Ar,J,idx,z,o,pack,arith,q,qr,s,sr,split,F,p,n,parameter,v,vr,out,i,iw,rd⟩

#print axioms gx_proxy_child_read
end UltimateL.RouteCol.LCFD
