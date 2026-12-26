import ColumnLCFDGXProxyInstruction
import ColumnLCFDProxySelectedRows
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Literal rank of a member of the Top-filtered selected row. -/
set_predicate LCSelectedFibreMember / lcSelectedFibreMember_m (D c e α r) in M using C,Z,I,Z.1 :=
  ⟪LCProxySelectedRow(D,c,e,r)∧∃D0 ext w R θ A P a b t u extra F G U,kpair0_sat_l(D,D0,ext)∧
    LCProgramPacket(D0,w,R,θ,A,P,a,b,t,u,extra)∧c∈θ∧α∈c∧r∈R∧
      LCProxyCoding(w,R,A,c,P,a,b,t,u,F,G,U)∧rd_entry0_sat_l(r,α,G)⟫

set_predicate LCSelectedStrategy / lcSelectedStrategy_m (D c F role σ) in M using C,Z,I,Z.1 :=
  ⟪∃D0 ext w R θ A P a b t u extra Ar J idx z o,kpair0_sat_l(D,D0,ext)∧LCProgramPacket(D0,w,R,θ,A,P,a,b,t,u,extra)∧
    LCGXArithmetic(extra,Ar,J,idx,z,o)∧∃e∈R,∃bcode∈R,GhSplit(w,F,e,bcode)∧
    (LCProxyRoleCode(w,R,idx,z,o,bcode,role,σ)∨(∃r∈R,∃i∈c,LCSelectedFibreMember(D,c,e,i,r)∧∃x∈R,∃v∈R,GhSplit(w,r,x,v)∧
        ∃fcode∈R,∃scode∈R,GhSplit(w,v,fcode,scode)∧LCProxyRoleCode(w,R,idx,z,o,scode,role,σ)))⟫

set_predicate LCGXSelectedOutput / lcGXSelectedOutput_m (D c w R Ar J z o F p n u) in M using C,Z,I,Z.1 :=
  ⟪u∈R∧∃r∈R,∃x∈R,∃y∈R,GhSplit(w,r,x,y)∧
    ((∃σ,LCSelectedStrategy(D,c,F,z,σ)∧Gm_follows_d[true] (w,σ,r)∧
      LCGXPrefixMatch(w,R,Ar,J,p,n,y)∧VpSequenceRead(w,Ar,J,x,n,u))∨
     (∃σ,LCSelectedStrategy(D,c,F,o,σ)∧Gm_follows_d[false] (w,σ,r)∧
      LCGXPrefixMatch(w,R,Ar,J,p,n,x)∧∃m∈n,Formula.satisfies_isSuccessor_iff(n,m)∧
      VpSequenceRead(w,Ar,J,y,m,u)))⟫

set_predicate LCGXSelectedChild / lcGXSelectedChild_m (D c r) in M using C,Z,I,Z.1 :=
  ⟪∃D0 ext w R θ A P a b t u extra Ar J idx z o,
    kpair0_sat_l(D,D0,ext)∧LCProgramPacket(D0,w,R,θ,A,P,a,b,t,u,extra)∧LCGXArithmetic(extra,Ar,J,idx,z,o)∧
    ∃q∈R,∃s∈R,GhSplit(w,r,q,s)∧∃F p n,LCGXCountedParameter(w,R,z,F,p,n,q)∧
      ∃v∈R,LCGXSelectedOutput(D,c,w,R,Ar,J,z,o,F,p,n,v)∧
        ∃i∈w,VpSequenceRead(w,Ar,J,v,i,s)⟫

noncomputable def selected_child_formula:Formula 1 4:=lcGXSelectedChild_m (.bound 3) (.bound 2) (.bound 0)
theorem selected_child_closed:selected_child_formula.FreeClosed:=lcGXSelectedChild_m_freeClosed _ _ _ rfl rfl rfl

include C in
theorem gx_selected_child_read {w R θ A P a b t u extra Ar J idx z o F p n q s r D D0 ext H c:M.Domain}
    (real:Baire_d I w R)
    (pad:KPair_d M D D0 ext)
    (pack:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (parameter:LCGXCountedParameter C w R z F p n q)
    (qr:M.mem q R) (sr:M.mem s R) (split:GhSplit Z w r q s):
    Formula.satisfies (⟨fun i=>[r,H,c,D].get i,fun _=>D⟩:Env M 4) selected_child_formula↔
      ∃v,M.mem v R∧LCGXSelectedOutput C D c w R Ar J z o F p n v∧
        ∃i,M.mem i w∧VpSequenceRead (M:=M) w Ar J v i s:=by
  have read:Formula.satisfies (⟨fun i=>[r,H,c,D].get i,fun _=>D⟩:Env M 4) selected_child_formula↔LCGXSelectedChild C D c r:=by
    simp only [selected_child_formula,lcGXSelectedChild_sat_l C];rfl
  refine read.trans ⟨?_,?_⟩
  · rintro ⟨D0',ext',w',R',θ',A',P',a',b',t',u',ex',Ar',J',idx',z',o',pad',pk',ar',q',_,s',_,spl',F',p',n',param',v,vr,out,i,iw,rd⟩
    obtain ⟨rfl,rfl⟩:=I.injective pad pad'
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pack pk'
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=gx_arithmetic_unique C arith ar'
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 split spl'
    obtain ⟨rfl,rfl,rfl⟩:=gx_counted_parameter_unique C real parameter param'
    exact ⟨v,vr,out,i,iw,rd⟩
  · rintro ⟨v,vr,out,i,iw,rd⟩
    exact ⟨D0,ext,w,R,θ,A,P,a,b,t,u,extra,Ar,J,idx,z,o,pad,pack,arith,q,qr,s,sr,split,F,p,n,parameter,v,vr,out,i,iw,rd⟩

#print axioms gx_selected_child_read
end UltimateL.RouteCol.LCFD
