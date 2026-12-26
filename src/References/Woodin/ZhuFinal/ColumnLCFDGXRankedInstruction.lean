import ColumnLCFDGXRankedRows
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCGXRankedOutput / lcGXRankedOutput_m (D H w R Ar J z o e p n u) in M using C,Z,I,Z.1 :=
  ⟪u∈R∧∃r∈R,∃x∈R,∃y∈R,GhSplit(w,r,x,y)∧
    ((∃i σ,LCGXScopedWinner(D,H,e,i,z,σ)∧
      Gm_follows_d[true] (w,σ,r)∧LCGXPrefixMatch(w,R,Ar,J,p,n,y)∧VpSequenceRead(w,Ar,J,x,n,u))∨
     (∃i σ,LCGXScopedWinner(D,H,e,i,o,σ)∧
      Gm_follows_d[false] (w,σ,r)∧LCGXPrefixMatch(w,R,Ar,J,p,n,x)∧
        ∃m∈n,Formula.satisfies_isSuccessor_iff(n,m)∧VpSequenceRead(w,Ar,J,y,m,u)))⟫
set_predicate LCGXRankedChild / lcGXRankedChild_m (D H r) in M using C,Z,I,Z.1 :=
  ⟪∃w R θ A P a b t u extra Ar J idx z o,
    LCProgramPacket(D,w,R,θ,A,P,a,b,t,u,extra)∧LCGXArithmetic(extra,Ar,J,idx,z,o)∧
    ∃q∈R,∃s∈R,GhSplit(w,r,q,s)∧∃F p n,LCGXCountedParameter(w,R,z,F,p,n,q)∧
      ∃v∈R,LCGXRankedOutput(D,H,w,R,Ar,J,z,o,F,p,n,v)∧
        ∃i∈w,VpSequenceRead(w,Ar,J,v,i,s)⟫

noncomputable def ranked_child_formula:Formula 1 4:=lcGXRankedChild_m (.bound 3) (.bound 1) (.bound 0)
theorem ranked_child_closed:ranked_child_formula.FreeClosed:=lcGXRankedChild_m_freeClosed _ _ _ rfl rfl rfl

include C in
theorem gx_ranked_child_read {w R θ A P a b t u extra Ar J idx z o F p n q s r D H c:M.Domain}
    (real:Baire_d I w R)
    (pack:LCProgramPacket (M:=M) D w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (parameter:LCGXCountedParameter C w R z F p n q)
    (qr:M.mem q R) (sr:M.mem s R) (split:GhSplit Z w r q s):
    Formula.satisfies (⟨fun i=>[r,H,c,D].get i,fun _=>D⟩:Env M 4) ranked_child_formula↔
      ∃v,M.mem v R∧LCGXRankedOutput C D H w R Ar J z o F p n v∧
        ∃i,M.mem i w∧VpSequenceRead (M:=M) w Ar J v i s:=by
  have read:Formula.satisfies (⟨fun i=>[r,H,c,D].get i,fun _=>D⟩:Env M 4) ranked_child_formula↔LCGXRankedChild C D H r:=by
    simp only [ranked_child_formula,lcGXRankedChild_sat_l C];rfl
  refine read.trans ⟨?_,?_⟩
  · rintro ⟨w',R',θ',A',P',a',b',t',u',ex',Ar',J',idx',z',o',pk',ar',q',_,s',_,spl',F',p',n',param',v,vr,out,i,iw,rd⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pack pk'
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=gx_arithmetic_unique C arith ar'
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 split spl'
    obtain ⟨rfl,rfl,rfl⟩:=gx_counted_parameter_unique C real parameter param'
    exact ⟨v,vr,out,i,iw,rd⟩
  · rintro ⟨v,vr,out,i,iw,rd⟩
    exact ⟨w,R,θ,A,P,a,b,t,u,extra,Ar,J,idx,z,o,pack,arith,q,qr,s,sr,split,F,p,n,parameter,v,vr,out,i,iw,rd⟩

#print axioms gx_ranked_child_read
end UltimateL.RouteCol.LCFD
