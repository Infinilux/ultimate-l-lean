import ColumnLCFDLocalMixedReflection
import ColumnLCFDSubsetTest
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCGXArithmetic / lcGXArithmetic_m (extra Ar J idx z o) in M :=
  ⟪∃a b c,kpair0_sat_l(extra,Ar,a)∧kpair0_sat_l(a,J,b)∧
    kpair0_sat_l(b,idx,c)∧kpair0_sat_l(c,z,o)⟫

include C in
theorem gx_arithmetic_exists (Ar J idx z o:M.Domain):
    ∃extra,LCGXArithmetic (M:=M) extra Ar J idx z o:=by
  obtain ⟨c,co⟩:=I.total z o
  obtain ⟨b,bc⟩:=I.total idx c
  obtain ⟨a,ab⟩:=I.total J b
  obtain ⟨extra,ea⟩:=I.total Ar a
  exact ⟨extra,a,b,c,ea,ab,bc,co⟩

include C in
theorem gx_arithmetic_unique {extra Ar J idx z o Ar' J' idx' z' o':M.Domain}
    (l:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (r:LCGXArithmetic (M:=M) extra Ar' J' idx' z' o'):
    Ar=Ar'∧J=J'∧idx=idx'∧z=z'∧o=o':=by
  obtain ⟨a,b,c,ea,ab,bc,co⟩:=l
  obtain ⟨a',b',c',ea',ab',bc',co'⟩:=r
  obtain ⟨rfl,rfl⟩:=I.injective ea ea'
  obtain ⟨rfl,rfl⟩:=I.injective ab ab'
  obtain ⟨rfl,rfl⟩:=I.injective bc bc'
  obtain ⟨rfl,rfl⟩:=I.injective co co'
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

set_predicate LCGXFamilyRow / lcGXFamilyRow_m (w R Ar J idx z o F role σ) in M using Z,I,Z.1 :=
  ⟪∃i∈w,∃r∈R,VpSequenceRead(w,Ar,J,F,i,r)∧
    ∃t∈R,∃v∈R,GhSplit(w,r,t,v)∧rd_entry0_sat_l(z,role,t)∧
      (role=z∨role=o)∧re_sat_l(idx,v,σ)⟫
set_predicate LCGXPrefixMatch / lcGXPrefixMatch_m (w R Ar J p n x) in M :=
  ⟪∀i∈n,∀r∈R,VpSequenceRead(w,Ar,J,p,i,r)→VpSequenceRead(w,Ar,J,x,i,r)⟫
set_predicate LCGXCountedOutput / lcGXCountedOutput_m (w R Ar J idx z o F p n u) in M using C,Z,I,Z.1 :=
  ⟪u∈R∧∃r∈R,∃x∈R,∃y∈R,GhSplit(w,r,x,y)∧
    ((∃σ,LCGXFamilyRow(w,R,Ar,J,idx,z,o,F,z,σ)∧
      Gm_follows_d[true] (w,σ,r)∧LCGXPrefixMatch(w,R,Ar,J,p,n,y)∧VpSequenceRead(w,Ar,J,x,n,u))∨
     (∃σ,LCGXFamilyRow(w,R,Ar,J,idx,z,o,F,o,σ)∧
      Gm_follows_d[false] (w,σ,r)∧LCGXPrefixMatch(w,R,Ar,J,p,n,x)∧
        ∃m∈n,Formula.satisfies_isSuccessor_iff(n,m)∧VpSequenceRead(w,Ar,J,y,m,u)))⟫
set_predicate LCGXCountedParameter / lcGXCountedParameter_m (w R z F p n q) in M using Z,I,Z.1 :=
  ⟪F∈R∧p∈R∧n∈w∧∃v∈R,∃a∈R,GhSplit(w,q,F,v)∧GhSplit(w,v,p,a)∧rd_entry0_sat_l(z,n,a)⟫
set_predicate LCGXCountedChild / lcGXCountedChild_m (D r) in M using C,Z,I,Z.1 :=
  ⟪∃w R θ A P a b t u extra Ar J idx z o,
    LCProgramPacket(D,w,R,θ,A,P,a,b,t,u,extra)∧LCGXArithmetic(extra,Ar,J,idx,z,o)∧
    ∃q∈R,∃s∈R,GhSplit(w,r,q,s)∧∃F p n,LCGXCountedParameter(w,R,z,F,p,n,q)∧
      ∃v∈R,LCGXCountedOutput(w,R,Ar,J,idx,z,o,F,p,n,v)∧
        ∃i∈w,VpSequenceRead(w,Ar,J,v,i,s)⟫

noncomputable def counted_child_formula:Formula 1 4:=lcGXCountedChild_m (.bound 3) (.bound 0)
theorem counted_child_closed:counted_child_formula.FreeClosed:=lcGXCountedChild_m_freeClosed _ _ rfl rfl

include C in
theorem gx_counted_parameter_exists {w R z F p n:M.Domain}
    (real:Baire_d I w R) (zw:M.mem z w)
    (fr:M.mem F R) (pr:M.mem p R) (nw:M.mem n w):
    ∃q,M.mem q R∧LCGXCountedParameter C w R z F p n q:=by
  obtain ⟨a,af,ar⟩:=ZF.exists_constantFunction Z I (source:=w) nw
  have aR:M.mem a R:=(real.2 a).mpr af
  obtain ⟨v,vr,pa⟩:=gh_split_pair Z real pr aR
  obtain ⟨q,qr,fv⟩:=gh_split_pair Z real fr vr
  exact ⟨q,qr,fr,pr,nw,v,vr,a,aR,fv,pa,(ar z n).mpr ⟨zw,rfl⟩⟩

include C in
theorem gx_counted_parameter_unique {w R z F p n q F' p' n':M.Domain}
    (real:Baire_d I w R)
    (l:LCGXCountedParameter C w R z F p n q)
    (r:LCGXCountedParameter C w R z F' p' n' q):
    F=F'∧p=p'∧n=n':=by
  obtain ⟨_,_,_,v,_,a,ar,fv,pa,an⟩:=l
  obtain ⟨_,_,_,v',_,a',_,fv',pa',an'⟩:=r
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 fv fv'
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 pa pa'
  exact ⟨rfl,rfl,((real.2 a).mp ar).1.2 z _ _ an an'⟩

include C in
theorem gx_counted_child_read {w R θ A P a b t u extra Ar J idx z o F p n q s r D H c:M.Domain}
    (real:Baire_d I w R)
    (pack:LCProgramPacket (M:=M) D w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (parameter:LCGXCountedParameter C w R z F p n q)
    (qr:M.mem q R) (sr:M.mem s R) (split:GhSplit Z w r q s):
    Formula.satisfies (⟨fun i=>[r,H,c,D].get i,fun _=>D⟩:Env M 4) counted_child_formula↔
      ∃v,M.mem v R∧LCGXCountedOutput C w R Ar J idx z o F p n v∧
        ∃i,M.mem i w∧VpSequenceRead (M:=M) w Ar J v i s:=by
  have read:Formula.satisfies (⟨fun i=>[r,H,c,D].get i,fun _=>D⟩:Env M 4) counted_child_formula↔LCGXCountedChild C D r:=by
    simp only [counted_child_formula,lcGXCountedChild_sat_l C];rfl
  refine read.trans ⟨?_,?_⟩
  · rintro ⟨w',R',θ',A',P',a',b',t',u',ex',Ar',J',idx',z',o',pk',ar',q',_,s',_,spl',F',p',n',param',v,vr,out,i,iw,rd⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pack pk'
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=gx_arithmetic_unique C arith ar'
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 split spl'
    obtain ⟨rfl,rfl,rfl⟩:=gx_counted_parameter_unique C real parameter param'
    exact ⟨v,vr,out,i,iw,rd⟩
  · rintro ⟨v,vr,out,i,iw,rd⟩
    exact ⟨w,R,θ,A,P,a,b,t,u,extra,Ar,J,idx,z,o,pack,arith,q,qr,s,sr,split,F,p,n,parameter,v,vr,out,i,iw,rd⟩

#print axioms gx_counted_parameter_exists
#print axioms gx_counted_child_read
end UltimateL.RouteCol.LCFD
