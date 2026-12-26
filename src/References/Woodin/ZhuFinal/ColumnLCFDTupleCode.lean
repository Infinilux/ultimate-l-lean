import ColumnLCFDProxyEtaUnique
import ColumnLCFDRealColumns
import ColumnLCFDPrecodeExists
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- One real program gives all the countably many ordinal generators.
Its output is one real whose columns give representatives. The scalar
case, used by strong normality, is a constant tuple. -/
set_predicate LCTupleRank / lcTupleRank_m (D c code F) in M using C,Z,I,Z.1 :=
  ⟪∃D0 ext w R θ A P a b t u extra Ar J idx z o Top T Qf Jf N G,∃tag∈R,∃f∈R,
    kpair0_sat_l(D,D0,ext)∧LCProgramPacket(D0,w,R,θ,A,P,a,b,t,u,extra)∧LCGXArithmetic(extra,Ar,J,idx,z,o)∧
    LCSelectorMeta(ext,Top,T,Qf,Jf)∧c∈θ∧code∈R∧GhSplit(w,code,tag,f)∧rd_entry0_sat_l(c,N,A)∧
    LCSelectorCode(w,R,T,Qf,Jf,f,G)∧Formula.satisfies_isFunctionFromTo_iff(F,w,c)∧
    ((rd_entry0_sat_l(z,z,tag)∧∀i∈w,∀α,rd_entry0_sat_l(i,α,F)→∀y∈Top,∀v,rd_entry0_sat_l(y,v,G)→rd_entry0_sat_l(v,α,N))∨
     (rd_entry0_sat_l(z,o,tag)∧∀i∈w,∀α,rd_entry0_sat_l(i,α,F)→∀y∈Top,∀v,rd_entry0_sat_l(y,v,G)→
        ∀r∈R,VpSequenceRead(w,Ar,J,v,i,r)→rd_entry0_sat_l(r,α,N)))⟫

include C in
theorem tuple_rank_read {D D0 ext w R θ A P a b t u extra Ar J idx z o Top T Qf Jf N G tag f c code F:M.Domain}
    (hw:M.IsOmega w) (af:M.IsSetFunction I A) (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (md:LCSelectorMeta (M:=M) ext Top T Qf Jf)
    (ct:M.mem c θ) (cr:M.mem code R) (tagR:M.mem tag R) (fr:M.mem f R)
    (split:GhSplit Z w code tag f) (cn:Rd_entry_d c N A) (sc:LCSelectorCode Z w R T Qf Jf f G):
    LCTupleRank C D c code F↔M.IsSetFunctionFromTo I F w c∧
      ((Rd_entry_d z z tag∧∀i,M.mem i w→∀α,Rd_entry_d i α F→∀y,M.mem y Top→∀v,Rd_entry_d y v G→Rd_entry_d v α N)∨
       (Rd_entry_d z o tag∧∀i,M.mem i w→∀α,Rd_entry_d i α F→∀y,M.mem y Top→∀v,Rd_entry_d y v G→
        ∀r,M.mem r R→VpSequenceRead (M:=M) w Ar J v i r→Rd_entry_d r α N)):=by
  refine ⟨?_,fun ⟨ff,rows⟩=>⟨D0,ext,w,R,θ,A,P,a,b,t,u,extra,Ar,J,idx,z,o,Top,T,Qf,Jf,N,G,tag,tagR,f,fr,
    pad,pkt,arith,md,ct,cr,split,cn,sc,ff,rows⟩⟩
  rintro ⟨D0',ext',w',R',θ',A',P',a',b',t',u',extra',Ar',J',idx',z',o',Top',T',Qf',Jf',N',G',tag',_,f',_,
    pad',pkt',arith',md',_,_,sp',cn',sc',ff,rows⟩
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pkt pkt'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=gx_arithmetic_unique C arith arith'
  obtain ⟨rfl,rfl,rfl,rfl⟩:=selector_meta_unique C md md'
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z hw split sp'
  obtain rfl:=af.2 c N N' cn cn'
  obtain rfl:=selector_code_unique Z hw sc sc'
  exact ⟨ff,rows⟩

include C in
theorem tuple_rank_unique {D D0 ext w R θ A P a b t u extra Ar J idx z o Top T Qf Jf c code F F':M.Domain}
    (real:Baire_d I w R) (af:M.IsSetFunction I A)
    (rows:∀e N,Rd_entry_d e N A→(∃b,M.mem b e)→M.IsSetFunctionFromTo I N R e∧M.IsSetSurjectiveOnto I N R e)
    (pad:KPair_d M D D0 ext) (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (md:LCSelectorMeta (M:=M) ext Top T Qf Jf)
    (prod:M.IsCartesianProduct I Ar w w) (inj:M.IsSetInjectionFromTo I J Ar w)
    (space:Fseq_space_d I w w T) (sub:M.MemberSubset Top R) (neTop:∃y,M.mem y Top) (ne:z≠o)
    (l:LCTupleRank C D c code F) (r:LCTupleRank C D c code F'):F=F':=by
  obtain ⟨D0',ext',w',R',θ',A',P',a',b',t',u',extra',Ar',J',idx',z',o',Top',T',Qf',Jf',N,G,tag,tr,f,fr,
    pad',pkt',arith',md',ct,cr,sp,cn,sc,ff,read⟩:=l
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pkt pkt'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=gx_arithmetic_unique C arith arith'
  obtain ⟨rfl,rfl,rfl,rfl⟩:=selector_meta_unique C md md'
  obtain ⟨ff',read'⟩:=(tuple_rank_read C real.1 af pad pkt arith md ct cr tr fr sp cn sc).mp r
  have tf: M.IsSetFunctionFromTo I G R R:=by
    obtain ⟨F,fc,sel⟩:=sc
    obtain ⟨V,vf,vr⟩:=fc.2.1.1
    obtain ⟨G',gf,sel'⟩:=canon_selector_total Z real space vf vr
    exact (canon_selector_unique Z real.1 sel sel').symm ▸ gf
  obtain ⟨y,yTop⟩:=neTop
  obtain ⟨v,vr,yv⟩:=tf.2.2 y (sub y yTop)
  apply (fn0_of_function_l K ff).ext_l Z.1 (fn0_of_function_l K ff')
  intro i iw
  obtain ⟨α,αc,ia⟩:=ff.2.2 i iw
  obtain ⟨β,βc,ib⟩:=ff'.2.2 i iw
  have nf:=(rows c N cn ⟨α,αc⟩).1.1
  have tagf:=(real.2 tag).mp tr
  have eq:α=β:=by
    rcases read with ⟨zz,l⟩|⟨zo,l⟩ <;> rcases read' with ⟨zz',r⟩|⟨zo',r⟩
    · exact nf.2 v α β (l i iw α ia y yTop v yv) (r i iw β ib y yTop v yv)
    · exact (ne (tagf.1.2 z z o zz zo')).elim
    · exact (ne (tagf.1.2 z z o zz' zo)).elim
    · obtain ⟨s,sr,rd,_⟩:=query_real_column Z real prod inj vr iw
      exact nf.2 s α β (l i iw α ia y yTop v yv s sr rd) (r i iw β ib y yTop v yv s sr rd)
  exact ⟨α,ia,eq.symm ▸ ib⟩

#print axioms tuple_rank_read
#print axioms tuple_rank_unique
end UltimateL.RouteCol.LCFD
