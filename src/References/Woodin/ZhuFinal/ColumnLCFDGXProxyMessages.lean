import ColumnLCFDGXProxyCommon
import ColumnLCFDProxyLong
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCProxyMessage / lcProxyMessage_m (w R G U c e r i x fcode wcode) in M using Z,I,Z.1 :=
  ⟪r∈R∧i∈c∧rd_entry0_sat_l(r,i,G)∧rd_entry0_sat_l(e,r,U)∧
    x∈R∧fcode∈R∧wcode∈R∧∃v∈R,GhSplit(w,r,x,v)∧GhSplit(w,v,fcode,wcode)⟫

include C in
theorem proxy_message_unique {w R G U c e G' U' c' r i x fcode wcode j x' fcode' wcode':M.Domain}
    (real:Baire_d I w R)
    (l:LCProxyMessage C w R G U c e r i x fcode wcode)
    (h:LCProxyMessage C w R G' U' c' e r j x' fcode' wcode'):
    x=x'∧fcode=fcode'∧wcode=wcode':=by
  obtain ⟨_,_,_,_,_,_,_,v,_,rx,vf⟩:=l
  obtain ⟨_,_,_,_,_,_,_,v',_,rx',vf'⟩:=h
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 rx rx'
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 vf vf'
  exact ⟨rfl,rfl,rfl⟩

include C in
theorem proxy_role_code_read {w R idx z o Q H Ar J c len T A code role σ:M.Domain}
    (real:Baire_d I w R)
    (code0:LCGXWitnessCode C w R Ar J Q H c len T idx z o A code)
    (mark:LCProxyRoleCode C w R idx z o code role σ):
    LCGXWinner C w R Ar J Q H c len T z o A role σ:=by
  obtain ⟨r,rr,v,vr,spl,mark,ty,dec⟩:=mark
  exact gx_witness_code_read C real code0 rr spl mark dec

include C in
theorem proxy_witness_role_exists {w R idx z o Q H Ar J c len T A code:M.Domain}
    (code0:LCGXWitnessCode C w R Ar J Q H c len T idx z o A code):
    ∃role σ,LCProxyRoleCode C w R idx z o code role σ∧
      LCGXWinner C w R Ar J Q H c len T z o A role σ:=by
  obtain ⟨_,r,rr,v,vr,spl,role,σ,mark,dec,win⟩:=code0
  have ty : (∀x,M.mem x role↔M.mem x z)∨(∀x,M.mem x role↔M.mem x o):=
    (gx_winner_shape C win).1.imp (fun (eq:role=z)=>eq ▸ fun _=>Iff.rfl) (fun (eq:role=o)=>eq ▸ fun _=>Iff.rfl)
  exact ⟨role,σ,⟨r,rr,v,vr,spl,mark,ty,dec⟩,win⟩

include C in
theorem proxy_strategy_read {w R θ A P a b t u extra Ar J idx z o D c F e bad N G U role σ:M.Domain}
    (real:Baire_d I w R)
    (pack:LCProgramPacket (M:=M) D w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (af:M.IsSetFunction I A) (er:M.mem e R) (badR:M.mem bad R)
    (split:GhSplit Z w F e bad)
    (pc:LCProxyCoding C w R A c P a b t u N G U):
    LCProxyStrategy C D c F role σ↔LCProxyRoleCode C w R idx z o bad role σ∨
      ∃r i x fc wc,LCProxyMessage C w R G U c e r i x fc wc∧LCProxyRoleCode C w R idx z o wc role σ:=by
  refine ⟨?_,?_⟩
  · rintro ⟨w',R',θ',A',P',a',b',t',u',extra',Ar',J',idx',z',o',pk',ar',e',_,bad',_,spl',cases⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pack pk'
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=gx_arithmetic_unique C arith ar'
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 spl' split
    rcases cases with br|⟨N',G',U',cn,gc,pc',r,rr,i,ic,ri,eu,x,xr,v,vr,rx,fc,fcr,wc,wcr,vf,code⟩
    · exact .inl br
    · obtain ⟨rfl,rfl,rfl⟩:=proxy_coding_unique C af ⟨cn,gc,pc'⟩ pc
      exact .inr ⟨r,i,x,fc,wc,⟨rr,ic,ri,eu,xr,fcr,wcr,v,vr,rx,vf⟩,code⟩
  · intro h
    refine ⟨w,R,θ,A,P,a,b,t,u,extra,Ar,J,idx,z,o,pack,arith,e,er,bad,badR,split,?_⟩
    rcases h with h|⟨r,i,x,fc,wc,⟨rr,ic,ri,eu,xr,fcr,wcr,v,vr,rx,vf⟩,code⟩
    · exact .inl h
    · exact .inr ⟨N,G,U,pc.1,pc.2.1,pc.2.2,r,rr,i,ic,ri,eu,x,xr,v,vr,rx,fc,fcr,wc,wcr,vf,code⟩

#print axioms proxy_message_unique
#print axioms proxy_role_code_read
#print axioms proxy_witness_role_exists
#print axioms proxy_strategy_read
end UltimateL.RouteCol.LCFD
