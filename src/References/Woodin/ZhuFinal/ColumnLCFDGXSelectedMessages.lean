import ColumnLCFDGXSelectedCommon
import ColumnLCFDGXProxyMessages
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCSelectedMessage / lcSelectedMessage_m (D w R c e r i x fc wc) in M using C,Z,I,Z.1 :=
  ⟪r∈R∧i∈c∧LCSelectedFibreMember(D,c,e,i,r)∧
    x∈R∧fc∈R∧wc∈R∧∃v∈R,GhSplit(w,r,x,v)∧GhSplit(w,v,fc,wc)⟫

include C in
theorem selected_fibre_read {D D0 ext w R θ A P a b t u extra F G U c e α r:M.Domain}
    (pad:KPair_d M D D0 ext) (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (ct:M.mem c θ) (af:M.IsSetFunction I A) (pc:LCProxyCoding C w R A c P a b t u F G U):
    LCSelectedFibreMember C D c e α r↔LCProxySelectedRow C D c e r∧M.mem α c∧M.mem r R∧Rd_entry_d r α G:=by
  refine ⟨?_,fun h=>⟨h.1,D0,ext,w,R,θ,A,P,a,b,t,u,extra,F,G,U,pad,pkt,ct,h.2.1,h.2.2.1,pc,h.2.2.2⟩⟩
  rintro ⟨sel,D0',ext',w',R',θ',A',P',a',b',t',u',extra',F',G',U',pad',pkt',ct',ac,rr,pc',ra⟩
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pkt pkt'
  obtain ⟨rfl,rfl,rfl⟩:=proxy_coding_unique C af pc pc'
  exact ⟨sel,ac,rr,ra⟩

include C in
theorem selected_message_unique {D w R c e r i x fc wc c' j x' fc' wc':M.Domain}
    (real:Baire_d I w R)
    (l:LCSelectedMessage C D w R c e r i x fc wc)
    (h:LCSelectedMessage C D w R c' e r j x' fc' wc'):
    x=x'∧fc=fc'∧wc=wc':=by
  obtain ⟨_,_,_,_,_,_,v,_,rx,vf⟩:=l
  obtain ⟨_,_,_,_,_,_,v',_,rx',vf'⟩:=h
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 rx rx'
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 vf vf'
  exact ⟨rfl,rfl,rfl⟩

include C in
theorem selected_strategy_read {w R θ A P a b t u extra Ar J idx z o D D0 ext c F e bad role σ:M.Domain}
    (real:Baire_d I w R)
    (pad:KPair_d M D D0 ext)
    (pack:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (er:M.mem e R) (badR:M.mem bad R) (split:GhSplit Z w F e bad):
    LCSelectedStrategy C D c F role σ↔LCProxyRoleCode C w R idx z o bad role σ∨
      ∃r i x fc wc,LCSelectedMessage C D w R c e r i x fc wc∧LCProxyRoleCode C w R idx z o wc role σ:=by
  refine ⟨?_,?_⟩
  · rintro ⟨D0',ext',w',R',θ',A',P',a',b',t',u',extra',Ar',J',idx',z',o',pad',pk',ar',e',_,bad',_,spl',cases⟩
    obtain ⟨rfl,rfl⟩:=I.injective pad pad'
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pack pk'
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=gx_arithmetic_unique C arith ar'
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 spl' split
    rcases cases with br|⟨r,rr,i,ic,ri,x,xr,v,vr,rx,fc,fcr,wc,wcr,vf,code⟩
    · exact .inl br
    · exact .inr ⟨r,i,x,fc,wc,⟨rr,ic,ri,xr,fcr,wcr,v,vr,rx,vf⟩,code⟩
  · intro h
    refine ⟨D0,ext,w,R,θ,A,P,a,b,t,u,extra,Ar,J,idx,z,o,pad,pack,arith,e,er,bad,badR,split,?_⟩
    rcases h with h|⟨r,i,x,fc,wc,⟨rr,ic,ri,xr,fcr,wcr,v,vr,rx,vf⟩,code⟩
    · exact .inl h
    · exact .inr ⟨r,rr,i,ic,ri,x,xr,v,vr,rx,fc,fcr,wc,wcr,vf,code⟩

#print axioms selected_fibre_read
#print axioms selected_message_unique
#print axioms selected_strategy_read
end UltimateL.RouteCol.LCFD
