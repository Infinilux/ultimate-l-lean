import ColumnLCFDStrongTarget
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
include C in

/-- The same named x in a top generator's range has the reflected
rank of that generator in the actual local proxy. No new selector,
and no agreement for names outside the true TOP range is asserted. -/
theorem proxy_range_rank_transfer {D D0 ext w R θ A P a b t u extra B T Qf Jf c c' N' fc α β x:M.Domain}
    (hw:M.IsOmega w) (af:M.IsSetFunction I A)
    (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (md:LCSelectorMeta (M:=M) ext B T Qf Jf)
    (ct':M.mem c' θ) (cn':Rd_entry_d c' N' A)
    (top:LCProxyRangeRank C D c fc α x)
    (local':LCProxyCodeRank C D c' fc β):Rd_entry_d x β N':=by
  obtain ⟨_,D0',ext',w',R',θ',A',P',a',b',t',u',extra',B',T',Qf',Jf',Sel',pad',pkt',md',sc',xr,y,yb,yx⟩:=top
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pkt pkt'
  obtain ⟨rfl,rfl,rfl,rfl⟩:=selector_meta_unique C md md'
  exact ((proxy_code_rank_read C hw af pad pkt md ct' cn' sc').mp local').2 y yb x yx

include C in
theorem above_set_stage_read {φ:UnarySchema 3} {Pack θ R w Ar J D Clock fc g E i:M.Domain}
    (T:FixedReflection C φ Pack θ R w Ar J)
    (cf:M.IsSetInjectionFromTo I Clock T.len T.κ)
    (cs:LCClockFunction (L:=M) T.H T.len T.κ Clock)
    (ii:M.mem i T.len)
    (s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i)
    (ab:LCAboveSet C D T.H T.len Clock fc g E):
    M.mem i E↔∃β val,LCProxyCodeRank C D s.c fc β∧Rd_entry_d s.a val g∧M.mem β val:=by
  obtain ⟨a,ak,ia⟩:=cf.1.2.2 i ii
  obtain ⟨L,lr,clk⟩:=cs.2 i ii a ia
  obtain rfl:=restriction_same C lr s.prev
  obtain rfl:=clock_compare C T.oθ (T.oθ.transitive T.κ T.kθ a ak) s.aθ clk s.clock
  refine (ab i).trans ⟨?_,fun ⟨β,val,rank,gv,cmp⟩=>⟨ii,s.a,s.e,s.c,s.U,β,val,ia,s.at',rank,gv,cmp⟩⟩
  rintro ⟨_,a',e,c,U,β,val,ia',at',rank,gv,cmp⟩
  obtain rfl:=cf.1.1.2 i s.a a' ia ia'
  obtain ⟨_,rfl,_⟩:=stamped_at_unique C T.hf.1 at' s.at'
  exact ⟨β,val,rank,gv,cmp⟩

#print axioms proxy_range_rank_transfer
#print axioms above_set_stage_read
end UltimateL.RouteCol.LCFD
