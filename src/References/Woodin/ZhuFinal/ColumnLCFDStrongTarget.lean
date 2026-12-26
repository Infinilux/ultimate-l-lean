import ColumnLCFDStrongTargetCore
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem strong_target_exists {D D0 ext w R θ A P a b t u extra Ar J idx z o B T Qf Jf N G U
    Q H len Clock c g eta:M.Domain}
    (af:M.IsSetFunction I A) (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (md:LCSelectorMeta (M:=M) ext B T Qf Jf)
    (ct:M.mem c θ) (pc:LCProxyCoding C w R A c P a b t u N G U):
    ∃E,LCStrongTarget C D Q H len Clock c g eta E:=by
  obtainₛ E,er:=⟪r∈R | LCStrongRow(D,Q,H,len,Clock,c,g,eta,r)⟫
  refine ⟨E,fun r=>(er r).trans ⟨And.right,fun h=>⟨((strong_row_read C af pad pkt arith md ct pc).mp h).1,h⟩⟩⟩

/-- The actual coverage input is one genuine good-code comparison winner
for each rank below eta. No family of code representatives is selected.
Above eta we add only an actual witness for the whole stage set. -/
theorem strong_target_hit {D D0 ext w R θ A P a b t u extra Ar J idx z o B T Qf Jf N G U
    Q H len Clock c g eta E:M.Domain}
    (real:Baire_d I w R)
    (number:Gs_number_d I w T idx) (zw:M.mem z w) (ow:M.mem o w)
    (af:M.IsSetFunction I A) (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o)
    (md:LCSelectorMeta (M:=M) ext B T Qf Jf)
    (ct:M.mem c θ) (pc:LCProxyCoding C w R A c P a b t u N G U)
    (onto:M.IsSetSurjectiveOnto I N R c)
    (bs:M.MemberSubset B R) (bn:∃y,M.mem y B)
    (whole:LCGXLarge C w R Ar J Q H c len T z o len)
    (source:∀i,M.mem i c→M.mem i eta→∃fc Sel E0,M.mem fc R∧LCSelectorCode Z w R T Qf Jf fc Sel∧
      M.IsSetFunctionFromTo I Sel R R∧LCProxyCodeRank C D c fc i∧LCAboveSet C D H len Clock fc g E0∧
      LCGXLarge C w R Ar J Q H c len T z o E0)
    (target:LCStrongTarget C D Q H len Clock c g eta E):
    ∀i,M.mem i c→∃r,M.mem r R∧M.mem r E∧Rd_entry_d r i G:=by
  intro i ic
  by_cases ih:M.mem i eta
  · obtain ⟨fc,Sel,E0,fcr,sc,sf,rank,above,large⟩:=source i ic ih
    obtain ⟨y,yb⟩:=bn
    obtain ⟨x,xr,yx⟩:=sf.2.2 y (bs y yb)
    have xi:=((proxy_code_rank_read C real.1 af pad pkt md ct pc.1 sc).mp rank).2 y yb x yx
    have range:= (proxy_range_rank_read C real.1 pad pkt md sc).mpr ⟨rank,xr,y,yb,yx⟩
    obtain ⟨scode,code⟩:=gx_witness_code_exists C real number zw ow large
    obtain ⟨v,vr,spl2⟩:=gh_split_pair Z real fcr code.1
    obtain ⟨r,rr,spl1⟩:=gh_split_pair Z real xr vr
    have ri:Rd_entry_d r i G:=(pc.2.1.2 r i).mpr ⟨rr,ic,x,xr,v,vr,spl1,xi⟩
    have row:LCStrongRow C D Q H len Clock c g eta r:=
      (strong_row_read C af pad pkt arith md ct pc).mpr ⟨rr,x,xr,v,vr,fc,fcr,scode,code.1,
        i,ic,spl1,spl2,ri,.inl ⟨ih,range,E0,above,code⟩⟩
    exact ⟨r,rr,(target r).mpr row,ri⟩
  · obtain ⟨x,xr,xi⟩:=onto i ic
    obtain ⟨scode,code⟩:=gx_witness_code_exists C real number zw ow whole
    obtain ⟨v,vr,spl2⟩:=gh_split_pair Z real xr code.1
    obtain ⟨r,rr,spl1⟩:=gh_split_pair Z real xr vr
    have ri:Rd_entry_d r i G:=(pc.2.1.2 r i).mpr ⟨rr,ic,x,xr,v,vr,spl1,xi⟩
    have row:LCStrongRow C D Q H len Clock c g eta r:=
      (strong_row_read C af pad pkt arith md ct pc).mpr ⟨rr,x,xr,v,vr,x,xr,scode,code.1,
        i,ic,spl1,spl2,ri,.inr ⟨ih,code⟩⟩
    exact ⟨r,rr,(target r).mpr row,ri⟩

#print axioms strong_target_exists
#print axioms strong_target_hit
end UltimateL.RouteCol.LCFD
