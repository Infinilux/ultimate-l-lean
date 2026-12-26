import ColumnLCFDGXThree
import ColumnLCFDStrongRangeTransfer
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCStrongBadPoint / lcStrongBadPoint_m (D H c g eη e eta i) in M using C,Z,I,Z.1 :=
  ⟪∃clk proxy v en α β r,LCProxyPriorClock(H,i,clk,proxy)∧rd_entry0_sat_l(clk,v,g)∧
    LCProxyEtaRank(D,proxy,eη,en)∧α∈en∧(v=α∨v∈α)∧β∈eta∧
    LCProxyFibreMember(D,proxy,e,α,r)∧LCProxyFibreMember(D,c,e,β,r)⟫

theorem strong_bad_exists (D H c g eη e eta S1:M.Domain):
    ∃Bad,∀i,M.mem i Bad↔M.mem i S1∧LCStrongBadPoint C D H c g eη e eta i:=by
  obtainₛ Bad,br:=⟪i∈S1 | LCStrongBadPoint(D,H,c,g,eη,e,eta,i)⟫
  exact ⟨Bad,br⟩

include C in
theorem proxy_pair_rank_read {w R c N G r α x y:M.Domain}
    (real:Baire_d I w R) (gc:VpPairNorm Z w R c N G)
    (sp:GhSplit Z w r x y) (ri:Rd_entry_d r α G):Rd_entry_d x α N:=by
  obtain ⟨_,_,x',_,y',_,spl,xα⟩:=(gc.2 r α).mp ri
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 sp spl
  exact xα

include C in
theorem proxy_pair_rank_unique {w R c N G r α β:M.Domain}
    (real:Baire_d I w R) (nf:M.IsSetFunction I N) (gc:VpPairNorm Z w R c N G)
    (ri:Rd_entry_d r α G) (rj:Rd_entry_d r β G):α=β:=by
  obtain ⟨_,_,x,_,y,_,sp,xα⟩:=(gc.2 r α).mp ri
  exact nf.2 x α β xα (proxy_pair_rank_read C real gc sp rj)

/-- Actual 5.32 subclaim for selected rows with a literal comparison
    winner. The counterstrategy contradiction uses the same f-code,
    the same range real x, and the reflected rank of that code. -/
theorem gx_strong_bad_not_large {w R θ A P a b t u extra Ar J idx z o e D D0 ext Pack c d0 Tfin Btop Qf Jf N G U
    Clock g eη eta S1 Bad Target:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (real:Baire_d I w R) (prod:M.IsCartesianProduct I Ar w w) (inj:M.IsSetInjectionFromTo I J Ar w)
    (pad:KPair_d M D D0 ext) (pack:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (arith:LCGXArithmetic (M:=M) extra Ar J idx z o) (md:LCSelectorMeta (M:=M) ext Btop Tfin Qf Jf)
    (zw:M.mem z w) (ow:M.mem o w) (ne:z≠o) (ct:M.mem c θ) (ck:M.mem T.κ c) (er:M.mem e R)
    (dr:M.mem d0 R) (dq:LCQuery (M:=M) T.Q T.H c d0)
    (space:Fseq_space_d I w w Tfin) (number:Gs_number_d I w Tfin idx)
    (ctx:CoherentContext C θ R T.P T.H T.len T.κ A)
    (pc:LCProxyCoding C w R A c P a b t u N G U)
    (cf:M.IsSetInjectionFromTo I Clock T.len T.κ) (cs:LCClockFunction (L:=M) T.H T.len T.κ Clock)
    (gf:M.IsSetFunctionFromTo I g T.κ T.κ)
    (safe:∀r,LCProxySelectedRow C D c e r→M.mem r Target)
    (target:LCStrongTarget C D T.Q T.H T.len Clock c g eta Target)
    (badread:∀i,M.mem i Bad↔M.mem i S1∧LCStrongBadPoint C D T.H c g eη e eta i)
    (deck:∀q,M.mem q R→∃r,M.mem r R∧∀H k,M.mem H T.X→M.mem k θ→
      (mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) r↔
        ∀s,M.mem s R→∀v,M.mem v R→GhSplit Z w v q s→
          Formula.satisfies (⟨fun i=>[v,H,k,D].get i,fun _=>D⟩:Env M 4) selected_child_formula→
          mixed_schema.denote (⟨fun i=>[H,k,Pack].get i,fun _=>Pack⟩:Env M 3) s)):
    ¬LCGXLarge C w R Ar J T.Q T.H c T.len Tfin z o Bad:=by
  have nf: M.IsSetFunction I N:=(ctx.rows c N pc.1 ⟨T.κ,ck⟩).1.1
  have source r β (row:LCSelectedFibreMember C D c e β r):
      ∃x v fc wc,M.mem x R∧M.mem v R∧M.mem fc R∧M.mem wc R∧
        GhSplit Z w r x v∧GhSplit Z w v fc wc∧
      ((M.mem β eta∧LCProxyRangeRank C D c fc β x∧∃E,LCAboveSet C D T.H T.len Clock fc g E∧
          LCGXWitnessCode C w R Ar J T.Q T.H c T.len Tfin idx z o E wc)∨
        (¬M.mem β eta∧LCGXWitnessCode C w R Ar J T.Q T.H c T.len Tfin idx z o T.len wc)):=by
    obtain ⟨sel,bc,rr,rg⟩:=(selected_fibre_read C pad pack ct ctx.af pc).mp row
    obtain ⟨_,x,xr,v,vr,fc,fcr,wc,wcr,j,jc,sp1,sp2,rj,rest⟩:=
      (strong_row_read C ctx.af pad pack arith md ct pc).mp ((target r).mp (safe r sel))
    obtain rfl:=proxy_pair_rank_unique C real nf pc.2.1 rg rj
    exact ⟨x,v,fc,wc,xr,vr,fcr,wcr,sp1,sp2,rest⟩
  apply gx_selected_disjoint_subclaim C T real prod inj pad pack arith zw ow ne ct er dr dq space number deck
  · intro r β x fc wc msg
    obtain ⟨rr,bc,fib,xr,fcr,wcr,v,vr,sp1,sp2⟩:=msg
    obtain ⟨x',v',fc',wc',_,_,_,_,s1,s2,rest⟩:=source r β fib
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 sp1 s1
    obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 sp2 s2
    exact rest.elim (fun ⟨_,_,E,_,win⟩=>⟨E,win⟩) (fun ⟨_,win⟩=>⟨T.len,win⟩)
  · intro i ii s _du ib
    obtain ⟨_,clk,proxy,v,en,α,β,r,prior,gv,et,ae,va,be,loc,top⟩:=(badread i).mp ib
    have clkθ:=T.oθ.transitive T.κ T.kθ clk (gf.input_mem_of_pairMember gv)
    obtain ⟨rfl,rfl⟩:=(proxy_prior_stage C T ii s clkθ).mp prior
    obtain ⟨x,y,fc,wc,xr,yr,fcr,wcr,sp1,sp2,rest⟩:=source r β top
    rcases rest with ⟨_,range,E,above,win⟩|⟨nb,_⟩
    · obtain ⟨N',G',U',pc',_⟩:=proxy_coding_exists C (P:=P) (a:=a) (b:=b) (t:=t) (u:=u) ctx.ad s.cθ
      obtain ⟨sl,ac,rr,rg⟩:=(selected_fibre_read C pad pack s.cθ ctx.af pc').mp loc
      obtain ⟨_,bc,_,_⟩:=(selected_fibre_read C pad pack ct ctx.af pc).mp top
      refine ⟨r,α,β,x,fc,wc,⟨rr,ac,loc,xr,fcr,wcr,y,yr,sp1,sp2⟩,
        ⟨rr,bc,top,xr,fcr,wcr,y,yr,sp1,sp2⟩,E,win,?_⟩
      intro ie
      obtain ⟨β',v',rank,gv',cmp⟩:=(above_set_stage_read C T cf cs ii s above).mp ie
      obtain rfl:=gf.1.2 s.a v v' gv gv'
      have xf:=proxy_range_rank_transfer C real.1 ctx.af pad pack md s.cθ pc'.1 range rank
      have xα:=proxy_pair_rank_read C real pc'.2.1 sp1 rg
      have n':M.IsSetFunction I N':=(ctx.rows s.c N' pc'.1 ⟨α,ac⟩).1.1
      obtain rfl:=n'.2 x α β' xα xf
      rcases va with eq|va'
      · exact KP.mem_irrefl_d K α ((Z.1.eq_of_same_members _ _ eq) ▸ cmp)
      · exact KP.mem_irrefl_d K α (((T.oθ.mem s.cθ).mem ac).transitive v va' α cmp)
    · exact (nb be).elim

#print axioms strong_bad_exists
#print axioms gx_strong_bad_not_large
end UltimateL.RouteCol.LCFD
