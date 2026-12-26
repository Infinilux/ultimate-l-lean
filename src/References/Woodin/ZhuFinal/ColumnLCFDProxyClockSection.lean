import ColumnLCFDProxyRankReflection
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include C in
theorem proxy_rank_mem {D c code α:M.Domain}
    (h:LCProxyCodeRank C D c code α):M.mem α c:=by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,b,_,_,_⟩:=h
  exact b

/-- Actual partial function g_code, with the stamped clock (not an
external stage label) as domain. Every stage row is read both ways. -/
theorem proxy_clock_section_exists {w R θ Ar J Pack D D0 ext A P a b t u extra B Tfin Qf Jf code G:M.Domain}
    (T:FixedReflection C mixed_schema Pack θ R w Ar J)
    (ctx:CoherentContext C θ R T.P T.H T.len T.κ A)
    (hw:M.IsOmega w)
    (pad:KPair_d M D D0 ext)
    (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (md:LCSelectorMeta (M:=M) ext B Tfin Qf Jf)
    (sc:LCSelectorCode Z w R Tfin Qf Jf code G)
    (gf:M.IsSetFunctionFromTo I G R R)
    (bs:M.MemberSubset B R) (bn:∃y,M.mem y B):
    ∃Clock Dom F,LCClockFunction (L:=M) T.H T.len T.κ Clock∧M.IsSetInjectionFromTo I Clock T.len T.κ∧
      M.MemberSubset Dom T.κ∧M.IsSetFunctionFromTo I F Dom T.κ∧
      (∀a α,Rd_entry_d a α F↔M.mem a T.κ∧M.mem α T.κ∧LCProxyClockRank C D T.H T.len Clock code a α)∧
      ∀i,M.mem i T.len→∀s:StampedStage C T.Q θ R T.P T.F T.H T.len T.κ i,
        ∀α,Rd_entry_d s.a α F↔LCProxyCodeRank C D s.c code α:=by
  obtain ⟨Clock,cs,cf,_⟩:=clock_function_exists C T
  have un a α β (la:LCProxyClockRank C D T.H T.len Clock code a α)
      (lb:LCProxyClockRank C D T.H T.len Clock code a β):α=β:=by
    obtain ⟨i,ii,ia,e,c,U,at',r1⟩:=la
    obtain ⟨j,jj,ja,e',c',U',at'',r2⟩:=lb
    obtain rfl:=cf.2 i j a ia ja
    obtain ⟨_,rfl,_⟩:=stamped_at_unique C T.hf.1 at' at''
    obtain ⟨s⟩:=T.stage i ii
    obtain ⟨_,rfl,_⟩:=stamped_at_unique C T.hf.1 s.at' at'
    obtain ⟨N,cn⟩:=(ctx.ad s.c).mp s.cθ
    have nf:=(ctx.rows s.c N cn ⟨α,proxy_rank_mem C r1⟩).1.1
    exact proxy_code_rank_unique C hw ctx.af pad pkt md s.cθ cn sc nf gf bs bn r1 r2
  obtainₛ Dom,dr:=⟪a∈T.κ | ∃α∈T.κ,LCProxyClockRank(D,T.H,T.len,Clock,code,a,α)⟫
  obtainₛ (point) F,ff,fr:=⟪a∈Dom ↦ α∈T.κ | LCProxyClockRank(D,T.H,T.len,Clock,code,a,α)∧α∈T.κ⟫ using I
  case total =>
    intro a ad
    obtain ⟨_,α,ak,read⟩:=(dr a).mp ad
    exact ⟨α,read,ak⟩
  have read a α:Rd_entry_d a α F↔M.mem a T.κ∧M.mem α T.κ∧LCProxyClockRank C D T.H T.len Clock code a α:=by
    refine (fr a α).trans ⟨fun h=>⟨((dr a).mp h.1).1,h.2.2,h.2.1⟩,?_⟩
    rintro ⟨ak,bk,r⟩
    exact ⟨(dr a).mpr ⟨ak,α,bk,r⟩,r,bk⟩
  refine ⟨Clock,Dom,F,cs,cf,fun a ad=>((dr a).mp ad).1,ff,read,?_⟩
  intro i ii s α
  have localRead:=proxy_clock_stage_read C T cf cs ii s (D:=D) (code:=code) (α:=α)
  exact (read s.a α).trans ⟨fun h=>localRead.mp h.2.2,fun h=>⟨s.aκ,
    (T.oθ.mem T.kθ).transitive s.c s.cκ α (proxy_rank_mem C h),localRead.mpr h⟩⟩

#print axioms proxy_rank_mem
#print axioms proxy_clock_section_exists
end UltimateL.RouteCol.LCFD
