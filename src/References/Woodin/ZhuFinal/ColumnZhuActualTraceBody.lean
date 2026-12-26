import ColumnZhuOrderInitialOuter
import ColumnZhuTraceBitCode
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

include Z in
/-- Actual source of the single successful ordinal index, once the
genuine local class trace is captured. Every literal old real is an
effective output, and the rank-certificate system covers the actual
relative reals. Thus the original trace has a genuine whole-trace
code in the same relative model and an actual ordinal certificate. -/
theorem zhu_actual_trace_body (d:ZhuJointCertDeck M Z)(p:ZhuTraceFrame Z d)
    {U T a X:M.Domain}(seed:Seed (M:=M) U d.y T)
    (Hmem:La_d T p.H)(hmem:La_d T p.h)(aT:La_d T a)
    (sub:M.MemberSubset X p.R)
    (read:∀r,M.mem r p.R→(M.mem r a↔M.mem r X))
    (real:∀r,M.mem r p.R→Fn0_d d.w d.w r)
    (cover:∀r,M.mem r p.R→VpRudLe d.w p.H r d.y)
    (rank:∀b,La_d T b→Fn0_d d.w d.w b→∃β,ZhuJointCertDeck.Hit Z d b β):
    ∃β,M.IsOrdinal β∧p.Body Z β X:=by
  obtain ⟨S,C,p₀,D,F,v,fmem⟩:=eff_local_enum_relative Z seed d.hw Hmem hmem p.eff.tr p.eff.rud p.eff.wh
    p.eff.hf p.eff.ho d.yf
  obtain ⟨b,bmem,bf,br⟩:=zhu_trace_bit_code Z d.hw seed aT fmem
  obtain ⟨β,hit⟩:=rank b bmem bf
  have ob:M.IsOrdinal β:=by obtain ⟨_,_,r⟩:=hit;exact r.1
  refine ⟨β,ob,b,F,hit,eff_enum_witness Z v,?_⟩
  intro r
  constructor
  · intro rx
    have rr:=sub r rx
    obtain ⟨i,iw,ir⟩:=v.cover r (real r rr) (cover r rr)
    exact ⟨rr,i,iw,ir,(zhu_trace_bit_old_read br v.ff.1.2 iw ir).mpr ((read r rr).mpr rx)⟩
  · rintro ⟨rr,i,iw,ir,ip⟩
    exact (read r rr).mp ((zhu_trace_bit_old_read br v.ff.1.2 iw ir).mp ip)

#print axioms zhu_actual_trace_body
end UltimateL.RouteCol
