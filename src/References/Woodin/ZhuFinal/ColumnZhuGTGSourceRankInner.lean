import ColumnZhuGTGSourceBirth
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M N:Structure.{0}}(Z:M.Models ZF)(CN:N.Models ZFC)
local_alias "W" => ZFC.models_zf_l CN
local_alias "I" => kp_pair_l (ZF.modelsKP W)
set_option maxHeartbeats 8500000
set_option maxRecDepth 6500

def zhuGTGDeckFields (d:ZhuGTGGroundDeck M Z)(NP idx o:M.Domain):Fin 18→M.Domain:=fun i=>
  [d.w,d.tr.H,d.tr.h,d.b,NP,idx,o,d.cert.NP,d.cert.one,d.cert.C,d.cert.F,d.cert.T,d.cert.cr,d.cert.cd,d.p,d.x,d.f,d.g].get i

/-- All the literal lower source data are assembled in the actual
rank continuation quotient. Original stable rank and entire trace
are preserved, and earlier-force is descended at exactly the same
p0. No separate guessed source β or high query is introduced. -/
theorem zhu_gtg_source_rank_inner (j:FullMap M N){m D:N.Domain}
    (reg:N.IsRegularCardinal I m)(str:N.IsStrongLimitCardinal I m)
    (rank:V_d I m D)(range:∀a,N.mem a D↔∃x,j.map x=a)
    (d:ZhuGTGGroundDeck M Z)(above:N.mem (j.map d.w) m)
    {NP idx o:M.Domain}
    (cl:ZhuGTGCertLaw Z d.U d.w d.z d.cert.lam d.cert.P d.cert.Q d.cert.C d.cert.F d.cert.T
      d.cert.NP d.cert.one d.cert.cr d.cert.cd)
    (tl:ZhuGTGTraceLaw Z d.w d.tr.H d.tr.h d.tr.R d.b NP idx o d.P d.L d.τ d.p)
    (frame:EffQFrameLaw Z d.w d.z d.tr.H d.tr.h d.b idx NP o)
    (tests:EffQDenseTests Z d.w d.tr.R d.tr.H d.b NP d.P d.L)
    (typed:ZhuGTGSourceReals d.w d.tr.R)
    {β deck source:M.Domain}{X:N.Domain}
    (dp:Rt_tuple_d (zhuGTGDeckFields Z d NP idx o) deck)
    (sp:Rt_tuple_d (fun i:Fin 7=>[deck,d.U,d.z,d.cert.lam,d.cert.P,d.cert.Q,β].get i) source)
    (least:ZhuDeckLeast zhuCertTraceFormula (d.stable.image Z W j) (j.map β) X)
    (earlier:ZhuEarlierForce (j.map d.P) (j.map d.L) (j.map d.b) (j.map d.p) (j.map d.τ) (j.map d.tr.packet)):
    ∃B,j.map B=X∧ZhuDeckLeast zhuCertTraceFormula d.stable β B∧
      ZhuEarlierForce d.P d.L d.b d.p d.τ d.tr.packet∧
      Formula.satisfies (⟨fun i=>[d.tr.R,source].get i,fun _=>d.tr.R⟩:Env M 2) zhuGTGSourceInner:=by
  have βm: N.mem (j.map β) D:=(range _).mpr ⟨β,rfl⟩
  obtain ⟨b,B,be,Be,lo⟩:=zhu_rank_window_full_minimum Z CN j reg str rank range d above cl tl βm least
  have eq:b=β:=j.inj be
  subst b
  have e0:=zhu_rank_window_full_earlier Z CN j reg str rank range d above cl tl βm least earlier
  exact ⟨B,Be,lo,e0,zhu_gtg_source_inner_actual Z dp sp cl tl d.tr.pack lo e0 frame tests typed d.tr.R⟩
#print axioms zhu_gtg_source_rank_inner
end UltimateL.RouteCol
