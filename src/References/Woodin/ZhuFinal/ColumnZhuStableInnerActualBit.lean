import ColumnZhuStableActualBit
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
set_option maxHeartbeats 4500000

structure ZhuStableInnerPins (a:Fin 18→M.Domain)(d:ZhuStableDeck M):Prop where
  b:d.b=a 3
  p:d.p=a 14
  x:d.x=a 15
  f:d.f=a 16
  g:d.g=a 17
  poset:ZhuStablePosetRead Z (a 0) d.R (a 1) (a 3) (a 4) (a 5) (a 6) d.P d.L d.τ
  trace:Rt_tuple_d (zhuStableTraceSlots a d.R) d.a

include Z in
theorem zhu_stable_inner_actual_bit (d:ZhuStableDeck M){G:M.Domain→Prop}
    (s:ZhuTraceGenericDeck Z d G)(pg:G d.p)
    (badEq:ZhuBadRankPack (preserves_zf_l d.order Z s.gen) s.cert.w s.cert.lam s.cert.P s.cert.Q s.cert.C
      s.cert.NP s.cert.one s.cert.one s.cert.F s.cert.T)
    {a:Fin 18→M.Domain}{deck β X:M.Domain}(pack:Rt_tuple_d a deck)
    (pins:ZhuStableInnerPins Z a d)
    (least:ZhuDeckLeast zhuCertTraceFormula d β X)(u free:M.Domain):
    Formula.satisfies (⟨fun i=>[d.R,deck,u].get i,fun _=>free⟩:Env M 3) zhuStableInnerFormula↔M.mem u X:=by
  have q:=zhu_stable_inner_pinned Z (u:=u) pack pins.poset pins.trace free
  rw [←pins.b,←pins.p,←pins.x,←pins.f,←pins.g] at q
  exact q.trans (zhu_stable_actual_bit Z d s pg badEq least u)

#print axioms zhu_stable_inner_actual_bit
end UltimateL.RouteCol
