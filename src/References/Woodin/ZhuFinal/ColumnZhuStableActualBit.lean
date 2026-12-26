import ColumnZhuStableJointMinimum
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
set_option maxHeartbeats 5000000

include Z in
theorem zhu_checked_generic_functional (d:ZhuStableDeck M){G:M.Domain→Prop}
    (s:ZhuTraceGenericDeck Z d G)
    (badEq:ZhuBadRankPack (preserves_zf_l d.order Z s.gen) s.cert.w s.cert.lam s.cert.P s.cert.Q s.cert.C
      s.cert.NP s.cert.one s.cert.one s.cert.F s.cert.T)
    (β:M.Domain):
    ∀X Y:(extension_l M Z d.P d.L d.P G).Domain,
      Formula.satisfies (⟨fun i=>[s.e.map β,X,s.e.map d.a,s.cert.y].get i,fun _=>s.e.map d.P⟩:
        Env (extension_l M Z d.P d.L d.P G) 4) zhuCertTraceFormula→
      Formula.satisfies (⟨fun i=>[s.e.map β,Y,s.e.map d.a,s.cert.y].get i,fun _=>s.e.map d.P⟩:
        Env (extension_l M Z d.P d.L d.P G) 4) zhuCertTraceFormula→X=Y:=by
  let V:=preserves_zf_l d.order Z s.gen
  intro X Y hx hy
  have eq:=zhu_bad_pack_equal V s.cert.frame badEq s.cert.hw s.cert.np s.cert.words s.cert.y
  exact zhu_cert_trace_body_unique V s.frame.eff.tr (fun b c bq cq=>eq b c (s.e.map β) bq cq)
    ((zhu_trace_frame_read V s.frame s.packet _).mp hx) ((zhu_trace_frame_read V s.frame s.packet _).mp hy)

include Z in
theorem zhu_stable_actual_bit (d:ZhuStableDeck M){G:M.Domain→Prop}
    (s:ZhuTraceGenericDeck Z d G)(pg:G d.p)
    (badEq:ZhuBadRankPack (preserves_zf_l d.order Z s.gen) s.cert.w s.cert.lam s.cert.P s.cert.Q s.cert.C
      s.cert.NP s.cert.one s.cert.one s.cert.F s.cert.T)
    {β X:M.Domain}(least:ZhuDeckLeast zhuCertTraceFormula d β X):
    ∀r,Formula.satisfies (zhuDeckQueryEnv d r) (zhuStableQueryFormula zhuCertTraceFormula)↔M.mem r X:=by
  have bg:=s.gen.upward d.p d.b pg d.bp (d.top d.p d.pp)
  intro r
  exact (zhuStableQueryFormula_read Z _ zhuCertTraceFormula_closed d r).trans
    (zhu_stable_bit_exact Z _ zhuCertTraceFormula_closed d least s.gen bg pg s.e s.ground s.uv
      (zhu_checked_generic_functional Z d s badEq β) r)

#print axioms zhu_checked_generic_functional
#print axioms zhu_stable_actual_bit
end UltimateL.RouteCol
