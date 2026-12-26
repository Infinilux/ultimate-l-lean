import ColumnZhuStablePacketBirth
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5500000

/-- Actual fixed stationary query read on the old queried real;
the exact stable-minimum result in the continuation extension gives
the literal sign, not merely existence of a successful formula. -/
theorem zhu_stable_continuation_actual_bit {w η U P L r o a deck u:M.Domain}
    (hw:M.IsOmega w)(empty:∀a,¬M.mem a o)
    (heights:M.IsSetFunctionFromTo J η w U)
    (prod:Fp_product_d Z w η P L)(rp:Rp_name_d Z w η P r)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)
    (e:FullMap M (extension_l M Z P L P G))
    (ground:∀c,Gval_d M P L P G c (e.map c))
    {R:(extension_l M Z P L P G).Domain}(rv:Qval_d M P L P G r R)
    {b:Fin 18→M.Domain}(bp:Rt_tuple_d b deck)(pack:KPair_d M a η deck)
    (d:ZhuStableDeck (extension_l M Z P L P G))
    (re:d.R=R)
    (pins:ZhuStableInnerPins (preserves_zf_l (prod.order_l Z) Z gen) (fun i=>e.map (b i)) d)
    {G':(extension_l M Z P L P G).Domain→Prop}
    (s:ZhuTraceGenericDeck (preserves_zf_l (prod.order_l Z) Z gen) d G')
    (pg:G' d.p)
    (badEq:ZhuBadRankPack (preserves_zf_l d.order (preserves_zf_l (prod.order_l Z) Z gen) s.gen)
      s.cert.w s.cert.lam s.cert.P s.cert.Q s.cert.C s.cert.NP s.cert.one s.cert.one s.cert.F s.cert.T)
    {β X:(extension_l M Z P L P G).Domain}
    (least:ZhuDeckLeast zhuCertTraceFormula d β X):
    ZhuStableContinuationQuery Z w a u↔(extension_l M Z P L P G).mem (e.map u) X:=by
  let ZE:=preserves_zf_l (prod.order_l Z) Z gen
  refine (zhu_stable_continuation_truth Z hw empty heights prod rp gen e ground rv pack).trans ?_
  rw [←re]
  exact zhu_stable_inner_actual_bit ZE d s pg badEq (zhu_trace_tuple_image e bp) pins least (e.map u) d.R

#print axioms zhu_stable_continuation_actual_bit
end UltimateL.RouteCol
