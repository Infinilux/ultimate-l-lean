import ColumnZhuGTGSourceRankInner
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M N:Structure.{0}}(Z:M.Models ZF)(CN:N.Models ZFC)
local_alias "W" => ZFC.models_zf_l CN
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
set_option maxHeartbeats 10000000
set_option maxRecDepth 7000

/-- The actual symmetric continuation of the original inaccessible
rank has both the finite TOP source assertion and the exact ORIGINAL
fixed sign for every checked old query. The upper stable E is never
assumed to be initially in the rank continuation. -/
theorem zhu_gtg_rank_continuation {w η U P L r o packet deck source:M.Domain}
    (hw:M.IsOmega w)(empty:∀a,¬M.mem a o)
    (heights:M.IsSetFunctionFromTo J η w U)
    (prod:Fp_product_d Z w η P L)(rp:Rp_name_d Z w η P r)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)
    (e:FullMap M (extension_l M Z P L P G))
    (ground:∀a,Gval_d M P L P G a (e.map a))
    {R:(extension_l M Z P L P G).Domain}(rv:Qval_d M P L P G r R)
    (pair:KPair_d M packet η deck)
    (j:FullMap (extension_l M Z P L P G) N)
    {m D:N.Domain}(reg:N.IsRegularCardinal I m)(str:N.IsStrongLimitCardinal I m)
    (rank:V_d I m D)(range:∀a,N.mem a D↔∃b,j.map b=a)
    (d:ZhuGTGGroundDeck (extension_l M Z P L P G) (preserves_zf_l (prod.order_l Z) Z gen))
    (above:N.mem (j.map d.w) m)(re:d.tr.R=R)
    {NP idx oo β:(extension_l M Z P L P G).Domain}
    (cl:ZhuGTGCertLaw (preserves_zf_l (prod.order_l Z) Z gen) d.U d.w d.z d.cert.lam d.cert.P d.cert.Q
      d.cert.C d.cert.F d.cert.T d.cert.NP d.cert.one d.cert.cr d.cert.cd)
    (tl:ZhuGTGTraceLaw (preserves_zf_l (prod.order_l Z) Z gen) d.w d.tr.H d.tr.h d.tr.R d.b NP idx oo d.P d.L d.τ d.p)
    (frame:EffQFrameLaw (preserves_zf_l (prod.order_l Z) Z gen) d.w d.z d.tr.H d.tr.h d.b idx NP oo)
    (tests:EffQDenseTests (preserves_zf_l (prod.order_l Z) Z gen) d.w d.tr.R d.tr.H d.b NP d.P d.L)
    (typed:ZhuGTGSourceReals d.w d.tr.R)
    (dp:Rt_tuple_d (zhuGTGDeckFields (preserves_zf_l (prod.order_l Z) Z gen) d NP idx oo) (e.map deck))
    (sp:Rt_tuple_d (fun i:Fin 7=>[e.map deck,d.U,d.z,d.cert.lam,d.cert.P,d.cert.Q,β].get i) (e.map source))
    {X:N.Domain}
    (least:ZhuDeckLeast zhuCertTraceFormula (d.stable.image (preserves_zf_l (prod.order_l Z) Z gen) W j)
      (j.map β) X)
    (earlier:ZhuEarlierForce (j.map d.P) (j.map d.L) (j.map d.b) (j.map d.p) (j.map d.τ) (j.map d.tr.packet))
    {G2:N.Domain→Prop}(gen2:Generic_d N (j.map d.P) (j.map d.L) (j.map d.P) G2)(pg2:G2 (j.map d.p)):
    ZhuGTGSourceTop Z w η source∧∀u,ZhuStableContinuationQuery Z w packet u↔N.mem (j.map (e.map u)) X:=by
  let ZE:=preserves_zf_l (prod.order_l Z) Z gen
  obtain ⟨B,Be,lo,ea,inner⟩:=zhu_gtg_source_rank_inner ZE CN j reg str rank range d above cl tl frame tests typed dp sp least earlier
  have top:ZhuGTGSourceTop Z w η source:=(zhu_gtg_source_top_truth Z hw empty heights prod rp gen e ground rv).mpr (re ▸ inner)
  have pins:ZhuStableInnerPins ZE (zhuGTGDeckFields ZE d NP idx oo) d.stable:=
    ⟨rfl,rfl,rfl,rfl,rfl,tl.2.2.2.2.2.1,d.tr.pack⟩
  have bm:N.mem (j.map β) D:=(range _).mpr ⟨β,rfl⟩
  refine ⟨top,fun u=>?_⟩
  exact (zhu_stable_continuation_truth Z hw empty heights prod rp gen e ground rv pair).trans
    (re ▸ zhu_rank_window_full_bit ZE CN j reg str rank range d above cl tl bm least gen2 pg2 dp pins (u:=e.map u) (free:=d.tr.R))

#print axioms zhu_gtg_rank_continuation
end UltimateL.RouteCol
