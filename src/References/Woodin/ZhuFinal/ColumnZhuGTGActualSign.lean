import ColumnZhuGTGStableSign
import ColumnZhuStableEarlierRefine
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M N O:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(CO:O.Models ZFC)
local_alias "V" => ZFC.models_zf_l CO
local_alias "I" => kp_pair_l (ZF.modelsKP V)
set_option maxHeartbeats 7500000

/-- Final actual comparison of the two finite inner-query signs
from the captured same-R* models. The earlier-rank condition is
the single actual refined p0 force, not a hypothesis on arbitrary
generic choices. All joint generics and BAD witnesses are built. -/
theorem zhu_gtg_actual_sign
    (i:FullMap M O)(j:FullMap N O)(d:ZhuGTGGroundDeck M Z)(d':ZhuGTGGroundDeck N W)
    (bridge:ZhuGTGGroundBridge Z W V i j d d') {β X:M.Domain}{β':N.Domain}
    {z FNP idx o:M.Domain}
    (src:EffLiteralQSource Z d.w d.tr.R z d.tr.H d.tr.h d.b idx FNP o d.P d.L d.τ)
    (eqP:i.map d.P=j.map d'.P)(eqL:i.map d.L=j.map d'.L)
    (eqτ:i.map d.τ=j.map d'.τ)(eqp:i.map d.p=j.map d'.p)
    (x:i.map d.x=j.map d'.x)(f:i.map d.f=j.map d'.f)(g:i.map d.g=j.map d'.g)
    (be:i.map β=j.map β')
    (small:O.CardinalLessOrEqual I (j.map β') (j.map d'.w))
    (cnt:∃f:Nat→O.Domain,Function.Surjective f)
    (earlier:ZhuEarlierForce d.P d.L d.b d.p d.τ d.tr.packet)
    (least:ZhuDeckLeast zhuCertTraceFormula d.stable β X)
    {a:Fin 18→M.Domain}{a':Fin 18→N.Domain}{deck u free:M.Domain}{deck' u' free':N.Domain}
    (pack:Rt_tuple_d a deck)(pack':Rt_tuple_d a' deck')
    (pins:ZhuStableInnerPins Z a d.stable)(pins':ZhuStableInnerPins W a' d'.stable)
    (uu:i.map u=j.map u'):
    (Formula.satisfies (⟨fun t=>[d.tr.R,deck,u].get t,fun _=>free⟩:Env M 3) zhuStableInnerFormula↔
      Formula.satisfies (⟨fun t=>[d'.tr.R,deck',u'].get t,fun _=>free'⟩:Env N 3) zhuStableInnerFormula)∧
    ∃B,i.map X=j.map B∧ZhuDeckLeast zhuCertTraceFormula d'.stable β' B:=by
  obtain ⟨forward,reverse⟩:=zhu_gtg_joint_cases_actual Z W CO i j d d' bridge src eqP eqL eqτ eqp small cnt
    (by
      intro E ZE k G gen si y yv pg cov e eg yr
      let s:=d.genericDeck Z gen e eg y yv yr
      have bg:=gen.upward d.p d.b pg d.bp (d.top d.p d.pp)
      have truth:=zhu_stable_force_truth Z zhuEarlierTraceFormula zhuEarlierTraceFormula_closed d.ord gen bg pg e eg yv earlier
      exact (zhu_earlier_trace_frame_read (preserves_zf_l d.ord Z gen) s.frame s.packet _).mp truth)
  exact zhu_gtg_stable_sign Z W V i j d d' bridge.R x f g be least forward reverse pack pack' pins pins' uu

#print axioms zhu_gtg_actual_sign
end UltimateL.RouteCol
