import ColumnZhuJointTracePacked
import ColumnZhuStableMinTransfer
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M N E:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(ZE:E.Models ZF)
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 5000000

/-- Ground data and its actual generic interpretation. In particular,
the certificate packet is checked but the generator is its actual
generic value. This attaches no artificial name for the trace. -/
structure ZhuTraceGenericDeck (d:ZhuStableDeck M)(G:M.Domain→Prop) where
  gen:Generic_d M d.P d.L d.P G
  e:FullMap M (extension_l M Z d.P d.L d.P G)
  ground:∀x,Gval_d M d.P d.L d.P G x (e.map x)
  cert:ZhuJointCertDeck (extension_l M Z d.P d.L d.P G) (preserves_zf_l d.order Z gen)
  frame:ZhuTraceFrame (preserves_zf_l d.order Z gen) cert
  packet:Rt_tuple_d (frame.fields (preserves_zf_l d.order Z gen)) (e.map d.a)
  real:frame.R=e.map d.R
  uv:Qval_d M d.P d.L d.P G d.τ cert.y

include Z W ZE in
theorem zhu_joint_trace_condition_forward
    (d:ZhuStableDeck M)(d':ZhuStableDeck N)
    {G:M.Domain→Prop}{G':N.Domain→Prop}
    (s:ZhuTraceGenericDeck Z d G)(t:ZhuTraceGenericDeck W d' G')
    (i:FullMap (extension_l M Z d.P d.L d.P G) E)
    (j:FullMap (extension_l N W d'.P d'.L d'.P G') E)
    (bridge:ZhuJointCertBridge (preserves_zf_l d.order Z s.gen) (preserves_zf_l d'.order W t.gen) ZE i j s.cert t.cert)
    (same:ZhuTraceAlignment (preserves_zf_l d.order Z s.gen) (preserves_zf_l d'.order W t.gen) i j s.frame t.frame)
    {a X:M.Domain}{a' q:N.Domain}
    (sp:G d.p)(tq:G' q)
    (align:i.map (s.e.map a)=j.map (t.e.map a'))
    (small:E.CardinalLessOrEqual JE (j.map (t.e.map a')) (j.map t.cert.w))
    (stable:ZhuStableForce zhuCertTraceFormula d.P d.L d.b d.p d.τ d.a a X):
    Nonempty (ZhuJointTrace W zhuCertTraceFormula d'.P d'.L d'.τ d'.a a' d'.R q
      (fun r=>E.mem (j.map (t.e.map r)) (i.map (s.e.map X)))):=by
  let V:=preserves_zf_l d.order Z s.gen
  let V':=preserves_zf_l d'.order W t.gen
  have sb:=s.gen.upward d.p d.b sp d.bp (d.top d.p d.pp)
  have hit:=zhu_stable_force_truth Z _ zhuCertTraceFormula_closed d.order s.gen sb sp s.e s.ground s.uv stable
  obtain ⟨Y,yes,eq,sub,uniq⟩:=zhu_joint_trace_packed V V' ZE i j s.cert t.cert bridge s.frame t.frame same
    s.packet t.packet align small (s.e.map d.P) (t.e.map d'.P) hit
  refine ⟨⟨G',t.gen,tq,t.e,t.ground,t.cert.y,t.uv,Y,t.real▸sub,yes,?_,uniq⟩⟩
  intro r _
  exact (j.mem.symm : _).trans (eq.symm ▸ Iff.rfl)

#print axioms zhu_joint_trace_condition_forward
end UltimateL.RouteCol
