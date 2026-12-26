import ColumnZhuJointTraceCondition
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M N E:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(ZE:E.Models ZF)
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 5000000

include Z in
theorem zhu_trace_body_at_rank (d:ZhuJointCertDeck M Z)(p:ZhuTraceFrame Z d)
    {a b:M.Domain}(hit:ZhuJointCertDeck.Hit Z d b a):
    ∃X,p.Body Z a X∧M.MemberSubset X p.R:=by
  obtain ⟨S,C,a₀,D,F,v⟩:=eff_frame_enum Z p.eff
  obtain ⟨X,read⟩:=zhu_cert_trace_bits_exists Z d.w p.R F b
  exact ⟨X,⟨b,F,hit,eff_enum_witness Z v,read⟩,fun x xx=>((read x).mp xx).1⟩

include Z W ZE in
/-- Earlier-target candidates are transferred back using ONLY forward
certificate preservation at an existent source rank. No reverse
canonical-order embedding, or exhaustion of either entire order, is
required. Source uniqueness follows from the forward image and the
target BAD rank pack. -/
theorem zhu_joint_trace_condition_earlier
    (d:ZhuStableDeck M)(d':ZhuStableDeck N)
    {G:M.Domain→Prop}{G':N.Domain→Prop}
    (s:ZhuTraceGenericDeck Z d G)(t:ZhuTraceGenericDeck W d' G')
    (i:FullMap (extension_l M Z d.P d.L d.P G) E)
    (j:FullMap (extension_l N W d'.P d'.L d'.P G') E)
    (bridge:ZhuJointCertBridge (preserves_zf_l d.order Z s.gen) (preserves_zf_l d'.order W t.gen) ZE i j s.cert t.cert)
    (same:ZhuTraceAlignment (preserves_zf_l d.order Z s.gen) (preserves_zf_l d'.order W t.gen) i j s.frame t.frame)
    {a q:M.Domain}{a' B:N.Domain}
    (sq:G q)(tp:G' d'.p)
    (align:i.map (s.e.map a)=j.map (t.e.map a'))
    (small:E.CardinalLessOrEqual JE (j.map (t.e.map a')) (j.map t.cert.w))
    (coverage:∃b,ZhuJointCertDeck.Hit (preserves_zf_l d.order Z s.gen) s.cert b (s.e.map a))
    (stable:ZhuStableForce zhuCertTraceFormula d'.P d'.L d'.b d'.p d'.τ d'.a a' B):
    Nonempty (ZhuJointTrace Z zhuCertTraceFormula d.P d.L d.τ d.a a d.R q
      (fun r=>E.mem (i.map (s.e.map r)) (j.map (t.e.map B)))):=by
  let V:=preserves_zf_l d.order Z s.gen
  let V':=preserves_zf_l d'.order W t.gen
  have tb:=t.gen.upward d'.p d'.b tp d'.bp (d'.top d'.p d'.pp)
  have target:=zhu_stable_force_truth W _ zhuCertTraceFormula_closed d'.order t.gen tb tp t.e t.ground t.uv stable
  obtain ⟨b,hit⟩:=coverage
  obtain ⟨X,xb,sub⟩:=zhu_trace_body_at_rank V s.cert s.frame hit
  have truth:Formula.satisfies (⟨fun k=>[s.e.map a,X,s.e.map d.a,s.cert.y].get k,fun _=>s.e.map d.P⟩:
      Env (extension_l M Z d.P d.L d.P G) 4) zhuCertTraceFormula:=
    (zhu_trace_frame_read V s.frame s.packet _).mpr xb
  obtain ⟨Y,yes,eq,_,uniq⟩:=zhu_joint_trace_packed V V' ZE i j s.cert t.cert bridge s.frame t.frame same
    s.packet t.packet align small (s.e.map d.P) (t.e.map d'.P) truth
  obtain rfl:=uniq (t.e.map B) target
  refine ⟨⟨G,s.gen,sq,s.e,s.ground,s.cert.y,s.uv,X,s.real▸sub,truth,?_,?_⟩⟩
  · intro r _
    exact (i.mem.symm : _).trans (eq ▸ Iff.rfl)
  · intro X' x'
    obtain ⟨Y',yes',eq',_,_⟩:=zhu_joint_trace_packed V V' ZE i j s.cert t.cert bridge s.frame t.frame same
      s.packet t.packet align small (s.e.map d.P) (t.e.map d'.P) x'
    obtain rfl:=uniq Y' yes'
    exact i.inj (eq'.trans eq.symm)

#print axioms zhu_trace_body_at_rank
#print axioms zhu_joint_trace_condition_earlier
end UltimateL.RouteCol
