import ColumnZhuStableEarlierRefine
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

/-- This PARTICULAR earlier-coverage sentence descends through the
actual rank-range map: the lower hit and its smaller index are
checked, the upper root is pulled back by the genuinely typed
arithmetic certificate (not by arbitrary first-order reflection). -/
theorem zhu_rank_joint_earlier_truth_down (d:ZhuStableDeck M)(d':ZhuStableDeck N)
    (j:FullMap M N)(v:ZhuRankJointGeneric Z W d d' j):
    Formula.satisfies (⟨fun k=>[v.e.map (j.map d.b),v.e.map (j.map d.b),v.e.map d'.a,v.u].get k,
      fun _=>v.e.map d'.P⟩:Env (extension_l N W d'.P d'.L d'.P v.G') 4) zhuEarlierTraceFormula→
    Formula.satisfies (⟨fun k=>[v.src.e.map d.b,v.src.e.map d.b,v.src.e.map d.a,v.src.cert.y].get k,
      fun _=>v.src.e.map d.P⟩:Env (extension_l M Z d.P d.L d.P v.G) 4) zhuEarlierTraceFormula:=by
  let V:=preserves_zf_l d.order Z v.src.gen
  let W':=preserves_zf_l d'.order W v.gen
  let a:=v.src.frame.image V W' v.t
  have pk:Rt_tuple_d (a.fields W') (v.t.map (v.src.e.map d.a)):=zhu_trace_tuple_image v.t v.src.packet
  intro h
  have eq:v.t.map (v.src.e.map d.a)=v.e.map d'.a:=(v.checks d.a).trans (congrArg v.e.map v.pack)
  have h':Formula.satisfies (⟨fun k=>[v.e.map (j.map d.b),v.e.map (j.map d.b),v.t.map
    (v.src.e.map d.a),v.t.map v.src.cert.y].get k,fun _=>v.e.map d'.P⟩:
      Env (extension_l N W d'.P d'.L d'.P v.G') 4) zhuEarlierTraceFormula:=by rw [eq,v.ue];exact h
  have up:∀r α,ZhuJointCertDeck.Hit W' (v.src.cert.image V W' v.t) r α→
      ∀b,(extension_l N W d'.P d'.L d'.P v.G').mem b α→
        ∃s,ZhuJointCertDeck.Hit W' (v.src.cert.image V W' v.t) s b:=
    (zhu_earlier_trace_frame_read W' a pk _).mp h'
  apply (zhu_earlier_trace_frame_read V v.src.frame v.src.packet _).mpr
  intro r α hit b ba
  obtain ⟨u,uc⟩:=up (v.t.map r) (v.t.map α)
    (zhu_global_cert_rank_image V W' v.t v.src.cert.frame hit) (v.t.map b) (v.t.mem.mpr ba)
  obtain ⟨s,_,sc⟩:=zhu_rank_range_certificate V W' v.t v.window v.src.cert uc
  exact ⟨s,sc⟩

include Z W in
theorem zhu_rank_earlier_force_down (d:ZhuStableDeck M)(d':ZhuStableDeck N)(j:FullMap M N)
    (bEq:j.map d.b=d'.b)
    (back:∀q,Below_d M d.P d.L d.P q d.p→∃v:ZhuRankJointGeneric Z W d d' j,v.G q)
    (src:ZhuEarlierForce d'.P d'.L d'.b d'.p d'.τ d'.a):
    ZhuEarlierForce d.P d.L d.b d.p d.τ d.a:=by
  apply zhu_stable_force_from_joint Z _ zhuEarlierTraceFormula_closed d.order d.bp d.pp d.top d.nt
  intro q qp
  obtain ⟨v,qg⟩:=back q qp
  have bg:=v.gen.upward d'.p d'.b v.tp d'.bp (d'.top d'.p d'.pp)
  have up:=zhu_stable_force_truth W _ zhuEarlierTraceFormula_closed d'.order v.gen bg v.tp v.e v.ground v.uv src
  have down:=zhu_rank_joint_earlier_truth_down Z W d d' j v (by rw [bEq];exact up)
  exact ⟨v.G,v.src.gen,qg,v.src.e,v.src.ground,v.src.cert.y,v.src.uv,down⟩
#print axioms zhu_rank_joint_earlier_truth_down
#print axioms zhu_rank_earlier_force_down
end UltimateL.RouteCol
