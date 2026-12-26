import ColumnZhuStableContinuationTruth
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M N O:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(V:O.Models ZF)
set_option maxHeartbeats 7000000
set_option maxRecDepth 5000

structure ZhuStableJointCase (i:FullMap M O)(j:FullMap N O)(d:ZhuStableDeck M)(d':ZhuStableDeck N)(β':N.Domain) where
  E:Structure.{0}
  ZE:E.Models ZF
  k:FullMap O E
  G:M.Domain→Prop
  G':N.Domain→Prop
  src:ZhuTraceGenericDeck Z d G
  tgt:ZhuTraceGenericDeck W d' G'
  si:FullMap (extension_l M Z d.P d.L d.P G) E
  ti:FullMap (extension_l N W d'.P d'.L d'.P G') E
  ip:∀a,si.map (src.e.map a)=k.map (i.map a)
  jp:∀a,ti.map (tgt.e.map a)=k.map (j.map a)
  sp:G d.p
  tp:G' d'.p
  bridge:ZhuJointCertBridge (preserves_zf_l d.order Z src.gen) (preserves_zf_l d'.order W tgt.gen) ZE si ti src.cert tgt.cert
  same:ZhuTraceAlignment (preserves_zf_l d.order Z src.gen) (preserves_zf_l d'.order W tgt.gen) si ti src.frame tgt.frame
  small:E.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZE)) (ti.map (tgt.e.map β')) (ti.map tgt.cert.w)
  earlier:∀r a,ZhuJointCertDeck.Hit (preserves_zf_l d.order Z src.gen) src.cert r a→
    ∀b,(extension_l M Z d.P d.L d.P G).mem b a→∃s,ZhuJointCertDeck.Hit (preserves_zf_l d.order Z src.gen) src.cert s b

theorem zhu_joint_trace_read_congr {φ:Formula 1 4}{P L τ a β R q:M.Domain}{S S':M.Domain→Prop}
    (h:Nonempty (ZhuJointTrace Z φ P L τ a β R q S))(eq:∀r,M.mem r R→(S r↔S' r)):
    Nonempty (ZhuJointTrace Z φ P L τ a β R q S'):=by
  obtain ⟨v⟩:=h
  exact ⟨⟨v.G,v.gen,v.hit,v.e,v.ground,v.u,v.uv,v.X,v.sub,v.truth,
    fun r rr=>(v.read r rr).trans (eq r rr),v.unique⟩⟩

include Z W V in
/-- The actual stable least transfer through the concrete joint
generic cases. The earlier reverse leg uses ONLY the original
source's earlier-rank coverage and the same forward embedding;
no arbitrary target order exhaustion. -/
theorem zhu_stable_joint_minimum (i:FullMap M O)(j:FullMap N O)(d:ZhuStableDeck M)(d':ZhuStableDeck N)
    (r:i.map d.R=j.map d'.R)(xx:i.map d.x=j.map d'.x)
    (ff:i.map d.f=j.map d'.f)(gg:i.map d.g=j.map d'.g)
    {β X:M.Domain}{β':N.Domain}(be:i.map β=j.map β')
    (least:ZhuDeckLeast zhuCertTraceFormula d β X)
    (forward:∀q,Below_d N d'.P d'.L d'.P q d'.p→
      ∃v:ZhuStableJointCase Z W i j d d' β',v.G' q)
    (reverse:∀q,Below_d M d.P d.L d.P q d.p→
      ∃v:ZhuStableJointCase Z W i j d d' β',v.G q):
    ∃B,i.map X=j.map B∧ZhuDeckLeast zhuCertTraceFormula d' β' B:=by
  apply zhu_stable_min_transfer Z W V zhuCertTraceFormula zhuCertTraceFormula_closed i j d d' r xx ff gg be least
  · intro q qp
    obtain ⟨v,qg⟩:=forward q qp
    have align:v.si.map (v.src.e.map β)=v.ti.map (v.tgt.e.map β'):=by rw [v.ip,v.jp,be]
    have hit:=zhu_joint_trace_condition_forward Z W v.ZE d d' v.src v.tgt v.si v.ti v.bridge v.same v.sp qg align v.small least.1.2.2
    exact zhu_joint_trace_read_congr W hit (fun a _=>by rw [v.jp,v.ip];exact v.k.mem)
  · intro γ γ' B γβ γβ' eq cand q qp
    obtain ⟨v,qg⟩:=reverse q qp
    let S:=preserves_zf_l d.order Z v.src.gen
    let T:=preserves_zf_l d'.order W v.tgt.gen
    let K:=ZF.modelsKP v.ZE
    let J:=kp_pair_l K
    have ob:O.IsOrdinal (i.map β):=(KP.kp_ord_image_l (ZF.modelsKP Z) (ZF.modelsKP V) i.map i.inj i.full).mp least.1.1
    have obE:v.E.IsOrdinal (v.ti.map (v.tgt.e.map β')):=by
      rw [v.jp,←be]
      exact (KP.kp_ord_image_l (ZF.modelsKP V) K v.k.map v.k.inj v.k.full).mp ob
    have gβ:v.E.mem (v.ti.map (v.tgt.e.map γ')) (v.ti.map (v.tgt.e.map β')):=
      v.ti.mem.mpr (v.tgt.e.mem.mpr γβ')
    have sb:v.E.CardinalLessOrEqual J (v.ti.map (v.tgt.e.map γ')) (v.ti.map v.tgt.cert.w):=by
      obtain ⟨f,fi⟩:=v.small
      obtain ⟨h,hi⟩:=ZF.exists_inclusionInjection v.ZE J (obE.transitive.memberSubset gβ)
      exact ZF.exists_compositionInjection v.ZE J hi fi
    have bg:=v.src.gen.upward d.p d.b v.sp d.bp (d.top d.p d.pp)
    have truth:=zhu_stable_force_truth Z _ zhuCertTraceFormula_closed d.order v.src.gen bg v.sp v.src.e v.src.ground v.src.uv least.1.2.2
    obtain ⟨b,F,hit,_,_⟩:=(zhu_trace_frame_read S v.src.frame v.src.packet _).mp truth
    have coverage:=v.earlier b (v.src.e.map β) hit (v.src.e.map γ) (v.src.e.mem.mpr γβ)
    have align:v.si.map (v.src.e.map γ)=v.ti.map (v.tgt.e.map γ'):=by rw [v.ip,v.jp,eq]
    have hi:=zhu_joint_trace_condition_earlier Z W v.ZE d d' v.src v.tgt v.si v.ti v.bridge v.same qg v.tp align sb coverage cand.2.2
    exact zhu_joint_trace_read_congr Z hi (fun a _=>by rw [v.ip,v.jp];exact v.k.mem)

#print axioms zhu_joint_trace_read_congr
#print axioms zhu_stable_joint_minimum
end UltimateL.RouteCol
