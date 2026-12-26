import ColumnZhuGTGDeckRankDown
import UBEffectiveQLiteralJointGeneric
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M N O:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(CO:O.Models ZFC)
local_alias "V" => ZFC.models_zf_l CO
local_alias "I" => kp_pair_l (ZF.modelsKP V)
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000

/-- The high original and evaluated continuation models have one
actual forcing on the literal same R*. For ANY chosen condition,
one actual ambient generic produces the joint case needed in the
fixed minimum proof; all effective old-real coverage is retained. -/
theorem zhu_gtg_joint_cases_actual
    (i:FullMap M O)(j:FullMap N O)(d:ZhuGTGGroundDeck M Z)(d':ZhuGTGGroundDeck N W)
    (bridge:ZhuGTGGroundBridge Z W V i j d d') {β':N.Domain}
    {z FNP idx o:M.Domain}
    (src:EffLiteralQSource Z d.w d.tr.R z d.tr.H d.tr.h d.b idx FNP o d.P d.L d.τ)
    (eqP:i.map d.P=j.map d'.P)(eqL:i.map d.L=j.map d'.L)
    (eqτ:i.map d.τ=j.map d'.τ)(eqp:i.map d.p=j.map d'.p)
    (small:O.CardinalLessOrEqual I (j.map β') (j.map d'.w))
    (cnt:∃f:Nat→O.Domain,Function.Surjective f)
    (earlier:∀{E:Structure.{0}}(_ZE:E.Models ZF)(k:FullMap O E)
      {G:M.Domain→Prop}(gen:Generic_d M d.P d.L d.P G)
      (s:FullMap (extension_l M Z d.P d.L d.P G) E)
      {y:(extension_l M Z d.P d.L d.P G).Domain}
      (yv:Qval_d M d.P d.L d.P G d.τ y)
      (_pg:G d.p)
      (_coverage:∀c,M.mem c d.tr.R→VpRudLe (k.map (i.map d.w)) (k.map (i.map d.tr.H)) (k.map (i.map c)) (s.map y))
      (e:FullMap M (extension_l M Z d.P d.L d.P G))
      (eg:∀c,Gval_d M d.P d.L d.P G c (e.map c))
      (yr:(extension_l M Z d.P d.L d.P G).IsSetFunctionFromTo
        (kp_pair_l (ZF.modelsKP (preserves_zf_l d.ord Z gen))) y (e.map d.w) (e.map d.w)),
      ∀r a,ZhuJointCertDeck.Hit (preserves_zf_l d.ord Z gen) (d.genericDeck Z gen e eg y yv yr).cert r a→
      ∀b,(extension_l M Z d.P d.L d.P G).mem b a→
        ∃r',ZhuJointCertDeck.Hit (preserves_zf_l d.ord Z gen) (d.genericDeck Z gen e eg y yv yr).cert r' b):
    (∀q,Below_d N d'.P d'.L d'.P q d'.p→
      ∃v:ZhuStableJointCase Z W i j d.stable d'.stable β',v.G' q∧ZhuGTGSourceBad v∧ZhuGTGTargetBad v)∧
    (∀q,Below_d M d.P d.L d.P q d.p→
      ∃v:ZhuStableJointCase Z W i j d.stable d'.stable β',v.G q∧ZhuGTGSourceBad v∧ZhuGTGTargetBad v):=by
  let Oq:=image_cond_order_l (ZF.modelsKP Z) V.1 i.map i.inj i.full d.ord
  obtain ⟨f,fs⟩:=cnt
  have supply (q:O.Domain)(qp:Below_d O (i.map d.P) (i.map d.L) (i.map d.P) q (i.map d.p)):
      ∃v:ZhuStableJointCase Z W i j d.stable d'.stable β',
        (∀a,i.map a=q→v.G a)∧(∀a,j.map a=q→v.G' a)∧ZhuGTGSourceBad v∧ZhuGTGTargetBad v:=by
    obtain ⟨G,g,qg⟩:=internal_generic_l Oq f fs qp.1 qp.2.1
    have pG:=g.upward q (i.map d.p) qg (i.mem.mpr d.pp) qp.2.2
    let E:=extension_l O V (i.map d.P) (i.map d.L) (i.map d.P) G
    let ZE:=preserves_zf_l Oq V g
    have CE:E.Models ZFC:=preserves_zfc_l Oq CO g
    obtain ⟨k,G1,rg,gm,gn,r,rr,cov,s,t,_,_,ip,jp,u,v,uv,vv,su,tv⟩:=
      eff_Q_literal_joint_generic Z W V i j CO src d'.ord Oq rfl eqP.symm rfl eqL.symm eqτ.symm d'.nt g
    have ps:E.mem (k.map (i.map d.p)) G1:=(rg _).mp pG
    have pt:E.mem (k.map (j.map d'.p)) G1:=eqp ▸ ps
    have yr:E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZE)) (t.map v) (k.map (j.map d'.w)) (k.map (j.map d'.w)):=by
      rw [tv,←bridge.omega]
      exact rr
    have cv c (cr:M.mem c d.tr.R):VpRudLe (k.map (i.map d.w)) (k.map (i.map d.tr.H)) (k.map (i.map c)) (s.map u):=by
      rw [su];exact cov c cr
    obtain ⟨a,ag,ag',bs,bt⟩:=zhu_gtg_joint_case Z W V ZE CE i j k d d' bridge gm gn s t ip jp ps pt small uv vv
      (su.trans tv.symm) yr (earlier ZE k gm s uv ps cv)
    exact ⟨a,fun p peq=>by rw [ag]; exact (rg _).mp (peq.symm ▸ qg),
      fun p peq=>by rw [ag'];exact (rg _).mp (peq.symm ▸ qg),bs,bt⟩
  constructor
  · intro q qp
    have qq:Below_d O (j.map d'.P) (j.map d'.L) (j.map d'.P) (j.map q) (j.map d'.p):=
      ⟨j.mem.mpr qp.1,fun eq=>qp.2.1 (j.inj eq),
        (image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP W)) V.1 ..).mp qp.2.2⟩
    obtain ⟨v,_,ok,bs,bt⟩:=supply (j.map q) (eqP.symm ▸ eqL.symm ▸ eqp.symm ▸ qq)
    exact ⟨v,ok q rfl,bs,bt⟩
  · intro q qp
    have qq:Below_d O (i.map d.P) (i.map d.L) (i.map d.P) (i.map q) (i.map d.p):=
      ⟨i.mem.mpr qp.1,fun eq=>qp.2.1 (i.inj eq),
        (image_entry_iff_l i.map i.inj i.full (KP.exists_pair (ZF.modelsKP Z)) V.1 ..).mp qp.2.2⟩
    obtain ⟨v,ok,_,bs,bt⟩:=supply (i.map q) qq
    exact ⟨v,ok q rfl,bs,bt⟩

#print axioms zhu_gtg_joint_cases_actual
end UltimateL.RouteCol
