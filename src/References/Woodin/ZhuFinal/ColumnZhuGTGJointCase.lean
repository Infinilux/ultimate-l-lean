import ColumnZhuStableJointMinimum
import ColumnZhuCheckedTraceGeneric
import ColumnZhuGlobalCertEmbedImage
import ColumnZhuBadPackImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M N O E:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (V:O.Models ZF) (ZE:E.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP V)
local_alias "IE" => kp_pair_l (ZF.modelsKP ZE)
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

structure ZhuGTGGroundDeck (M:Structure.{0})(Z:M.Models ZF) where
  w : M.Domain
  U : M.Domain
  z : M.Domain
  cert : ZhuCheckedCertDeck Z w U z
  tr : ZhuCheckedTraceParams Z cert
  P : M.Domain
  L : M.Domain
  b : M.Domain
  p : M.Domain
  τ : M.Domain
  x : M.Domain
  f : M.Domain
  g : M.Domain
  ord : Cond_order_d M P L P
  bp : M.mem b P
  pp : M.mem p P
  top : ∀q,M.mem q P→Rd_entry_d q b L
  nt : Name_d M P τ

noncomputable def ZhuGTGGroundDeck.stable (d:ZhuGTGGroundDeck M Z):ZhuStableDeck M :=
  d.tr.stableDeck Z d.P d.L d.b d.p d.τ d.x d.f d.g d.ord d.bp d.pp d.top d.nt

/-- The actual old and evaluated tower certificates in the common
ground, BEFORE adjoining the shared analytic generic. Only ordinal
labels are moved. All effective name parameters are literal. -/
structure ZhuGTGGroundBridge (i:FullMap M O)(j:FullMap N O)
    (d:ZhuGTGGroundDeck M Z)(d':ZhuGTGGroundDeck N W) where
  omega:i.map d.w=j.map d'.w
  np:i.map d.cert.NP=j.map d'.cert.NP
  one:i.map d.cert.one=j.map d'.cert.one
  H:i.map d.tr.H=j.map d'.tr.H
  h:i.map d.tr.h=j.map d'.tr.h
  R:i.map d.tr.R=j.map d'.tr.R
  f:O.Domain
  ep:O.Domain
  eq:O.Domain
  ec:O.Domain
  lift:ZhuCertLift V (j.map d'.w) (i.map d.cert.lam) (i.map d.cert.P) (i.map d.cert.Q) (i.map d.cert.C)
    (j.map d'.cert.lam) (j.map d'.cert.P) (j.map d'.cert.Q) (j.map d'.cert.C) f ep eq ec
  nodes:∀r s,O.mem r (i.map d.cert.T)→O.mem s (j.map d'.cert.F)→
    Fseq_recode_d I ec r s→O.mem s (j.map d'.cert.T)

noncomputable def ZhuGTGGroundDeck.genericDeck (d:ZhuGTGGroundDeck M Z)
    {G:M.Domain→Prop}(gen:Generic_d M d.P d.L d.P G)
    (e:FullMap M (extension_l M Z d.P d.L d.P G))
    (ground:∀c,Gval_d M d.P d.L d.P G c (e.map c))
    (y:(extension_l M Z d.P d.L d.P G).Domain)
    (yv:Qval_d M d.P d.L d.P G d.τ y)
    (yr:(extension_l M Z d.P d.L d.P G).IsSetFunctionFromTo
      (kp_pair_l (ZF.modelsKP (preserves_zf_l d.ord Z gen))) y (e.map d.w) (e.map d.w)):
    ZhuTraceGenericDeck Z d.stable G :=
  zhu_checked_trace_generic Z d.tr d.P d.L d.b d.p d.τ d.x d.f d.g d.ord d.bp d.pp d.top d.nt gen e ground y yv yr

def ZhuGTGSourceBad {Z:M.Models ZF}{W:N.Models ZF}{i:FullMap M O}{j:FullMap N O}
    {d:ZhuStableDeck M}{d':ZhuStableDeck N}{β':N.Domain}
    (c:ZhuStableJointCase Z W i j d d' β'):Prop :=
  Nonempty (ZhuBadRankPack (preserves_zf_l d.order Z c.src.gen) c.src.cert.w c.src.cert.lam
    c.src.cert.P c.src.cert.Q c.src.cert.C c.src.cert.NP c.src.cert.one c.src.cert.one c.src.cert.F c.src.cert.T)

def ZhuGTGTargetBad {Z:M.Models ZF}{W:N.Models ZF}{i:FullMap M O}{j:FullMap N O}
    {d:ZhuStableDeck M}{d':ZhuStableDeck N}{β':N.Domain}
    (c:ZhuStableJointCase Z W i j d d' β'):Prop :=
  Nonempty (ZhuBadRankPack (preserves_zf_l d'.order W c.tgt.gen) c.tgt.cert.w c.tgt.cert.lam
    c.tgt.cert.P c.tgt.cert.Q c.tgt.cert.C c.tgt.cert.NP c.tgt.cert.one c.tgt.cert.one c.tgt.cert.F c.tgt.cert.T)

include V in
theorem zhu_gtg_joint_case (CE:E.Models ZFC)(i:FullMap M O)(j:FullMap N O)(k:FullMap O E)
    (d:ZhuGTGGroundDeck M Z)(d':ZhuGTGGroundDeck N W)
    (h:ZhuGTGGroundBridge Z W V i j d d') {β':N.Domain}
    {G:M.Domain→Prop}{G':N.Domain→Prop}
    (gen:Generic_d M d.P d.L d.P G)(gen':Generic_d N d'.P d'.L d'.P G')
    (si:FullMap (extension_l M Z d.P d.L d.P G) E)
    (ti:FullMap (extension_l N W d'.P d'.L d'.P G') E)
    (ip:∀a y,Gval_d M d.P d.L d.P G a y→si.map y=k.map (i.map a))
    (jp:∀a y,Gval_d N d'.P d'.L d'.P G' a y→ti.map y=k.map (j.map a))
    (sp:G d.p)(tp:G' d'.p)
    (cs:O.CardinalLessOrEqual I (j.map β') (j.map d'.w))
    {y:(extension_l M Z d.P d.L d.P G).Domain}{y':(extension_l N W d'.P d'.L d'.P G').Domain}
    (yv:Qval_d M d.P d.L d.P G d.τ y)(yv':Qval_d N d'.P d'.L d'.P G' d'.τ y')
    (yy:si.map y=ti.map y')
    (yr:E.IsSetFunctionFromTo IE (ti.map y') (k.map (j.map d'.w)) (k.map (j.map d'.w)))
    (earlier:∀e:FullMap M (extension_l M Z d.P d.L d.P G),
      ∀(ground:∀c,Gval_d M d.P d.L d.P G c (e.map c))
      (yr0:(extension_l M Z d.P d.L d.P G).IsSetFunctionFromTo
        (kp_pair_l (ZF.modelsKP (preserves_zf_l d.ord Z gen))) y (e.map d.w) (e.map d.w)),
      ∀r a,ZhuJointCertDeck.Hit (preserves_zf_l d.ord Z gen) (d.genericDeck Z gen e ground y yv yr0).cert r a→
        ∀b,(extension_l M Z d.P d.L d.P G).mem b a→
          ∃s,ZhuJointCertDeck.Hit (preserves_zf_l d.ord Z gen) (d.genericDeck Z gen e ground y yv yr0).cert s b):
    ∃c:ZhuStableJointCase Z W i j d.stable d'.stable β', c.G=G∧c.G'=G'∧ZhuGTGSourceBad c∧ZhuGTGTargetBad c:=by
  let V0:=preserves_zf_l d.ord Z gen
  let V1:=preserves_zf_l d'.ord W gen'
  obtain ⟨e,eg,_⟩:=zhu_actual_checked_map Z d.ord gen
  obtain ⟨e',eg',_⟩:=zhu_actual_checked_map W d'.ord gen'
  have irow a:=ip a (e.map a) (eg a)
  have jrow a:=jp a (e'.map a) (eg' a)
  let w1:=j.composed k
  have fun' : E.IsSetFunctionFromTo IE (ti.map y') (ti.map (e'.map d'.w)) (ti.map (e'.map d'.w)) := by
    simpa only [jrow] using yr
  have fun0 : E.IsSetFunctionFromTo IE (si.map y) (si.map (e.map d.w)) (si.map (e.map d.w)) := by
    simpa only [yy,irow,h.omega] using yr
  have r0:=fn0_function_l (ZF.modelsKP V0) ((image_fn0_weak_iff_l (ZF.modelsKP V0) ZE.1 si.map si.inj si.full).mpr
    (fn0_of_function_l (ZF.modelsKP ZE) fun0))
  have r1:=fn0_function_l (ZF.modelsKP V1) ((image_fn0_weak_iff_l (ZF.modelsKP V1) ZE.1 ti.map ti.inj ti.full).mpr
    (fn0_of_function_l (ZF.modelsKP ZE) fun'))
  let s:=d.genericDeck Z gen e eg y yv r0
  let t:=d'.genericDeck W gen' e' eg' y' yv' r1
  have ww:si.map s.cert.w=ti.map t.cert.w:=by
    change si.map (e.map d.w)=ti.map (e'.map d'.w)
    rw [irow,jrow,h.omega]
  have np:si.map s.cert.NP=ti.map t.cert.NP:=by
    change si.map (e.map d.cert.NP)=ti.map (e'.map d'.cert.NP)
    rw [irow,jrow,h.np]
  have one:si.map s.cert.one=ti.map t.cert.one:=by
    change si.map (e.map d.cert.one)=ti.map (e'.map d'.cert.one)
    rw [irow,jrow,h.one]
  have wo := image_omega_kp_l w1.map w1.inj w1.full W (ZF.modelsKP ZE) d'.cert.hw
  have bE:=zhu_bad_rank_pack_image W ZE w1 d'.cert.hw d'.cert.badEq
  have bS:=zhu_bad_rank_pack_image W ZE w1 d'.cert.hw d'.cert.badStrict
  have lf:=zhu_cert_lift_image V ZE k h.lift
  have oldF:=image_fseq_l Z V i.map i.inj i.full d.cert.hw
    (image_omega_kp_l i.map i.inj i.full Z (ZF.modelsKP V) d.cert.hw) d.cert.words
  have newF:=image_fseq_l W V j.map j.inj j.full d'.cert.hw
    (image_omega_kp_l j.map j.inj j.full W (ZF.modelsKP V) d'.cert.hw) d'.cert.words
  rw [h.omega] at oldF
  have ns:=zhu_cert_nodes_image V ZE k h.lift oldF (image_tree_l i.map i.inj i.full d.cert.tree) newF h.nodes
  obtain ⟨R,br⟩:=baire_exists_l IE ZE wo
  have bridge : ZhuJointCertBridge V0 V1 ZE si ti s.cert t.cert := by
    refine ⟨ww,np,one,yy,k.map h.f,k.map h.ep,k.map h.eq,k.map h.ec,?_,?_,R,?_,?_,w1.map d'.z,?_,?_,?_,?_⟩
    · change ZhuCertLift ZE (ti.map (e'.map d'.w)) (si.map (e.map d.cert.lam)) (si.map (e.map d.cert.P)) (si.map (e.map d.cert.Q)) (si.map (e.map d.cert.C))
        (ti.map (e'.map d'.cert.lam)) (ti.map (e'.map d'.cert.P)) (ti.map (e'.map d'.cert.Q)) (ti.map (e'.map d'.cert.C)) _ _ _ _
      simpa only [jrow,irow] using lf
    · intro r a rt af rec
      change E.mem r (si.map (e.map d.cert.T)) at rt
      change E.mem a (ti.map (e'.map d'.cert.F)) at af
      change E.mem a (ti.map (e'.map d'.cert.T))
      rw [irow] at rt
      rw [jrow] at af ⊢
      exact ns r a rt af rec
    · change Baire_d IE (ti.map (e'.map d'.w)) R
      rw [jrow]; exact br
    · change Dc_d IE (ti.map (e'.map d'.w))
      rw [jrow]; exact ZFC.dc_l IE CE wo
    · change E.mem (w1.map d'.z) (ti.map (e'.map d'.w))
      rw [jrow]; exact w1.mem.mpr d'.cert.zw
    · change w1.map d'.z≠ti.map (e'.map d'.cert.one)
      rw [jrow]; exact fun eq=>d'.cert.ne (w1.inj eq)
    · change ZhuBadRankPack ZE (ti.map (e'.map d'.w)) (ti.map (e'.map d'.cert.lam)) (ti.map (e'.map d'.cert.P)) (ti.map (e'.map d'.cert.Q)) (ti.map (e'.map d'.cert.C))
        (ti.map (e'.map d'.cert.NP)) (ti.map (e'.map d'.cert.one)) (ti.map (e'.map d'.cert.one)) (ti.map (e'.map d'.cert.F)) (ti.map (e'.map d'.cert.T))
      simpa only [jrow,w1,FullMap.composed] using bE
    · change ZhuBadRankPack ZE (ti.map (e'.map d'.w)) (ti.map (e'.map d'.cert.lam)) (ti.map (e'.map d'.cert.P)) (ti.map (e'.map d'.cert.Q)) (ti.map (e'.map d'.cert.C))
        (ti.map (e'.map d'.cert.NP)) (ti.map (e'.map d'.cert.one)) (w1.map d'.z) (ti.map (e'.map d'.cert.F)) (ti.map (e'.map d'.cert.T))
      simpa only [jrow,w1,FullMap.composed] using bS
  have same:ZhuTraceAlignment V0 V1 si ti s.frame t.frame:=by
    constructor
    · change si.map (e.map d.tr.H)=ti.map (e'.map d'.tr.H)
      rw [irow,jrow,h.H]
    · change si.map (e.map d.tr.h)=ti.map (e'.map d'.tr.h)
      rw [irow,jrow,h.h]
    · change si.map (e.map d.tr.R)=ti.map (e'.map d'.tr.R)
      rw [irow,jrow,h.R]
  have small:E.CardinalLessOrEqual IE (ti.map (e'.map β')) (ti.map t.cert.w):=by
    change E.CardinalLessOrEqual IE (ti.map (e'.map β')) (ti.map (e'.map d'.w))
    simp only [jrow]
    obtain ⟨f,fi⟩:=cs
    exact ⟨k.map f,image_injection_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) k.map k.inj k.full fi⟩
  let c:ZhuStableJointCase Z W i j d.stable d'.stable β':=
    ⟨E,ZE,k,G,G',s,t,si,ti,irow,jrow,sp,tp,bridge,same,small,earlier e eg r0⟩
  exact ⟨c,rfl,rfl,⟨zhu_bad_rank_pack_image Z V0 e d.cert.hw d.cert.badEq⟩,
    ⟨zhu_bad_rank_pack_image W V1 e' d'.cert.hw d'.cert.badEq⟩⟩

#print axioms zhu_gtg_joint_case
end UltimateL.RouteCol
