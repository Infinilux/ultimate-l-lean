import ColumnZhuGTGJointCase
import ColumnZhuEvaluatedCertNodes
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M N O:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (CO:O.Models ZFC)
local_alias "V" => ZFC.models_zf_l CO
local_alias "I" => kp_pair_l (ZF.modelsKP V)
set_option maxHeartbeats 5000000

/-- Supply the actual ordinal-letter embedding from the common
evaluated stationary capture, rather than postulating agreement
of the two certificate trees on new reals. -/
theorem zhu_gtg_evaluated_bridge {w η C A J:O.Domain}{Φ:List Lr_formula}
    {S:ZhuFiniteAdequateCapture CO w η C A Φ}(map:ZhuEvaluatedMap CO S J)
    (hw:O.IsOmega w)(i:FullMap M O)(j:FullMap N O)
    (d:ZhuGTGGroundDeck M Z)(d':ZhuGTGGroundDeck N W)
    (w0:i.map d.w=w)(w1:j.map d'.w=w)
    (np:i.map d.cert.NP=j.map d'.cert.NP)
    (one:i.map d.cert.one=j.map d'.cert.one)
    (H:i.map d.tr.H=j.map d'.tr.H)(h:i.map d.tr.h=j.map d'.tr.h)(R:i.map d.tr.R=j.map d'.tr.R)
    (ll:Rd_entry_d (i.map d.cert.lam) (j.map d'.cert.lam) J)
    (pp:Rd_entry_d (i.map d.cert.P) (j.map d'.cert.P) J)
    (qq:Rd_entry_d (i.map d.cert.Q) (j.map d'.cert.Q) J)
    (cc:Rd_entry_d (i.map d.cert.C) (j.map d'.cert.C) J)
    (tt:Rd_entry_d (i.map d.cert.T) (j.map d'.cert.T) J):
    Nonempty (ZhuGTGGroundBridge Z W V i j d d'):=by
  have old:=zhu_global_cert_frame_image Z V i d.cert.frame
  have new:=zhu_global_cert_frame_image W V j d'.cert.frame
  have ow:=image_fseq_l Z V i.map i.inj i.full d.cert.hw
    (image_omega_kp_l i.map i.inj i.full Z (ZF.modelsKP V) d.cert.hw) d.cert.words
  have nw:=image_fseq_l W V j.map j.inj j.full d'.cert.hw
    (image_omega_kp_l j.map j.inj j.full W (ZF.modelsKP V) d'.cert.hw) d'.cert.words
  rw [w0] at old ow
  rw [w1] at new nw
  obtain ⟨f,ep,eq,ec,lf,ns⟩:=zhu_evaluated_cert_embedding CO map hw old new ll pp qq cc tt ow nw
    (image_tree_l i.map i.inj i.full d.cert.tree)
  exact ⟨⟨w0.trans w1.symm,np,one,H,h,R,f,ep,eq,ec,w1.symm ▸ lf,ns⟩⟩

#print axioms zhu_gtg_evaluated_bridge
end UltimateL.RouteCol
