import ColumnZhuGTGActualSign
import UBEffectiveQTargetTrace
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M N O:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(CO:O.Models ZFC)
local_alias "V" => ZFC.models_zf_l CO
local_alias "I" => kp_pair_l (ZF.modelsKP V)
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000

/-- Actual target trace and forcing are reconstructed from the
literal common R* and pinned effective frame, rather than
postulating a stable witness in the evaluated high model.
The only high tree map is the actual evaluated ordinal label map. -/
theorem zhu_gtg_target_sign {w η C A J:O.Domain}{Φ:List Lr_formula}
    {S:ZhuFiniteAdequateCapture CO w η C A Φ}(map:ZhuEvaluatedMap CO S J)(hw:O.IsOmega w)
    (i:FullMap M O)(j:FullMap N O)(d:ZhuGTGGroundDeck M Z)
    {a:Fin 18→M.Domain}{a':Fin 18→N.Domain}{deck u free:M.Domain}{deck' u' free':N.Domain}
    (pack:Rt_tuple_d a deck)(pack':Rt_tuple_d a' deck')
    (pins:ZhuStableInnerPins Z a d.stable)
    {z FNP idx o:M.Domain}
    (src:EffLiteralQSource Z d.w d.tr.R z d.tr.H d.tr.h d.b idx FNP o d.P d.L d.τ)
    (tr:ZhuGTGTraceLaw Z d.w d.tr.H d.tr.h d.tr.R d.b FNP idx o d.P d.L d.τ d.p)
    {U' z' L' P' Q' R':N.Domain}
    (cert':ZhuGTGCertLaw W U' (a' 0) z' L' P' Q' (a' 9) (a' 10) (a' 11)
      (a' 7) (a' 8) (a' 12) (a' 13))
    (typed':∀r,N.mem r R'→N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP W)) r (a' 0) (a' 0))
    (np':Npair_d (kp_pair_l (ZF.modelsKP W)) (a' 0) (a' 4))
    (w0:i.map d.w=w)(w1:j.map (a' 0)=w)
    (R:j.map R'=i.map d.tr.R)
    (H:j.map (a' 1)=i.map d.tr.H)(h:j.map (a' 2)=i.map d.tr.h)
    (b:j.map (a' 3)=i.map d.b)(np:j.map (a' 4)=i.map FNP)
    (ix:j.map (a' 5)=i.map idx)(oo:j.map (a' 6)=i.map o)
    (npc:j.map (a' 7)=i.map d.cert.NP)(one:j.map (a' 8)=i.map d.cert.one)
    (p:j.map (a' 14)=i.map d.p)
    (x:j.map (a' 15)=i.map d.x)(f:j.map (a' 16)=i.map d.f)(g:j.map (a' 17)=i.map d.g)
    (ll:Rd_entry_d (i.map d.cert.lam) (j.map L') J)
    (pp:Rd_entry_d (i.map d.cert.P) (j.map P') J)
    (qq:Rd_entry_d (i.map d.cert.Q) (j.map Q') J)
    (cc:Rd_entry_d (i.map d.cert.C) (j.map (a' 9)) J)
    (tt:Rd_entry_d (i.map d.cert.T) (j.map (a' 11)) J)
    {β X:M.Domain}{β':N.Domain}
    (be:i.map β=j.map β')
    (small:O.CardinalLessOrEqual I (j.map β') w)
    (cnt:∃f:Nat→O.Domain,Function.Surjective f)
    (earlier:ZhuEarlierForce d.P d.L d.b d.p d.τ d.tr.packet)
    (least:ZhuDeckLeast zhuCertTraceFormula d.stable β X)
    (uu:i.map u=j.map u'):
    Formula.satisfies (⟨fun t=>[d.tr.R,deck,u].get t,fun _=>free⟩:Env M 3) zhuStableInnerFormula↔
      Formula.satisfies (⟨fun t=>[R',deck',u'].get t,fun _=>free'⟩:Env N 3) zhuStableInnerFormula:=by
  obtain ⟨Q0,V0,τ0,p0,QY,VY,τY,law,_,_,iq,jq,iv,jv,it,jt,jp⟩:=
    zhu_gtg_target_trace_law Z W V i j tr src.typed src.np typed' np' (w1.trans w0.symm) R H h b np ix oo
  obtain rfl:=j.inj (jp.trans p.symm)
  obtain ⟨d',dw,dU,dz,dL,dP,dQ,dC,dF,dT,dNP,dOne,dcr,dcd,dH,dh,dR,dq,dv,dt,pins'⟩:=
    zhu_gtg_ground_deck_read W cert' law
  have ww:j.map d'.w=w:=dw.symm▸w1
  have r:i.map d.tr.R=j.map d'.tr.R:=dR.symm▸R.symm
  obtain ⟨bridge⟩:=zhu_gtg_evaluated_bridge Z W CO map hw i j d d' w0 ww
    (dNP.symm▸npc.symm) (dOne.symm▸one.symm) (dH.symm▸H.symm) (dh.symm▸h.symm) r
    (dL.symm▸ll) (dP.symm▸pp) (dQ.symm▸qq) (dC.symm▸cc) (dT.symm▸tt)
  have qp:i.map d.P=j.map d'.P:=dq.symm▸iq.trans jq.symm
  have ql:i.map d.L=j.map d'.L:=dv.symm▸iv.trans jv.symm
  have qt:i.map d.τ=j.map d'.τ:=dt.symm▸it.trans jt.symm
  have q0:i.map d.p=j.map d'.p:=by
    change i.map d.p=j.map d'.stable.p
    rw [pins'.p];exact p.symm
  have x0:i.map d.x=j.map d'.x:=by
    change i.map d.x=j.map d'.stable.x
    rw [pins'.x];exact x.symm
  have f0:i.map d.f=j.map d'.f:=by
    change i.map d.f=j.map d'.stable.f
    rw [pins'.f];exact f.symm
  have g0:i.map d.g=j.map d'.g:=by
    change i.map d.g=j.map d'.stable.g
    rw [pins'.g];exact g.symm
  have ss:O.CardinalLessOrEqual I (j.map β') (j.map d'.w):=ww.symm▸small
  have h:= (zhu_gtg_actual_sign Z W CO i j d d' bridge src qp ql qt q0 x0 f0 g0 be ss cnt
    earlier least (free:=free) (free':=free') pack pack' pins pins' uu).1
  exact dR▸h

#print axioms zhu_gtg_target_sign
end UltimateL.RouteCol
