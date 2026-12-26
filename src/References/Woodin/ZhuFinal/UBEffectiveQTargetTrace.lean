import UBEffectiveQFrameCapture
import UBEffectiveJointPoset
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.Model.Forcing.Internal
variable {M N Y:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (ZY:Y.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K0" => ZF.modelsKP W
local_alias "I" => kp_pair_l K0
local_alias "KY" => ZF.modelsKP ZY
local_alias "JY" => kp_pair_l KY
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

include Z W ZY in
/-- Recompute the literal old-code analytic forcing and its true
name in the current D1 model. The actual old D0 trace law plus
the shared checked frame determines the same ambient Q, V, τ.
The literal old p0 is retrieved in D1 from common Q itself.
No AD or density premise in D1 is required. -/
theorem zhu_gtg_target_trace_law (i:FullMap M Y)(j:FullMap N Y)
    {w R H h F idx NP o Q V τ p:M.Domain}
    {w0 R0 H0 h0 F0 idx0 NP0 o0:N.Domain}
    (src:ZhuGTGTraceLaw Z w H h R F NP idx o Q V τ p)
    (typed:∀r,M.mem r R→M.IsSetFunctionFromTo J r w w)(np:Npair_d J w NP)
    (typed0:∀r,N.mem r R0→N.IsSetFunctionFromTo I r w0 w0)(np0:Npair_d I w0 NP0)
    (pinw:j.map w0=i.map w)(pinR:j.map R0=i.map R)(pinH:j.map H0=i.map H)
    (pinh:j.map h0=i.map h)(pinF:j.map F0=i.map F)(pinN:j.map NP0=i.map NP)
    (pinidx:j.map idx0=i.map idx)(pino:j.map o0=i.map o):
    ∃Q0 V0 τ0 p0:N.Domain,∃QY VY τY:Y.Domain,
      ZhuGTGTraceLaw W w0 H0 h0 R0 F0 NP0 idx0 o0 Q0 V0 τ0 p0∧
      Cond_order_d Y QY VY QY∧Y.mem (i.map F) QY∧
      i.map Q=QY∧j.map Q0=QY∧i.map V=VY∧j.map V0=VY∧
      i.map τ=τY∧j.map τ0=τY∧j.map p0=i.map p:=by
  obtain ⟨ht,hr,wh,hf,ho,law,ord,bp,pp,top⟩:=src
  obtain ⟨qr,vr,orr,nm,rows⟩:=law
  have name:EffDigitName Z w R F NP Q F τ:=⟨nm,rows⟩
  obtain ⟨QY,VY,qrY,vrY,ordY,relY⟩:=eff_coded_poset_exists ZY (w:=i.map w)
    (R:=i.map R) (H:=i.map H) (F:=i.map F) (N:=i.map NP) (idx:=i.map idx) (o:=i.map o)
  obtain ⟨iq,iv⟩:=eff_coded_image Z ZY i typed np qr orr vr qrY vrY relY
  have topY:Y.mem (i.map F) QY:=iq ▸ i.mem.mpr bp
  obtain ⟨τY,nameY⟩:=eff_digit_name_exists ZY (w:=i.map w) (R:=i.map R) (F:=i.map F) (N:=i.map NP) topY
  have it:i.map τ=τY:=eff_digit_name_image ZY Z i typed np name (iq.symm ▸ nameY)
  obtain ⟨Q0,V0,q0,v0,ord0,rel0⟩:=eff_coded_poset_exists W (w:=w0) (R:=R0) (H:=H0)
    (F:=F0) (N:=NP0) (idx:=idx0) (o:=o0)
  have qrY0:∀T,Y.mem T QY↔EffAnalyticOnly ZY (j.map w0) (j.map R0) (j.map H0) (j.map F0) (j.map NP0) T∧
      EffOldTreeCode (j.map w0) (j.map R0) (j.map F0) (j.map idx0) (j.map o0) T:=
    pinw.symm ▸ pinR.symm ▸ pinH.symm ▸ pinF.symm ▸ pinN.symm ▸ pinidx.symm ▸ pino.symm ▸ qrY
  have vrY0:∀T U,Rd_entry_d T U VY↔Y.mem T QY∧Y.mem U QY∧EffAnalyticIncl ZY (j.map R0) (j.map F0) (j.map NP0) T U:=
    pinR.symm ▸ pinF.symm ▸ pinN.symm ▸ vrY
  obtain ⟨jq,jv⟩:=eff_coded_image W ZY j typed0 np0 q0 v0 rel0 qrY0 vrY0 relY
  have top0:N.mem F0 Q0:=j.mem.mp (jq.symm ▸ pinF.symm ▸ topY)
  obtain ⟨τ0,name0⟩:=eff_digit_name_exists W (w:=w0) (R:=R0) (F:=F0) (N:=NP0) top0
  have nameY0:EffDigitName ZY (j.map w0) (j.map R0) (j.map F0) (j.map NP0) (j.map Q0) (j.map F0) τY:=
    pinw.symm ▸ pinR.symm ▸ pinF.symm ▸ pinN.symm ▸ jq.symm ▸ nameY
  have jt:=eff_digit_name_image ZY W j typed0 np0 name0 nameY0
  have py:Y.mem (i.map p) (j.map Q0):=jq.symm ▸ iq ▸ i.mem.mpr pp
  obtain ⟨p0,pp0,ip⟩:=(j.full Q0 (i.map p)).mp py
  have htY:Y.TransitiveSet (j.map H0):=pinH.symm ▸ image_transitive_l i.map i.full ht
  have hrY:Rd_closed_d (j.map H0):=pinH.symm ▸ eff_rud_closed_image ZY Z i hr
  have ht0:N.TransitiveSet H0:=fun a ah b ba=>j.mem.mp (htY _ (j.mem.mpr ah) _ (j.mem.mpr ba))
  have hr0:Rd_closed_d H0:=fun op a b c ah bh ch v rv=>j.mem.mp (hrY op _ _ _
    (j.mem.mpr ah) (j.mem.mpr bh) (j.mem.mpr ch) _ (eff_rud_graph_image ZY W j op rv))
  have wh0:N.mem w0 H0:=j.mem.mp (pinw.symm ▸ pinH.symm ▸ i.mem.mpr wh)
  have hfY:Y.IsSetFunctionFromTo JY (j.map h0) (j.map w0) (j.map H0):=
    pinh.symm ▸ pinw.symm ▸ pinH.symm ▸ image_function_l (hEN:=ZY.1) (hPN:=KP.exists_pair KY) i.map i.inj i.full hf
  have hf0:N.IsSetFunctionFromTo I h0 w0 H0:=fn0_function_l K0
    ((image_fn0_weak_iff_l K0 ZY.1 j.map j.inj j.full).mpr (fn0_of_function_l KY hfY))
  have hoY:Y.IsSetSurjectiveOnto JY (j.map h0) (j.map w0) (j.map H0):=pinh.symm ▸ pinw.symm ▸ pinH.symm ▸
    Wadge.move_onto Z ZY i.inj i.full ho
  have ho0:N.IsSetSurjectiveOnto I h0 w0 H0:=by
    intro a ah
    obtain ⟨b,bw,ba⟩:=hoY (j.map a) (j.mem.mpr ah)
    obtain ⟨b0,bw0,rfl⟩:=(j.full w0 b).mp bw
    exact ⟨b0,bw0,(image_entry_iff_l j.map j.inj j.full (KP.exists_pair K0) ZY.1 ..).mpr ba⟩
  have topAll0:∀q,N.mem q Q0→Rd_entry_d q F0 V0:=by
    intro q qq
    have qy:Y.mem (j.map q) (i.map Q):=iq.symm ▸ jq ▸ j.mem.mpr qq
    obtain ⟨s,sq,eq⟩:=(i.full Q (j.map q)).mp qy
    have read:Rd_entry_d (i.map s) (i.map F) (i.map V):=
      (image_entry_iff_l i.map i.inj i.full (KP.exists_pair K) ZY.1 ..).mp (top s sq)
    exact (image_entry_iff_l j.map j.inj j.full (KP.exists_pair K0) ZY.1 ..).mpr
      (jv.symm ▸ iv ▸ pinF.symm ▸ eq ▸ read)
  exact ⟨Q0,V0,τ0,p0,QY,VY,τY,⟨ht0,hr0,wh0,hf0,ho0,⟨q0,rel0,v0,name0.name,name0.rows⟩,
    ord0,top0,pp0,topAll0⟩,ordY,topY,iq,jq,iv,jv,it,jt,ip⟩

#print axioms zhu_gtg_target_trace_law
end UltimateL.RouteCol
