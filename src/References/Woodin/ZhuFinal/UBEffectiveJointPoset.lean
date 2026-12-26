import UBEffectiveSharedNamedValue
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M N Y:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (ZY:Y.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K0" => ZF.modelsKP W
local_alias "I" => kp_pair_l K0
local_alias "KY" => ZF.modelsKP ZY
local_alias "JY" => kp_pair_l KY
set_option maxHeartbeats 3500000

include Z W ZY in
theorem eff_joint_old_coded_poset (i:FullMap M Y)(j:FullMap N Y)
    {w R z H h F idx L A NP D b C U P O Q V k o τ:M.Domain}
    {w0 R0 H0 F0 NP0 idx0 o0:N.Domain}
    (src:EffCommonAnalyticSource Z w R z H h F idx L A NP D b C U P O Q V k)
    (qr:∀T,M.mem T Q↔EffAnalyticOnly Z w R H F NP T∧EffOldTreeCode w R F idx o T)
    (top:M.mem F Q)(name:EffDigitName Z w R F NP Q F τ)
    (typed:∀r,N.mem r R0→N.IsSetFunctionFromTo I r w0 w0)(np0:Npair_d I w0 NP0)
    (pinw:j.map w0=i.map w)(pinR:j.map R0=i.map R)(pinH:j.map H0=i.map H)(pinF:j.map F0=i.map F)
    (pinN:j.map NP0=i.map NP)(pinidx:j.map idx0=i.map idx)(pino:j.map o0=i.map o):
    ∃Q0 V0 τ0: N.Domain,∃QY VY τY:Y.Domain,
      Cond_order_d N Q0 V0 Q0∧N.mem F0 Q0∧EffDigitName W w0 R0 F0 NP0 Q0 F0 τ0∧
      Cond_order_d Y QY VY QY∧Y.mem (i.map F) QY∧
      i.map Q=QY∧j.map Q0=QY∧i.map V=VY∧j.map V0=VY∧i.map τ=τY∧j.map τ0=τY:=by
  obtain ⟨QY,VY,qrY,vrY,ordY,relY⟩:=eff_coded_poset_exists ZY (w:=i.map w)
    (R:=i.map R) (H:=i.map H) (F:=i.map F) (N:=i.map NP) (idx:=i.map idx) (o:=i.map o)
  obtain ⟨iq,iv⟩:=eff_coded_image Z ZY i (fun r rr=>(src.real.2 r).mp rr)
    src.np qr src.qorder src.rel qrY vrY relY
  have topY:Y.mem (i.map F) QY:=iq ▸ i.mem.mpr top
  obtain ⟨τY,nameY⟩:=eff_digit_name_exists ZY (w:=i.map w) (R:=i.map R) (F:=i.map F) (N:=i.map NP) topY
  have it:i.map τ=τY:=eff_digit_name_image ZY Z i (fun r rr=>(src.real.2 r).mp rr) src.np name (iq.symm ▸ nameY)
  obtain ⟨Q0,V0,q0,v0,ord0,rel0⟩:=eff_coded_poset_exists W (w:=w0) (R:=R0) (H:=H0)
    (F:=F0) (N:=NP0) (idx:=idx0) (o:=o0)
  have qrY0:∀T,Y.mem T QY↔EffAnalyticOnly ZY (j.map w0) (j.map R0) (j.map H0) (j.map F0) (j.map NP0) T∧
      EffOldTreeCode (j.map w0) (j.map R0) (j.map F0) (j.map idx0) (j.map o0) T:=
    pinw.symm ▸ pinR.symm ▸ pinH.symm ▸ pinF.symm ▸ pinN.symm ▸ pinidx.symm ▸ pino.symm ▸ qrY
  have vrY0:∀T U,Rd_entry_d T U VY↔Y.mem T QY∧Y.mem U QY∧EffAnalyticIncl ZY (j.map R0) (j.map F0) (j.map NP0) T U:=
    pinR.symm ▸ pinF.symm ▸ pinN.symm ▸ vrY
  obtain ⟨jq,jv⟩:=eff_coded_image W ZY j typed np0 q0 v0 rel0 qrY0 vrY0 relY
  have top0:N.mem F0 Q0:=j.mem.mp (jq.symm ▸ pinF.symm ▸ topY)
  obtain ⟨τ0,name0⟩:=eff_digit_name_exists W (w:=w0) (R:=R0) (F:=F0) (N:=NP0) top0
  have nameY0:EffDigitName ZY (j.map w0) (j.map R0) (j.map F0) (j.map NP0) (j.map Q0) (j.map F0) τY:=
    pinw.symm ▸ pinR.symm ▸ pinF.symm ▸ pinN.symm ▸ jq.symm ▸ nameY
  exact ⟨Q0,V0,τ0,QY,VY,τY,ord0,top0,name0,ordY,topY,iq,jq,iv,jv,it,eff_digit_name_image ZY W j typed np0 name0 nameY0⟩

#print axioms eff_joint_old_coded_poset
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
