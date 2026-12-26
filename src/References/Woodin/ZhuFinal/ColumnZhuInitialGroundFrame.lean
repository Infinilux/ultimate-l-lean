import ColumnZhuCheckedCertFullImage
import UBEffectiveQLowGroundPins
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective UltimateL.HODSeat.RelativeDegree.Vopenka.Strong UltimateL.Sealing.Reduction
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree UltimateL.RouteUniform
variable {M E:Structure.{0}}(Z:M.Models ZF)(W:E.Models ZF)(j:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "KW" => ZF.modelsKP W
set_option maxHeartbeats 6500000

include Z W in
/-- Low effective frame parameters really occur in the inverse
ground: the two actual construction stages have old ordinal
preimages, and the Jensen layers are actual images. No assumption
that arbitrary realsets of the collapse appear in W. -/
theorem zhu_low_pins_full_capture
    (all:∀a,E.IsOrdinal a→∃b,M.IsOrdinal b∧j.map b=a)
    {z:M.Domain}{H h α β:E.Domain}
    (pins:EffQLowPins (j.map z) H h α β):
    ∃H0 h0 a0 b0,j.map H0=H∧j.map h0=h∧j.map a0=α∧j.map b0=β∧EffQLowPins z H0 h0 a0 b0:=by
  obtain ⟨oa,ob,p,B,U,V,pp,tc,au,hu,bv,hv⟩:=pins
  obtain ⟨a0,_,ae⟩:=all α oa
  obtain ⟨b0,_,be⟩:=all β ob
  obtain ⟨B0,s⟩:=seed_exists Z z z
  have eq:j.map B0=B:=(vp_seed_image W Z j s).unique W
    (show Seed (M:=E) (j.map z) (j.map z) B from ⟨p,pp,tc⟩)
  obtain ⟨U0,au0⟩:=ja_value_exists_l B0 (ZF.models_kpi_l Z) a0
  obtain ⟨V0,bv0⟩:=ja_value_exists_l B0 (ZF.models_kpi_l Z) b0
  have eu:j.map U0=U:=ja_value_unique_l (j.map B0) (ZF.models_kpi_l W)
    (ja_value_image_l j.map j.inj j.full au0) (eq.symm ▸ ae.symm ▸ au)
  have ev:j.map V0=V:=ja_value_unique_l (j.map B0) (ZF.models_kpi_l W)
    (ja_value_image_l j.map j.inj j.full bv0) (eq.symm ▸ be.symm ▸ bv)
  obtain ⟨H0,_,he⟩:=(j.full U0 H).mp (eu.symm▸hu)
  obtain ⟨h0,_,hhe⟩:=(j.full V0 h).mp (ev.symm▸hv)
  have pin:EffQLowPins (j.map z) (j.map H0) (j.map h0) (j.map a0) (j.map b0):=by
    rw [he,hhe,ae,be];exact ⟨oa,ob,p,B,U,V,pp,tc,au,hu,bv,hv⟩
  exact ⟨H0,h0,a0,b0,he,hhe,ae,be,eff_Q_low_pins_down Z W j pin⟩

#print axioms zhu_low_pins_full_capture
end UltimateL.RouteCol
