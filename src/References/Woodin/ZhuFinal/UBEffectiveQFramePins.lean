import UBEffectiveQFrameLaw
import ColumnCollapseDigitReflect
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

/-- The only unbounded part of the fixed effective frame carries
two actual ordinal-stage pins. This lets a lower ZFC rank rebuild
the genuine Jensen witnesses, rather than reflect arbitrary La. -/
set_predicate EffQLowPins / effQLowPins_m (z H h α β) in M using Z.1,K :=
  ⟪KP.ord0_sat_l(α) ∧ KP.ord0_sat_l(β) ∧
    ∃p B U V,pair_sat_l(p,z,z) ∧ tc_sat_l(p,B) ∧
      Relative.ja_value_sat_l(B,α,U) ∧ H∈U ∧
      Relative.ja_value_sat_l(B,β,V) ∧ h∈V⟫

noncomputable def effQLowPinsFormula:Formula 1 5:=
  effQLowPins_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)

theorem effQLowPinsFormula_closed:effQLowPinsFormula.FreeClosed:=by
  apply effQLowPins_m_freeClosed <;> rfl

theorem eff_Q_low_pins_exists {z H h:M.Domain}(base:EffQLowBase z H h):
    ∃α β,EffQLowPins z H h α β:=by
  obtain ⟨p,B,pp,tc,⟨α,U,⟨oa,au⟩,hu⟩,⟨β,V,⟨ob,bv⟩,hv⟩⟩:=base
  exact ⟨α,β,oa,ob,p,B,U,V,pp,tc,au,hu,bv,hv⟩

theorem eff_Q_low_of_pins {z H h α β:M.Domain}(p:EffQLowPins z H h α β):
    EffQLowBase z H h:=by
  obtain ⟨oa,ob,p,B,U,V,pp,tc,au,hu,bv,hv⟩:=p
  exact ⟨p,B,pp,tc,⟨α,U,⟨oa,au⟩,hu⟩,⟨β,V,⟨ob,bv⟩,hv⟩⟩

include Z ZE in
/-- Upward preservation of those actual two stages. -/
theorem eff_Q_low_pins_image (e:FullMap M E){z H h α β:M.Domain}
    (p:EffQLowPins z H h α β):
    EffQLowPins (e.map z) (e.map H) (e.map h) (e.map α) (e.map β):=by
  obtain ⟨oa,ob,p,B,U,V,pp,tc,au,hu,bv,hv⟩:=p
  obtain ⟨q,qq,tt⟩:=vp_seed_image ZE Z e (show Seed (M:=M) z z B from ⟨p,pp,tc⟩)
  exact ⟨(KP.kp_ord_image_l K KE e.map e.inj e.full).mp oa,
    (KP.kp_ord_image_l K KE e.map e.inj e.full).mp ob,q,e.map B,e.map U,e.map V,qq,tt,
    ja_value_image_l e.map e.inj e.full au,e.mem.mpr hu,
    ja_value_image_l e.map e.inj e.full bv,e.mem.mpr hv⟩

include Z ZE in
/-- Downward preservation only when the two actual ordinals are
captured. Neither allOrd nor a lower model containing the upper
layer sets is needed. Rebuild the seed and both layers natively. -/
theorem eff_Q_low_pins_down (e:FullMap M E){z H h α β:M.Domain}
    (p:EffQLowPins (e.map z) (e.map H) (e.map h) (e.map α) (e.map β)):
    EffQLowPins z H h α β:=by
  obtain ⟨oa,ob,p,B,U,V,pp,tc,au,hu,bv,hv⟩:=p
  obtain ⟨B0,seed⟩:=seed_exists Z z z
  have eq:e.map B0=B:=(vp_seed_image ZE Z e seed).unique ZE
    (show Seed (M:=E) (e.map z) (e.map z) B from ⟨p,pp,tc⟩)
  obtain rfl:=eq
  obtain ⟨U0,au0⟩:=ja_value_exists_l B0 (ZF.models_kpi_l Z) α
  obtain ⟨V0,bv0⟩:=ja_value_exists_l B0 (ZF.models_kpi_l Z) β
  have eu:e.map U0=U:=ja_value_unique_l (e.map B0) (ZF.models_kpi_l ZE)
    (ja_value_image_l e.map e.inj e.full au0) au
  have ev:e.map V0=V:=ja_value_unique_l (e.map B0) (ZF.models_kpi_l ZE)
    (ja_value_image_l e.map e.inj e.full bv0) bv
  obtain ⟨p0,pp0,tc0⟩:=seed
  exact ⟨(KP.kp_ord_image_l K KE e.map e.inj e.full).mpr oa,
    (KP.kp_ord_image_l K KE e.map e.inj e.full).mpr ob,p0,B0,U0,V0,pp0,tc0,
    au0,e.mem.mp (eu.symm ▸ hu),bv0,e.mem.mp (ev.symm ▸ hv)⟩

include Z ZE in
/-- The entire auxiliary frame law reflects to a true lower rank
once the actually chosen two construction ordinals are present.
No ambient AD or all-ord interpretation is assumed. -/
theorem eff_Q_frame_law_down (e:FullMap M E)
    {w z H h F idx NP o α β:M.Domain}(hw:M.IsOmega w)
    (frame:EffQFrameLaw ZE (e.map w) (e.map z) (e.map H) (e.map h) (e.map F) (e.map idx) (e.map NP) (e.map o))
    (pins:EffQLowPins (e.map z) (e.map H) (e.map h) (e.map α) (e.map β)):
    EffQFrameLaw Z w z H h F idx NP o:=by
  obtain ⟨ze,ow,fh,nh,ih,np,fs,base⟩:=frame
  have hw':E.IsOmega (e.map w):=image_omega_kp_l e.map e.inj e.full Z KE hw
  obtain ⟨F0,F0s⟩:=ZF.fseq_space_exists_l J Z hw w
  have im:=image_fseq_l Z ZE e.map e.inj e.full hw hw' F0s
  have eq:e.map F0=e.map F:=ZE.1.eq_of_same_members _ _ fun a=>(im a).trans (fs a).symm
  exact ⟨fun a az=>ze (e.map a) (e.mem.mpr az), e.mem.mp ow,e.mem.mp fh,e.mem.mp nh,e.mem.mp ih,
    vp_npair_reflect Z ZE e np,e.inj eq ▸ F0s,eff_Q_low_of_pins (eff_Q_low_pins_down Z ZE e pins)⟩

include Z ZE in
theorem eff_Q_frame_law_image (e:FullMap M E)
    {w z H h F idx NP o:M.Domain}(hw:M.IsOmega w)
    (f:EffQFrameLaw Z w z H h F idx NP o):
    EffQFrameLaw ZE (e.map w) (e.map z) (e.map H) (e.map h) (e.map F) (e.map idx) (e.map NP) (e.map o):=by
  obtain ⟨ze,ow,fh,nh,ih,np,fs,base⟩:=f
  exact ⟨fun a az=>by obtain ⟨a0,aa,_⟩:=(e.full z a).mp az;exact ze a0 aa,
    e.mem.mpr ow,e.mem.mpr fh,e.mem.mpr nh,e.mem.mpr ih,vp_npair_image ZE Z e np,
    image_fseq_l Z ZE e.map e.inj e.full hw (image_omega_kp_l e.map e.inj e.full Z KE hw) fs,
    eff_Q_low_base_image Z ZE e base⟩

#print axioms effQLowPinsFormula_closed
#print axioms eff_Q_low_pins_exists
#print axioms eff_Q_low_of_pins
#print axioms eff_Q_low_pins_image
#print axioms eff_Q_low_pins_down
#print axioms eff_Q_frame_law_down
#print axioms eff_Q_frame_law_image
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
