import UBDerivedAuxOrder
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "IE" => kp_pair_l KE
set_option maxHeartbeats 2500000
include Z ZE in
/-- Every actual state filter is HC because its finite prefix is
bounded by a larger inaccessible cardinal countable in old N. -/
theorem vp_hod_state_hc (e : FullMap M E) {w : M.Domain} {T H : E.Domain}
    {ω A A₀ P L n C S : (hb_model_l ZE T).Domain}
    (hw : M.IsOmega w)
    (supply : VpHODCollapseSupply Z ZE e T w ω A A₀ P L)
    (hn : (hb_model_l ZE T).mem n ω) (stage : Fp_prefix_d (hb_model_zf_l ZE T) ω A n C S)
    (hs : E.MemberSubset H C.val) : HCActual (M:=E) (e.map w) H := by
  let W := hb_model_l ZE T
  let ZW := hb_model_zf_l ZE T
  let J := kp_pair_l (ZF.modelsKP ZW)
  let CW := hb_model_zfc_l ZE T
  let j : FullMap W E := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨l,sl,hl⟩ := supply.omega.1.2 n hn
  obtain ⟨κ,κA,nκ⟩ := supply.fn.2.2 n hn
  obtain ⟨δ,δA,lδ⟩ := supply.fn.2.2 l hl
  obtain ⟨wκ,rκ,sκ,χ₀,eχ₀,cχ₀⟩ := supply.inaccessible n κ nκ
  obtain ⟨wδ,rδ,sδ,χ,eχ,cχ⟩ := supply.inaccessible l δ lδ
  have κδ := supply.increasing n l κ δ sl.predecessor_mem nκ lδ
  have bound i γ (in' : W.mem i n) (iγ : Entry_d W i γ A) : W.MemberSubset γ κ :=
    rκ.isCardinal.1.transitive.memberSubset (supply.increasing i n γ κ in' iγ nκ)
  obtain ⟨V,rank⟩ := ZF.v_exists_l J ZW rδ.isCardinal.1
  have CV := vp_prefix_rank ZW stage supply.omega hn rank rδ.isLimitOrdinal
    (ZF.v_ordinal_mem_l J ZW rank wδ) (ZF.v_ordinal_mem_l J ZW rank κδ) bound
  have hc := vp_countable_inaccessible_hc Z CW ZE e j supply.omega wδ rδ sδ rank CV eχ.symm cχ
  exact vp_hc_subset ZE (image_omega_kp_l e.map e.inj e.full Z KE hw) hc hs

#print axioms vp_hod_state_hc
end UltimateL.HODSeat.RelativeDegree.Vopenka
