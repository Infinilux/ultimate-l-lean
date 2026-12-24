import UltimateL_WoodinGHUBRKAlignment

/-! The strict inequality on the lifted ordinal labels of both rows
is exactly preserved. Neither the elementary map j nor the copy i is
being assumed to fix arbitrary labels pointwise. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

variable {w δ V P U : M.Domain} {G : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (gen : Generic_d M P U P G)
    (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V) (car : Ct_carrier_d I w V P)
    (a : CountablePresentation C order gen)
local_alias "N" => ft_structure_l Z order gen
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I car) order gen)
local_alias "D" => extension_l M Z P U P G
local_alias "ZD" => preserves_zf_l (ct_order_l Z car order) Z gen
local_alias "e" => a.e.map
local_alias "j" => a.j
local_alias "i" => a.i.map

local_alias "J" => kp_pair_l (ZF.modelsKP ZN)

include hw wd rank car in
set_option maxHeartbeats 3400000 in
theorem gh_ub_rk_labels {X Y κ μ ν t F H α β q r : M.Domain}
    (ultra : FilterZF.Maximal_d (ℳ:=M) X μ) (ultra' : FilterZF.Maximal_d (ℳ:=M) Y ν)
    (cc : CompleteOn (M:=M) δ μ) (cc' : CompleteOn (M:=M) δ ν)
    (ne : ∃ z, M.mem z κ) (height : i (j κ)=e κ)
    (ft : Fn0_d Y X t) (push : Ed_push_d Y X ν t μ)
    (qx : Rq_ordinal_quotient_d Z X κ μ F α q) (qy : Rq_ordinal_quotient_d Z Y κ ν H β r)
    {b c : M.Domain} {b' c' : N.Domain} (matchB : i b'=e b) (matchC : i c'=e c) :
    (∃ z, Rq_lift_value_d Y X κ t q r b z ∧ M.mem c z) ↔
      (∃ z, Rq_lift_value_d (j Y) (j X) (j κ) (j t) (j q) (j r) b' z ∧ N.mem c' z) := by
  have el : Elementary j := countable_elementary C order gen hw rank car a
  have qx' := gh_ub_quotient_elementary Z ZN el qx
  have qy' := gh_ub_quotient_elementary Z ZN el qy
  have jt := Measure.lift_fn Z ZN j el ft
  obtain ⟨σ,sf,atσ⟩ := Measure.restriction C order gen a hw wd rank car X
  obtain ⟨τ,tf,atτ⟩ := Measure.restriction C order gen a hw wd rank car Y
  have sameX := (gh_ub_quotient_fixed C order gen hw wd rank car a ultra cc height sf atσ ne qx).2
  have sameY := (gh_ub_quotient_fixed C order gen hw wd rank car a ultra' cc' height tf atτ ne qy).2
  constructor
  · rintro ⟨z,⟨f,g,fb,gz,fg⟩,cz⟩
    have ff := (qx.space f).mp (qx.function.input_mem_of_pairMember fb)
    obtain ⟨h,hf,fh⟩ := gh_ub_align_old C order gen hw wd rank car a ultra cc height atσ ff ne
    obtain ⟨b₀,_,hb⟩ := qx'.function.2.2 _ ((qx'.space _).mpr hf)
    obtain rfl : b₀=b' := a.i.inj ((sameX _ _ _ _ fb hb fh).trans matchB.symm)
    obtain ⟨k,hk⟩ := cp0_exists_l (ZF.modelsKP ZN) jt (fn0_of_function_l (ZF.modelsKP ZN) hf)
    obtain ⟨z',_,kz⟩ := qy'.function.2.2 _ ((qy'.space _).mpr (fn0_function_l (ZF.modelsKP ZN) hk.1))
    have gk := gh_ub_rk_alignment C order gen hw rank car a ultra ultra' ft push sf atσ tf atτ ff hf fg hk fh
    have iz := sameY _ _ _ _ gz kz gk
    exact ⟨z',⟨h,k,hb,kz,hk⟩,a.i.mem.mp (matchC.symm ▸ iz.symm ▸ a.e.mem.mpr cz)⟩
  rintro ⟨z',⟨h,k,hb,kz,hk⟩,cz⟩
  have hf := (qx'.space h).mp (qx'.function.input_mem_of_pairMember hb)
  obtain ⟨f,ff,fh⟩ := gh_ub_align_target C order gen hw wd rank car a ultra cc height atσ hf ne
  obtain ⟨b₀,_,fb⟩ := qx.function.2.2 _ ((qx.space _).mpr ff)
  obtain rfl : b₀=b := a.e.inj ((sameX _ _ _ _ fb hb fh).symm.trans matchB)
  obtain ⟨g,fg⟩ := cp0_exists_l K ft (fn0_of_function_l K ff)
  obtain ⟨z,_,gz⟩ := qy.function.2.2 _ ((qy.space _).mpr (fn0_function_l K fg.1))
  have gk := gh_ub_rk_alignment C order gen hw rank car a ultra ultra' ft push sf atσ tf atτ ff hf fg hk fh
  have iz := sameY _ _ _ _ gz kz gk
  exact ⟨z,⟨f,g,fb,gz,fg⟩,a.e.mem.mp (matchC ▸ iz ▸ a.i.mem.mpr cz)⟩

#print axioms gh_ub_rk_labels
end UltimateL.Intro.RankMarker
