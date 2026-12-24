import UltimateL_WoodinGHUBLabelBound

/-! Steel DMT 4.5(3): the measure-one alignment commutes with
Rudin–Keisler precomposition on the representative functions. -/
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

include hw rank car in
set_option maxHeartbeats 1800000 in
theorem gh_ub_rk_alignment {X Y κ μ ν t : M.Domain}
    (ultra : FilterZF.Maximal_d (ℳ:=M) X μ) (ultra' : FilterZF.Maximal_d (ℳ:=M) Y ν)
    (ft : Fn0_d Y X t) (push : Ed_push_d Y X ν t μ)
    {σ τ : D.Domain} (sf : Fn0_d (e X) (i (j X)) σ)
    (atσ : ∀ x, M.mem x X → Rd_entry_d (e x) (i (j x)) σ)
    (tf : Fn0_d (e Y) (i (j Y)) τ)
    (atτ : ∀ y, M.mem y Y → Rd_entry_d (e y) (i (j y)) τ)
    {f g : M.Domain} {h k : N.Domain}
    (ff : M.IsSetFunctionFromTo I f X κ) (hf : N.IsSetFunctionFromTo J h (j X) (j κ))
    (fg : Cp0_d Y X κ t f g) (hk : Cp0_d (j Y) (j X) (j κ) (j t) h k)
    (aligned : GhUBAligned (M:=D) (e μ) σ (e f) (i h)) :
    GhUBAligned (M:=D) (e ν) τ (e g) (i k) := by
  have el : Elementary j := countable_elementary C order gen hw rank car a
  obtain ⟨A,am,read⟩ := (gh_ub_aligned_iff C order gen hw rank car a ultra sf atσ ff hf).mp aligned
  obtain ⟨_,B,bm,inv⟩ := (push A).mp am
  apply (gh_ub_aligned_iff C order gen hw rank car a ultra' tf atτ
    (fn0_function_l K fg.1) (fn0_function_l (ZF.modelsKP ZN) hk.1)).mpr
  refine ⟨B,bm,?_⟩
  intro y yb
  obtain ⟨_,x,xa,yx⟩ := (inv _).mp yb
  obtain ⟨v,r,xv,xr,eq⟩ := read x xa
  have jyx := Measure.lift_edge Z ZN j el yx
  have jt := Measure.lift_fn Z ZN j el ft
  exact ⟨v,r,(fg.value_l ft (fn0_of_function_l K ff) yx).mpr xv,
    (hk.value_l jt (fn0_of_function_l (ZF.modelsKP ZN) hf) jyx).mpr xr,eq⟩

#print axioms gh_ub_rk_alignment
end UltimateL.Intro.RankMarker
