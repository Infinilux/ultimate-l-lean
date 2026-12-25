import UltimateL_WoodinKWFibreCover
import UltimateL_WoodinKWPathHeight
import UltimateL_WoodinDerivedHCSameReals

/-! The bound is on the actual ordinal of an injectively indexed
family in N[G].  Its descent uses the HC theorem for the shared real
set, not a supposed transfer of the whole old enumeration into HOD. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 560000
open LargeCardinal Pmax

open UltimateL.Intro.WeakCollapse

theorem gh_kw_old_ordinal_bound {N : Structure.{0}} (W : N.Models ZF) (e : FullMap M N)
    {w R Ω : M.Domain} (real : Baire_d J w R) (dc : Dc_d J w)
    (upper : Baire_d (kp_pair_l (ZF.modelsKP W)) (e.map w) (e.map R))
    (one : M.IsHartogsNumber J Ω w) {κ : N.Domain} (ord : N.IsOrdinal κ)
    (count : N.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP W)) κ (e.map w)) :
    N.mem κ (e.map Ω) := by
  obtain ⟨a,h,rfl⟩ := (hc_image_of_full_real_set e Z W real upper dc κ).mp
    ((gh_kw_hc_ordinal W upper.1 ord).mpr count)
  have ao : M.IsOrdinal a := (KP.kp_ord_image_l K (ZF.modelsKP W) e.map e.inj e.full).mpr ord
  exact e.mem.mpr ((one.2 a ao).mpr ((gh_kw_hc_ordinal Z real.1 ao).mp h))

variable {w D U S E P O I : M.Domain} (f : GhKWFrame Z w D U S E P O)
    (cc : Cc_d w D U) (small : M.CardinalLessOrEqual J I w)
    {G : M.Domain → Prop} (gen : Generic_d M P O P G)
local_alias "V" => extension_l M Z P O P G
local_alias "W" => preserves_zf_l f.preorder Z gen
local_alias "LJ" => kp_pair_l (ZF.modelsKP W)
variable (j : FullMap M V) (old : ∀ a, Gval_d M P O P G a (j.map a))
include f cc small gen old

theorem gh_kw_fibre_index {R Ω : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w)
    (upper : Baire_d LJ (j.map w) (j.map R)) (one : M.IsHartogsNumber J Ω w)
    {F κ A : V.Domain} (ord : V.IsOrdinal κ) (inj : V.IsSetInjectionFromTo LJ F κ A)
    (sub : ∀ z, V.mem z A → V.MemberSubset z (j.map I)) :
    V.mem κ (j.map Ω) := by
  obtain ⟨X,⟨u,h⟩,_,cover⟩ := gh_kw_fibre_countable_cover Z f cc small gen j old real ad dc
    ord (fn0_of_function_l (ZF.modelsKP W) inj.1) sub
  have ix : V.IsSetInjectionFromTo LJ F κ (j.map X) := by
    refine ⟨⟨inj.1.1,inj.1.2.1,fun i hi => ?_⟩,inj.2⟩
    obtain ⟨z,_,iz⟩ := inj.1.2.2 i hi
    exact ⟨z,cover i z iz,iz⟩
  have up : V.IsSetInjectionFromTo LJ (j.map u) (j.map X) (j.map w) :=
    image_injection_l j.map j.inj j.full h
  exact gh_kw_old_ordinal_bound Z W j real dc upper one ord
    (ZF.exists_compositionInjection W LJ ix up)

#print axioms gh_kw_old_ordinal_bound
#print axioms gh_kw_fibre_index
end UltimateL.Intro.RankMarker
