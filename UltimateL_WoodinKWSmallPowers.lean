import UltimateL_WoodinKWFibreIndex

/-! In the actual Prikry exterior every wellorderable family of subsets
of a countable carrier is countable; the carrier need not belong to
the old model. Thus the old ω₁ is a strong limit in every full ZFC
inner model containing it. No assertion of its regularity. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 490000
open LargeCardinal Pmax


structure GhKWSmallPowers (w Ω : M.Domain) : Prop where
  nat : M.IsOmega w
  one : M.IsHartogsNumber J Ω w
  bound : ∀ {κ A T h}, M.IsOrdinal κ → M.IsSetInjectionFromTo J h κ T →
    (∀ z, M.mem z T → M.MemberSubset z A) → M.CardinalLessOrEqual J A w → M.mem κ Ω

variable {w D U S E P O : M.Domain} (f : GhKWFrame Z w D U S E P O)
    (cc : Cc_d w D U)
    {G : M.Domain → Prop} (gen : Generic_d M P O P G)
local_alias "V" => extension_l M Z P O P G
local_alias "W" => preserves_zf_l f.preorder Z gen
local_alias "LJ" => kp_pair_l (ZF.modelsKP W)
variable (j : FullMap M V) (old : ∀ a, Gval_d M P O P G a (j.map a))
include f cc gen old



theorem gh_kw_small_powers {R Ω : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w)
    (upper : Baire_d LJ (j.map w) (j.map R)) (one : M.IsHartogsNumber J Ω w) :
    GhKWSmallPowers W (j.map w) (j.map Ω) := by
  refine ⟨upper.1,⟨(KP.kp_ord_image_l K (ZF.modelsKP W) j.map j.inj j.full).mp one.1,?_⟩,?_⟩
  · intro κ ko
    refine ⟨fun lt => ?_,gh_kw_old_ordinal_bound Z W j real dc upper one ko⟩
    obtain ⟨α,aΩ,rfl⟩ := (j.full Ω κ).mp lt
    obtain ⟨h,inj⟩ := (one.2 α (one.1.mem aΩ)).mp aΩ
    exact ⟨j.map h,image_injection_l j.map j.inj j.full inj⟩
  · intro κ A T h ko inj sub count
    obtain ⟨u,iu⟩ := count
    obtain ⟨L,l⟩ := ZF.exists_powerSet W A
    obtain ⟨Q,q⟩ := ZF.exists_powerSet W (j.map w)
    obtain ⟨v,iv⟩ := ZF.power_injection_l LJ W l q iu
    obtain ⟨b,ib⟩ := ZF.exists_inclusionInjection W LJ (source:=T) (target:=L)
      (fun z h => (l z).mpr (sub z h))
    obtain ⟨_,intoL⟩ := ZF.exists_compositionInjection W LJ inj ib
    obtain ⟨_,intoQ⟩ := ZF.exists_compositionInjection W LJ intoL iv
    have ww := ZF.exists_inclusionInjection Z J (show M.MemberSubset w w from fun _ h => h)
    exact gh_kw_fibre_index Z f cc ww gen j old real ad dc upper one ko intoQ (fun z => (q z).mp)

#print axioms gh_kw_small_powers
end UltimateL.Intro.RankMarker
