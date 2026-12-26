import UltimateL_WoodinGHWoodinCapacity
import UltimateL_WoodinGHLarsonThinPowersets
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! The same enlarged cardinal used for real absorption is countable
in the encompassing AD+DC universe. We use only the inner powerset,
whose every element is an actual subset of an ambient countable set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (V : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l (ZF.modelsKP V)

theorem gh_wide_capacity_countable (e : FullMap N M) {w B d : N.Domain} {R : M.Domain}
    (real : Baire_d J (e.map w) R) (ad : AD_d J) (dc : Dc_d J (e.map w))
    (ct : M.CardinalLessOrEqual J (e.map B) (e.map w)) (cap : GhWideCapacity V w B d) :
    M.CardinalLessOrEqual J (e.map d) (e.map w) := by
  obtain ⟨k,m,A,hk,mm,pow,hd⟩ := cap
  have push {a b F : N.Domain} (f : N.IsSetInjectionFromTo I F a b) :
      M.IsSetInjectionFromTo J (e.map F) (e.map a) (e.map b) :=
    image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full f
  have cm : M.CardinalLessOrEqual J (e.map m) (e.map w) := by
    rcases mm with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ZF.exists_inclusionInjection Z J (fun _ h => h)
    · obtain ⟨_,bk⟩ := hk.2
      obtain ⟨_,bc⟩ := ct
      exact ZF.exists_compositionInjection Z J (push bk.1) bc
  obtain ⟨_,aR⟩ := gh_larson_thin_power_into_reals Z (P:=e.map A) real cm (fun a h => by
    obtain ⟨t,ta,rfl⟩ := (e.full A a).mp h
    exact (image_subset_iff_l e.map e.inj e.full).mpr ((pow t).mp ta))
  obtain ⟨_,da⟩ := hd.2
  have od := (KP.kp_ord_image_l (ZF.modelsKP V) K e.map e.inj e.full).mp hd.1.1
  exact gh_larson_AD_wellorderable_real_codes_countable Z real ad dc od
    (ZF.exists_inclusionInjection Z J (fun _ h => h)) (ZF.exists_compositionInjection Z J (push da.1) aR)

#print axioms gh_wide_capacity_countable
end UltimateL.Intro.RankMarker
