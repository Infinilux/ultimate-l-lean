import UltimateL_WoodinGHLarsonCountableFibreBounds
import YesMetaZFC.Model.Forcing.Ground.CountableDense

/-! Actual local generics in N. Only the forcing carrier and the inner
family of dense sets must be countable, not the entire ground model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "K₀" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l K₀

include W Z in
theorem gh_larson_fibre_generic_of_countable_poset
    {w B Q z p Pow a : N.Domain} {R : M.Domain}
    (real : Baire_d I (e.map w) R) (ad : AD_d I) (dc : Dc_d I (e.map w))
    (order : Cond_order_d N B Q z) (pow : N.IsPowerSetOf Pow B)
    (oa : N.IsOrdinal a) (pw : N.CardinalLessOrEqual J Pow a)
    (count : M.CardinalLessOrEqual I (e.map B) (e.map w))
    (hp : N.mem p B) (nz : p ≠ z) :
    ∃ H, M.mem (e.map p) H ∧ M.MemberSubset H (e.map B) ∧
      Generic_d N B Q z (fun q => M.mem (e.map q) H) := by
  obtain ⟨D,dense⟩ := dense_family_l W B Q z
  have aord : M.IsOrdinal (e.map a) := image_ordinal_l e.map e.inj e.full W.1
    (fun _ h => KP.mem_minimal_exists_d K h) oa
  have dp : N.CardinalLessOrEqual J D Pow := ZF.exists_inclusionInjection W J
    (fun A ad' => (pow A).mpr (fun b ba => (((dense A).mp ad').1 b ba).1))
  obtain ⟨_,dp'⟩ := dp
  obtain ⟨_,pa⟩ := pw
  obtain ⟨f,fd⟩ := ZF.exists_compositionInjection W J dp' pa
  have da : M.CardinalLessOrEqual I (e.map D) (e.map a) :=
    ⟨e.map f,image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full fd⟩
  have thin : ∀ A, M.mem A (e.map D) → M.MemberSubset A (e.map B) := by
    intro A aD
    obtain ⟨u,ud,rfl⟩ := (e.full D A).mp aD
    exact (image_subset_iff_l e.map e.inj e.full).mpr (fun b bu => (((dense u).mp ud).1 b bu).1)
  have dR := gh_larson_thin_power_into_reals Z real count thin
  have dw := gh_larson_AD_wellorderable_real_codes_countable Z real ad dc aord da dR
  exact gg_countable_dense_l K₀ Z e.map e.inj e.full order dense real.1 dc dw hp nz

include W Z in
theorem gh_larson_fibre_generic_of_inner_real_sized_poset
    {w B Q z p R₀ : N.Domain} {R : M.Domain}
    (zfc : N.Models ZFC)
    (real : Baire_d I (e.map w) R) (ad : AD_d I) (dc : Dc_d I (e.map w))
    (order : Cond_order_d N B Q z) (small : N.CardinalLessOrEqual J B R₀)
    (fibre : M.MemberSubset (e.map R₀) R)
    (hp : N.mem p B) (nz : p ≠ z) :
    ∃ H, M.mem (e.map p) H ∧ M.MemberSubset H (e.map B) ∧
      Generic_d N B Q z (fun q => M.mem (e.map q) H) := by
  obtainₛ Pow,pow := ⟪𝒫(B)⟫
  obtain ⟨a,_,oa,ef,ea⟩ := ZFC.ordinal_enum_l zfc J B
  obtain ⟨b,_,ob,ff,fa⟩ := ZFC.ordinal_enum_l zfc J Pow
  obtain ⟨f,fi,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal W J oa ef ea
  obtain ⟨g,gi⟩ := small
  have push {x y : N.Domain} {F : N.Domain} (inj : N.IsSetInjectionFromTo J F x y) :
      M.IsSetInjectionFromTo I (e.map F) (e.map x) (e.map y) :=
    image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full inj
  have aord : M.IsOrdinal (e.map a) := image_ordinal_l e.map e.inj e.full W.1
    (fun _ h => KP.mem_minimal_exists_d K h) oa
  obtain ⟨_,inc⟩ := ZF.exists_inclusionInjection Z I fibre
  have br := ZF.exists_compositionInjection Z I (push gi) inc
  have count := gh_larson_AD_wellorderable_real_codes_countable Z real ad dc aord ⟨_,push fi⟩ br
  obtain ⟨h,hi,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal W J ob ff fa
  exact gh_larson_fibre_generic_of_countable_poset Z W e real ad dc order pow ob ⟨h,hi⟩ count hp nz

#print axioms gh_larson_fibre_generic_of_countable_poset
#print axioms gh_larson_fibre_generic_of_inner_real_sized_poset
end UltimateL.Intro.RankMarker
