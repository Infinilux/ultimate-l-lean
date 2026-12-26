import UltimateL_WoodinGHLarsonThinPowersets
import UltimateL_WoodinGHOrdinalGameLocalization

/-! Countability of the local address bound in N. The smaller model's
power set is used as a family of subsets, never confused with N's full
powerset. -/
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
theorem gh_larson_inner_countable_address_bound
    {w R : M.Domain} {R₀ Pow a b δ : N.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w)
    (isFibre : M.MemberSubset (e.map R₀) R)
    (power : N.IsPowerSetOf Pow R₀)
    (oa : N.IsOrdinal a) (ob : N.IsOrdinal b)
    (rw : N.CardinalLessOrEqual J R₀ a) (pw : N.CardinalLessOrEqual J Pow b)
    (small : N.CardinalLessOrEqual J δ Pow) :
    M.CardinalLessOrEqual I (e.map δ) w := by
  have pullOrd {x : N.Domain} (o : N.IsOrdinal x) : M.IsOrdinal (e.map x) :=
    image_ordinal_l e.map e.inj e.full W.1 (fun _ h => KP.mem_minimal_exists_d K h) o
  have pushInj {x y : N.Domain} (bnd : N.CardinalLessOrEqual J x y) :
      M.CardinalLessOrEqual I (e.map x) (e.map y) := by
    obtain ⟨f,hf⟩ := bnd
    exact ⟨e.map f,image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K)
      e.map e.inj e.full hf⟩
  have fibreSmall : M.CardinalLessOrEqual I (e.map R₀) w :=
    gh_larson_AD_wellorderable_real_codes_countable Z real ad dc (pullOrd oa) (pushInj rw)
      (ZF.exists_inclusionInjection Z I isFibre)
  have thin : ∀ p, M.mem p (e.map Pow) → M.MemberSubset p (e.map R₀) := by
    intro p pp
    obtain ⟨u,up,rfl⟩ := (e.full Pow p).mp pp
    exact (image_subset_iff_l e.map e.inj e.full).mpr ((power u).mp up)
  have bigReal := gh_larson_thin_power_into_reals Z real fibreSmall thin
  obtain ⟨_,Pω⟩ := gh_larson_AD_wellorderable_real_codes_countable Z
    real ad dc (pullOrd ob) (pushInj pw) bigReal
  obtain ⟨_,δP⟩ := pushInj small
  exact ZF.exists_compositionInjection Z I δP Pω

#print axioms gh_larson_inner_countable_address_bound
end UltimateL.Intro.RankMarker
