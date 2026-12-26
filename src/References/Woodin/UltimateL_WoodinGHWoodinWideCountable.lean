import UltimateL_WoodinGHWoodinWideSize
import UltimateL_WoodinGHLarsonThinPowersets
import UltimateL_WoodinGHWoodinFullCollapse

/-! The genuine, not packet, local Boolean algebra and its actual HOD
cardinal are countable in the background AD + DC universe. Collapsing
that cardinal over a relative HOD therefore admits a generic in that
very universe: Woodin 1.63's local non-vacuity. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_wide_local_countable {w R S p σ B : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (xs : M.CardinalLessOrEqual J σ w) (labels : GhWideTraceLabels Z w S p σ B) :
    M.CardinalLessOrEqual J B w := by
  obtain ⟨_,α,P,_,o,sub,pow,inj,_⟩ := gh_wide_local_size_witnesses Z labels
  obtain ⟨_,pr⟩ := gh_larson_thin_power_into_reals Z (P:=P) real xs (fun Y yp => (pow Y).mp yp)
  exact gh_larson_AD_wellorderable_real_codes_countable Z real ad dc o
    (ZF.exists_inclusionInjection Z J sub) (ZF.exists_compositionInjection Z J inj pr)

/-- The residence parameter r of the collapse can in particular include
f, while κ remains the actual cardinal of B in the original HOD[p]. -/
theorem gh_wide_local_actual_collapse {w R S p σ B : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (xs : M.CardinalLessOrEqual J σ w) (hb : Hb_d p B)
    (labels : GhWideTraceLabels Z w S p σ B) :
    let N := hb_model_l Z p
    let I := kp_pair_l (ZF.modelsKP (hb_model_zf_l Z p))
    ∃ κ : N.Domain, N.IsCardinalOf I κ ⟨B,hb⟩ ∧ M.CardinalLessOrEqual J κ.val w ∧
      (∀ Ω, M.IsHartogsNumber J Ω w → M.mem κ.val Ω) ∧ ∀ r : M.Domain,
        let H := hb_model_l Z r
        let I' := kp_pair_l (ZF.modelsKP (hb_model_zf_l Z r))
        ∃ (v k D O : H.Domain) (G : M.Domain), k.val = κ.val ∧ H.IsOmega v ∧ Fseq_space_d I' v k D ∧
          Cond_order_d H D O D ∧ M.MemberSubset G D.val ∧ Generic_d H D O D (fun a => M.mem a.val G) := by
  obtain ⟨κ,card,ord,ct⟩ := gh_woodin_local_inner_cardinal_bound Z hb (gh_wide_local_countable Z real ad dc xs labels)
  refine ⟨κ,card,ct,fun _ one => (one.2 _ ord).mpr ct,fun r => ?_⟩
  let H := hb_model_l Z r
  let k : H.Domain := ⟨κ.val,ha_ordinal_l Z false r ord⟩
  let e : FullMap H M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨(⟨y,ha_trans_l a.property h⟩ : H.Domain),h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨v,D,O,G,vw,space,order,_,sub,generic⟩ := gh_woodin_full_collapse_generic Z
    (hb_model_zfc_l Z r) e k real ad dc ct
  exact ⟨v,k,D,O,G,rfl,vw,space,order,sub,generic⟩

#print axioms gh_wide_local_countable
#print axioms gh_wide_local_actual_collapse
end UltimateL.Intro.RankMarker
