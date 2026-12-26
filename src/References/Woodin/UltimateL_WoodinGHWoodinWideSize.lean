import UltimateL_WoodinGHWoodinWideLabels
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! Size witnesses for the *genuine* local quotient, and the passage from
an ambient injection for the carrier to the cardinal of the same carrier
calculated in the relative HOD. No packet-code identification is made. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_wide_local_size_witnesses {w S p σ B : M.Domain}
    (labels : GhWideTraceLabels Z w S p σ B) :
    (∀ q, M.mem q B → M.IsOrdinal q) ∧
      ∃ α P f, M.IsOrdinal α ∧ M.MemberSubset B α ∧ M.IsPowerSetOf P σ ∧
        M.IsSetInjectionFromTo J f B P ∧
        ∀ q Y, Rd_entry_d q Y f ↔ M.mem q B ∧ GhWideTraceIndex Z w S p σ Y q := by
  have ord q (qb : M.mem q B) : M.IsOrdinal q := by
    obtain ⟨_,hy⟩ := (labels q).mp qb
    obtain ⟨_,desc,_⟩ := hy.1
    exact desc.elim fun _ h => od_eval_ordinal_l J Z h.1
  obtainₛ U,un := ⟪{B}⟫
  obtain ⟨α,oa,bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) U
  obtainₛ P,pow := ⟪𝒫(σ)⟫
  obtainₛ (point) f,fn,read := ⟪q ∈ B ↦ Y ∈ P | GhWideTraceIndex(w,S,p,σ,Y,q)⟫ using J
  case value =>
    intro q qb
    obtain ⟨Y,hy⟩ := (labels q).mp qb
    obtain ⟨_,_,_,_,law⟩ := hy.1
    exact ⟨Y,(pow Y).mpr (fun x xy => ((law x).mp xy).1),hy,fun _ h => gh_wide_trace_label_identifies Z hy h⟩
  exact ⟨ord,α,P,f,oa,(fun q qb => bound B ((un B).mpr rfl) q qb (ord q qb)),pow,
    ⟨fn,fun a b Y ha hb => gh_wide_trace_index_unique Z ((read a Y).mp ha).2 ((read b Y).mp hb).2⟩,read⟩

/-- The bound is for the actual inner cardinal κ=|B| computed in HOD[p],
not merely an unrelated outer ordinal of the same estimated size. -/
theorem gh_woodin_local_inner_cardinal_bound {p B w : M.Domain}
    (hb : Hb_d p B) (count : M.CardinalLessOrEqual J B w) :
    let N := hb_model_l Z p
    let W := hb_model_zf_l Z p
    let I := kp_pair_l (ZF.modelsKP W)
    ∃ κ : N.Domain, N.IsCardinalOf I κ ⟨B,hb⟩ ∧
      M.IsOrdinal κ.val ∧ M.CardinalLessOrEqual J κ.val w := by
  let N := hb_model_l Z p
  let W := hb_model_zf_l Z p
  let I := kp_pair_l (ZF.modelsKP W)
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨(⟨y,ha_trans_l a.property h⟩ : N.Domain),h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨κ,rep⟩ := ZFC.cardinal_rep_l I (hb_model_zfc_l Z p) (⟨B,hb⟩ : N.Domain)
  obtain ⟨f,bijection⟩ := rep.2
  have inj := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full bijection.1
  obtain ⟨g,gb⟩ := count
  exact ⟨κ,rep,(KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp rep.1.1,
    ZF.exists_compositionInjection Z J inj gb⟩

#print axioms gh_wide_local_size_witnesses
#print axioms gh_woodin_local_inner_cardinal_bound
end UltimateL.Intro.RankMarker
