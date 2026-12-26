import UBBooleanUniformRank
import YesMetaZFC.SetTheory.Descriptive.Borel.Relabel
import YesMetaZFC.Model.SetTheory.Images.OrdinalSequenceImage
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate BoolAddress / boolAddress_m (h tag α s p) in M using I :=
  ⟪∃ i q, rd_entry0_sat_l(i,s,h) ∧ oc_pair_sat_l(α,i,q) ∧ oc_pair_sat_l(tag,q,p)⟫

include Z in
theorem bool_address_exists {h τ F tag α s : M.Domain} (bij : M.IsSetBijectionFromTo I h τ F)
    (oτ : M.IsOrdinal τ) (ot : M.IsOrdinal tag) (oa : M.IsOrdinal α) (sf : M.mem s F) :
    ∃ p, BoolAddress Z h tag α s p := by
  obtain ⟨i,it,is⟩ := bij.2 s sf
  obtain ⟨q,qp⟩ := oc_pair_exists_l I Z oa (oτ.mem it)
  obtain ⟨p,pp⟩ := oc_pair_exists_l I Z ot (oc_pair_types_l I Z qp).2.2
  exact ⟨p,i,q,is,qp,pp⟩

include Z in
theorem bool_address_ordinal {h tag α s p : M.Domain} (a : BoolAddress Z h tag α s p) :
    M.IsOrdinal p := by
  obtain ⟨i,q,is,qp,pp⟩ := a
  exact (oc_pair_types_l I Z pp).2.2

include Z in
theorem bool_address_unique {h τ F tag α s p r : M.Domain} (bij : M.IsSetBijectionFromTo I h τ F)
    (a : BoolAddress Z h tag α s p) (b : BoolAddress Z h tag α s r) : p=r := by
  obtain ⟨i,q,is,qp,pp⟩ := a
  obtain ⟨j,t,js,tp,rp⟩ := b
  obtain rfl := bij.1.2 _ _ _ is js
  obtain rfl := oc_pair_unique_l I Z qp tp
  exact oc_pair_unique_l I Z pp rp

include Z in
theorem bool_address_inj {h τ F tag β α γ s t p : M.Domain}
    (bij : M.IsSetBijectionFromTo I h τ F) (a : BoolAddress Z h tag α s p)
    (b : BoolAddress Z h β γ t p) : tag=β ∧ α=γ ∧ s=t := by
  obtain ⟨i,q,is,qp,pp⟩ := a
  obtain ⟨j,t',jt,tp,pr⟩ := b
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I Z pp pr
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l I Z qp tp
  exact ⟨rfl,rfl,bij.1.1.1.2 _ _ _ is jt⟩

/-- All states have actual finite type numbers, an internal ordinal
stage, and a source tree node. -/
set_predicate BoolState / boolState_m (h k H T p) in M using Z, Z.1, I :=
  ⟪∃ a ∈ k, ∃ α ∈ H, ∃ s ∈ T, BoolAddress(h,a,α,s,p)⟫

include Z in
theorem bool_state_carrier {h τ F k H T : M.Domain}
    (bij : M.IsSetBijectionFromTo I h τ F)
    (oτ : M.IsOrdinal τ) (ok : M.IsOrdinal k) (oH : M.IsOrdinal H)
    (sub : M.MemberSubset T F) :
    ∃ κ U, M.IsOrdinal κ ∧ M.MemberSubset U κ ∧
      ∀ p, M.mem p U ↔ BoolState Z h k H T p := by
  obtainₛ P,prod := ⟪k × H⟫ using I
  obtainₛ Q,qp := ⟪P × T⟫ using I
  obtainₛ U,read,G,gf,gr := ⟪x ∈ Q ↦ p | ∃ a ∈ k, ∃ α ∈ H, ∃ s ∈ T, ∃ z ∈ P,
    kpair0_sat_l(z,a,α) ∧ kpair0_sat_l(x,z,s) ∧ BoolAddress(h,a,α,s,p)⟫ using I
  case total =>
    intro x xQ
    obtain ⟨z,zP,s,st,xz⟩ := (qp x).mp xQ
    obtain ⟨a,ak,α,αH,za⟩ := (prod z).mp zP
    obtain ⟨p,ad⟩ := bool_address_exists Z bij oτ (ok.mem ak) (oH.mem αH) (sub s st)
    exact ⟨p,a,ak,α,αH,s,st,z,zP,za,xz,ad⟩
  case unique =>
    intro x hx p q hp hq
    obtain ⟨a,ak,α,αH,s,st,z,zP,za,xz,ad⟩ := hp
    obtain ⟨b,bk,β,βH,t,tt,y,yP,yb,xy,bd⟩ := hq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M xz xy
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M za yb
    exact bool_address_unique Z bij ad bd
  have actual p : M.mem p U ↔ BoolState Z h k H T p := by
    constructor
    · intro pu
      obtain ⟨x,xQ,a,ak,α,αH,s,st,z,zP,za,xz,ad⟩ := (read p).mp pu
      exact ⟨a,ak,α,αH,s,st,ad⟩
    · rintro ⟨a,ak,α,αH,s,st,ad⟩
      obtain ⟨z,za⟩ := I.total a α
      obtain ⟨x,xz⟩ := I.total z s
      have zP := (prod z).mpr ⟨a,ak,α,αH,za⟩
      exact (read p).mpr ⟨x,(qp x).mpr ⟨z,zP,s,st,xz⟩,a,ak,α,αH,s,st,z,zP,za,xz,ad⟩
  obtainₛ V,vs := ⟪{U}⟫
  obtain ⟨κ,oκ,bd⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) V
  exact ⟨κ,U,oκ,fun p pu => bd U ((vs U).mpr rfl) p pu
    (by obtain ⟨a,_,α,_,s,_,ad⟩ := (actual p).mp pu; exact bool_address_ordinal Z ad),actual⟩

#print axioms bool_state_carrier
end UltimateL.HODSeat.UBScaleSource
