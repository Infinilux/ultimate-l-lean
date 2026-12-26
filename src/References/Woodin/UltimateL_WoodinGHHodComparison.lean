import UltimateL_WoodinGHConeBound
import YesMetaZFC.SetTheory.InnerModel.OD.Relations

/-! Move the two comparisons on indices, not the possibly
non-hereditary parameters defining the rows, into HOD. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

theorem gh_hod_relation (κ : H.Domain) {n : Nat} (φ : BinarySchema n) (ρ : Env M n)
    (od : ∀ i, Od_d (ρ.bound i)) :
    ∃ T : H.Domain, ∀ i j : H.Domain, Rd_entry_d i j T ↔
      H.mem i κ ∧ H.mem j κ ∧ φ.denote ρ i.val j.val := by
  let e := ghHodIncl Z
  obtain ⟨ω,hw⟩ := ZF.exists_omega Z
  obtain ⟨T,h,rel,law⟩ := ob_relation_l Z ω φ ρ (fun i => ob_of_od_l Z ω (od i))
    (ob_of_od_l Z ω (hod_od_l κ.property))
  have to' := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp h
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct W I κ κ
  have up := image_product_l (hEN := Z.1) (hPN := KP.exists_pair K) e.map e.inj e.full prod
  obtain ⟨V,tr,pv,vo⟩ := P.property
  have th : Hod_d T := by
    apply hod_bounded_l K tr vo to'
    intro p pt
    obtain ⟨a,b,pair⟩ := rel.1 p pt
    obtain ⟨ak,bk⟩ := rel.2 a b ⟨p,pair,pt⟩
    exact tr _ pv p ((up p).mpr ⟨a,ak,b,bk,pair⟩)
  let t : H.Domain := ⟨T,th⟩
  exact ⟨t,fun i j => (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W))
    Z.1 i j t).trans (law i.val j.val)⟩

variable {R Y P : M.Domain} {b : Basis M} (ro : Od_d R) (yo : Od_d Y) (po : Od_d P)

include ro yo po in
theorem gh_same_relation (κ : H.Domain) :
    ∃ E : H.Domain, ∀ i j : H.Domain, Rd_entry_d i j E ↔ H.mem i κ ∧ H.mem j κ ∧
      GhSameRow (M := M) Y R P i.val j.val := by
  let φ : BinarySchema 3 := ⟨closedₛ ghSameRow_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [Y,R,P].get i,fun _ => R⟩
  obtain ⟨E,h⟩ := gh_hod_relation Z κ φ ρ (Fin.cases yo (Fin.cases ro (Fin.cases po (fun i => i.elim0))))
  refine ⟨E,fun i j => (h i j).trans (and_congr_right fun _ => and_congr_right fun _ => ?_)⟩
  simp only [schema_eval,φ,ghSameRow_sat_l Z.1]
  rfl

include ro yo po in
theorem gh_cone_relation (od : GhODB b) (κ : H.Domain) :
    ∃ T : H.Domain, ∀ i j : H.Domain, Rd_entry_d i j T ↔ H.mem i κ ∧ H.mem j κ ∧
      GhConeBelow Z b.w R b.T b.U b.V b.E b.d Y P i.val j.val := by
  let φ : BinarySchema 9 := ⟨closedₛ ghConeBelow_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 1) .newest⟩
  let ρ : Env M 9 := ⟨fun i => [b.w,R,b.T,b.U,b.V,b.E,b.d,Y,P].get i,fun _ => R⟩
  obtain ⟨ow,ot,ou,ov,oe,odig⟩ := od
  obtain ⟨T,h⟩ := gh_hod_relation Z κ φ ρ (Fin.cases ow (Fin.cases ro (Fin.cases ot
    (Fin.cases ou (Fin.cases ov (Fin.cases oe (Fin.cases odig (Fin.cases yo
      (Fin.cases po (fun i => i.elim0))))))))))
  refine ⟨T,fun i j => (h i j).trans (and_congr_right fun _ => and_congr_right fun _ => ?_)⟩
  simp only [schema_eval,φ,ghConeBelow_sat_l Z]
  rfl

#print axioms gh_hod_relation
#print axioms gh_same_relation
#print axioms gh_cone_relation
end UltimateL.Intro.RankMarker
