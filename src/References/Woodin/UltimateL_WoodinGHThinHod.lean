import UltimateL_WoodinGHThinTree

/-! Under AD and DC the inclusion of HOD preserves all pure
HC formulas. The empty predicate and all queries used by the
comparison are obtained internally. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

variable {w e : H.Domain} {R : M.Domain} (hw : H.IsOmega w)
    (real : Baire_d J w.val R) (ad : AD_d J) (dc : Dc_d J w.val)

include hw real ad dc in
theorem gh_hod_empty_hc (zero : ∀ a, ¬ H.mem a e)
    {n} (φ : Kh_form_m n) (v : Fin n → H.Domain) (vh : ∀ i, Kh_counted_d w (v i)) :
    Kh_truth_d e (Kh_counted_d w) φ v ↔
      Kh_truth_d e.val (Kh_counted_d w.val) φ (Subtype.val ∘ v) := by
  let j := ghHodIncl Z
  have empty : ∀ a, ¬ M.mem a e.val := fun a h =>
    ((j.full e a).mp h).elim (fun b hb => zero b hb.1)
  obtain ⟨D,trace,elem⟩ := gh_hod_hc_truth Z hw real dc
    (fun a ae => (empty a ae).elim) (hod_od_l e.property)
    (gh_empty_query_trees Z ad real dc empty)
  have eq : D = e := W.1.eq_of_same_members D e fun a =>
    (trace a).trans ⟨fun h => (empty _ h).elim,fun h => (zero _ h).elim⟩
  subst D
  exact elem φ v vh

include hw real ad dc in
theorem gh_hod_empty_witness (zero : ∀ a, ¬ H.mem a e)
    {n} (φ : Kh_form_m (n+1)) (v : Fin n → H.Domain) (vh : ∀ i, Kh_counted_d w (v i))
    (ex : ∃ y, Kh_counted_d w.val y ∧
      Kh_truth_d e.val (Kh_counted_d w.val) φ (Fin.cases y (Subtype.val ∘ v))) :
    ∃ y : H.Domain, Kh_counted_d w y ∧
      Kh_truth_d e.val (Kh_counted_d w.val) φ (Fin.cases y.val (Subtype.val ∘ v)) := by
  obtain ⟨y,yh,ok⟩ := (gh_hod_empty_hc Z hw real ad dc zero (.existsE φ) v vh).mpr ex
  have same : Subtype.val ∘ Fin.cases y v = Fin.cases y.val (Subtype.val ∘ v) :=
    funext (Fin.cases rfl (fun _ => rfl))
  exact ⟨y,yh,same ▸ (gh_hod_empty_hc Z hw real ad dc zero φ (Fin.cases y v)
    (Fin.cases yh vh)).mp ok⟩

#print axioms gh_hod_empty_hc
#print axioms gh_hod_empty_witness
end UltimateL.Intro.RankMarker
