import UltimateL_WoodinGHFiniteReal

/-! A real selected by a singleton Σ²₁ definition from finitely many
HOD real parameters belongs to HOD. No scale is used to select it. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

def GhSigmaAt {n : Nat} (R : M.Domain) (v : Fin n → M.Domain) (test : M.Domain → Prop) : Prop :=
  ∃ φ : Rt_form_m (n+1), ∀ y, M.mem y R →
    (test y ↔ ∃ D, M.MemberSubset D R ∧ Rt_truth_d D R φ (Fin.cases y v))

private def ghPinSlots {n} : Fin (n+1) → Term (n+3) :=
  Fin.cases (.bound 1) (fun i => .bound i.succ.succ.succ)

private noncomputable def ghPinMatrix {n} (φ : Rt_form_m (n+1)) : Formula 1 (n+2) :=
  .conj (.mem .newest (.bound 1)) (.existsE (.conj (Formula.subset .newest (.bound 2))
    (rt_lower_m φ .newest (.bound 2) ghPinSlots)))

private theorem ghPinClosed {n} (φ : Rt_form_m (n+1)) : (ghPinMatrix φ).FreeClosed := by
  have rt := rt_lower_closed_l φ (.newest : Term (n+3)) (.bound 2) ghPinSlots rfl rfl
    (Fin.cases rfl (fun _ => rfl))
  have sub := (Formula.subset_freeClosed_iff (.newest : Term (n+3)) (.bound 2)).mpr ⟨rfl,rfl⟩
  exact ⟨⟨rfl,rfl⟩,sub,rt⟩

private noncomputable def ghPinDef {n} (φ : Rt_form_m (n+1)) : UnarySchema (n+1) :=
  ⟨closedₛ[ghPinClosed φ] ghPinMatrix φ⟩

include Z in
theorem gh_od_of_real_pin {ω R y : M.Domain} (real : Baire_d J ω R) (yr : M.mem y R)
    {n} {v : Fin n → M.Domain} (od : ∀ i, Od_d (v i))
    (pin : GhSigmaAt (M := M) R v (fun x => x = y)) : Od_d y := by
  obtain ⟨φ,read⟩ := pin
  let ρ : Env M (n+1) := ⟨Fin.cases R v,fun _ => R⟩
  have sat (x) : (ghPinDef φ).denote ρ x ↔ M.mem x R ∧
      ∃ D, M.MemberSubset D R ∧ Rt_truth_d D R φ (Fin.cases x v) := by
    simp only [ghPinDef,schema_eval,ghPinMatrix,Formula.satisfies_mem_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_exists_iff,Formula.satisfies_subset_iff,rt_lower_sat_l Z.1]
    refine and_congr Iff.rfl (exists_congr fun D => and_congr Iff.rfl ?_)
    have eq : (fun i => (ghPinSlots i).eval ((ρ.push x).push D)) = Fin.cases x v :=
      funext (Fin.cases rfl (fun _ => rfl))
    exact Iff.of_eq (congrArg (Rt_truth_d D R φ) eq)
  have params : ∀ i, Od_d (ρ.bound i) := Fin.cases (gh_baire_od Z real) od
  apply (ob_ordinal_parameter_l Z (real.1.isOrdinal (ZF.modelsKP Z))).mp
  exact ob_closed_l Z ω (ghPinDef φ) ρ (fun i => ob_of_od_l Z ω (params i))
    fun x => (sat x).trans ⟨fun h => (read x h.1).mpr h.2,
      fun eq => eq.symm ▸ (show M.mem y R ∧ _ from ⟨yr,(read y yr).mp rfl⟩)⟩

theorem gh_hod_real_of_od {w : H.Domain} {R y : M.Domain}
    (real : Baire_d J w.val R) (yr : M.mem y R) (od : Od_d y) : Hod_d y := by
  obtain ⟨Q,prod⟩ := ZF.exists_cartesianProduct W I w w
  let e := ghHodIncl Z
  have p := image_product_l (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full prod
  obtain ⟨T,tr,qt,all⟩ := Q.property
  refine hod_bounded_l (ZF.modelsKP Z) tr all od ?_
  intro z zy
  exact tr _ qt z ((p z).mpr ((fn0_of_function_l (ZF.modelsKP Z) ((real.2 y).mp yr)).1 z zy))

#print axioms gh_od_of_real_pin
#print axioms gh_hod_real_of_od
end UltimateL.Intro.RankMarker
