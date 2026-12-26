import UltimateL_WoodinSteelNativeCodeWitness

/-! # Steel's local tower only needs to reach above the witness ordinal

Deduce the ordinal coordinate by member-fullness of the wellfounded
core, transfer the *set* witness, and reflect the existential sentence
through the elementary source map. No map from the whole tower
ultrapower into the target is requested. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.Model.SmallGraph
open UltimateL.Sealing
universe u v
variable {M N : Structure.{u}}

/-- An agreed ordinal above the demand gives the ordinal at the exact
demand; indeed the statement holds for every member of any agreed set. -/
theorem steel_code_match_member {c : M.Domain} {d y : N.Domain}
    (both : SteelCodeMatch c d) (yd : N.mem y d) :
    ∃ x, M.mem x c ∧ SteelCodeMatch x y := by
  obtain ⟨hc,hd,eq⟩ := both
  let Q := steelWFPart hc
  let P := steelWFPart hd
  let l := ground_map_l Q (steel_wf_part_wellfounded hc)
  let r := ground_map_l P (steel_wf_part_wellfounded hd)
  let a : Q.Domain := ⟨c,hc⟩
  let b : P.Domain := ⟨d,hd⟩
  let t : P.Domain := ⟨y,hd.inv yd⟩
  have fullL := ground_map_full_l Q (steel_wf_part_wellfounded hc)
  have fullR := ground_map_full_l P (steel_wf_part_wellfounded hd)
  have into : sg_structure.{u}.mem (r t) (r b) := (fullR b _).mpr ⟨t,yd,rfl⟩
  have point : l a = r b := eq
  obtain ⟨x,hx,im⟩ := (fullL a _).mp (point.symm ▸ into)
  exact ⟨x.val,hx,x.property,t.property,im⟩

/-- Reflect an outer witness all the way to the original query model.
The comparison may be selected after the real and the upper bound
are known. An agreed *ceiling*, not the demand ordinal or the witness,
is enough. -/
theorem steel_elementary_point_from_height {W : Structure.{v}} (ZW : W.Models ZF)
    (m : SteelNativeHCCore M) (n : SteelNativeHCCore N)
    (j : W.Domain → M.Domain)
    (elementary : ∀ {d} (ψ : Formula 1 d), ψ.FreeClosed → ∀ (ρ : Env W d) (η : Env M d),
      (∀ k, j (ρ.bound k) = η.bound k) → (Formula.satisfies η ψ ↔ Formula.satisfies ρ ψ))
    {S w R A x : W.Domain} {S' A' x' β top : N.Domain} {c : M.Domain}
    (jw : j w = m.w) (jr : j R = m.R)
    (rs : SteelCodeMatch m.R n.R) (ss : SteelCodeMatch (j S) S')
    (pa : SteelCodeMatch (j A) A') (pt : SteelCodeMatch (j x) x')
    (cap : M.IsOrdinal c) (both : SteelCodeMatch c top) (reach : N.mem β top ∨ β = top)
    (φ : HcTwoFormula 1) {T : N.Domain}
    (yes : HcWitnessAt S' n.w n.R A' β T φ (fun _ => x')) :
    ∃ α B, W.IsOrdinal α ∧ HcWitnessAt S w R A α B φ (fun _ => x) := by
  obtain ⟨α,ord,idx⟩ : ∃ α : M.Domain, M.IsOrdinal α ∧ SteelCodeMatch α β := by
    rcases reach with lt | eq
    · obtain ⟨α,low,hit⟩ := steel_code_match_member both lt
      exact ⟨α,cap.mem low,hit⟩
    · exact ⟨c,cap,eq.symm ▸ both⟩
  obtain ⟨B,_,lower⟩ := steel_native_witness_from_codes m n rs ss pa idx φ (fun _ => j x) (fun _ => x')
    (fun _ => pt) yes
  rw [← jw,← jr] at lower
  let ρ : Env W 5 := ⟨fun i => [x,A,R,w,S].get i,fun _ => A⟩
  let η : Env M 5 := image_env_l j ρ
  have mYes := (hcSavedAtPoint_truth m.Z φ η).mpr ⟨α,B,ord,lower⟩
  exact (hcSavedAtPoint_truth ZW φ ρ).mp ((elementary _ (hcSavedAtPoint_closed φ) ρ η (fun _ => rfl)).mp mYes)

#print axioms steel_code_match_member
#print axioms steel_elementary_point_from_height
end UltimateL.Intro.WeakCollapse
