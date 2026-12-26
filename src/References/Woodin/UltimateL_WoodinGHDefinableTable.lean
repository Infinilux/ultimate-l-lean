import UltimateL_WoodinGHClubRows

/-! # Internal graphs of functional definitions with OD parameters -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {n : Nat} (φ : BinarySchema n)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate GhTable / ghTable_m (e:assign[n] A F) in M using I, φ :=
  ⟪Formula.satisfies_isRelation_iff(F) ∧
    (∀ a x, Formula.satisfies_orderedPairMem_iff(a,x,F) ↔ a ∈ A ∧ binary_pred_sat_l(e,a,x))⟫

noncomputable def ghTableSchema : UnarySchema (n+1) :=
  ⟨closedₛ ghTable_m φ (fun i => .bound ⟨i.val+2, by omega⟩) (.bound 1) .newest⟩

include Z in
theorem gh_table {ω A : M.Domain} (hw : M.IsOmega ω) (ρ : Env M n)
    (R : M.Domain → M.Domain → Prop) (sat : ∀ x y, φ.denote ρ x y ↔ R x y)
    (oa : Od_d A) (od : ∀ i, Od_d (ρ.bound i))
    (total : ∀ x, M.mem x A → ∃ y, R x y)
    (unique : ∀ x, M.mem x A → ∀ y z, R x y → R x z → y = z) :
    ∃ B F, Fn0_d A B F ∧ Od_d F ∧ ∀ x y, Rd_entry_d x y F ↔ M.mem x A ∧ R x y := by
  have all x (xa : M.mem x A) : ∃ y, φ.denote ρ x y := by
    obtain ⟨y,h⟩ := total x xa
    exact ⟨y,(sat x y).mpr h⟩
  obtain ⟨B,collect⟩ := ZF.collection_exists_d Z φ ρ A all
  have same x xa y z (h : φ.denote ρ x y) (k : φ.denote ρ x z) :=
    unique x xa y z ((sat x y).mp h) ((sat x z).mp k)
  obtain ⟨F,ff,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z J φ ρ all same (target := B) (by
    intro x y xa h
    obtain ⟨z,hz,k⟩ := collect x xa
    exact (same x xa y z h k).symm ▸ hz)
  refine ⟨B,F,fn0_of_function_l K ff,?_,fun x y => (read x y).trans (and_congr_right fun _ => sat x y)⟩
  apply (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
  refine ob_closed_l Z ω (ghTableSchema φ) (ρ.push A)
    (Fin.cases (ob_of_od_l Z ω oa) (fun i => ob_of_od_l Z ω (od i))) ?_
  intro G
  have law : (ghTableSchema φ).denote (ρ.push A) G ↔ GhTable φ J ρ A G := by
    simp only [ghTableSchema,schema_eval,ghTable_sat_l φ J]
    rfl
  refine law.trans ⟨fun h => h.1.eq_of_pairMember_iff Z.1 ff.1.1
    (fun x y => (h.2 x y).trans (read x y).symm),?_⟩
  rintro rfl
  exact ⟨ff.1.1,read⟩

#print axioms gh_table
end UltimateL.Intro.RankMarker
