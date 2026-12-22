import UltimateL_WoodinDerivedHCSameReals
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax

/-! # Reflection at the actual saved relative witness stage

The full same-reals comparison identifies the relative Jensen level at
a saved ordinal and reflects the actual candidate and its two-predicate
HC test. It also preserves absence of earlier witnesses. This isolates
the first-stage readback in Steel 6.4 from the tree-production and
stationary-tower realization statements. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (e : FullMap M E)
variable (ZM : M.Models ZF) (ZE : E.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP ZM)
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

noncomputable def HcWitnessIn {N : Structure} {n : Nat} (ω R A D B : N.Domain)
    (φ : HcTwoFormula n) (x : Fin n → N.Domain) : Prop :=
  N.mem A D ∧ N.mem B D ∧ N.MemberSubset B R ∧ φ.truth (Kh_counted_d ω) A B x

noncomputable def HcWitnessAt {N : Structure} {n : Nat} (S ω R A α B : N.Domain)
    (φ : HcTwoFormula n) (x : Fin n → N.Domain) : Prop :=
  ∃ D, Relative.Ja_value_d S α D ∧ HcWitnessIn ω R A D B φ x

/-- At an ordinal in the actual range, the witness-stage condition is
preserved. The level equality comes from the relative recursion,
not from demanding ambient elementarity. -/
theorem hc_witness_at_image {S ω R A α B : M.Domain}
    (ba : Baire_d I ω R) (baE : Baire_d J (e.map ω) (e.map R)) (dc : Dc_d I ω)
    {n : Nat} (φ : HcTwoFormula n) (x : Fin n → M.Domain) :
    HcWitnessAt S ω R A α B φ x ↔
      HcWitnessAt (e.map S) (e.map ω) (e.map R) (e.map A) (e.map α) (e.map B) φ (e.map ∘ x) := by
  have ht := hc_two_truth_of_full_real_set e ZM ZE ba baE dc (A := A) (B := B) φ x
  have sub := image_subset_iff_l e.map e.inj e.full (a := B) (b := R)
  constructor
  · rintro ⟨D,hD,inA,inB,sB,yes⟩
    exact ⟨e.map D,Relative.ja_value_image_l e.map e.inj e.full hD,e.mem.mpr inA,e.mem.mpr inB,sub.mpr sB,ht.mp yes⟩
  · rintro ⟨D,hD,inA,inB,sB,yes⟩
    obtain ⟨D₀,d₀⟩ := Relative.ja_value_exists_l S (ZF.models_kpi_l ZM) α
    have same := Relative.ja_value_unique_l (e.map S) (ZF.models_kpi_l ZE)
      (Relative.ja_value_image_l e.map e.inj e.full d₀) hD
    exact ⟨D₀,d₀,e.mem.mp (same.symm ▸ inA),e.mem.mp (same.symm ▸ inB),sub.mp sB,ht.mpr yes⟩

/-- The upper candidate was not assumed to be in the range. It is
forced into the range by membership in the exact saved relative level,
and its witness truth is then reflected by full same-real coding. -/
theorem hc_saved_witness_reflect {S ω R A α : M.Domain} {Bstar : E.Domain}
    (ba : Baire_d I ω R) (baE : Baire_d J (e.map ω) (e.map R)) (dc : Dc_d I ω)
    {n : Nat} (φ : HcTwoFormula n) (x : Fin n → M.Domain)
    (candidate : HcWitnessAt (e.map S) (e.map ω) (e.map R) (e.map A) (e.map α) Bstar φ (e.map ∘ x)) :
    ∃ B, e.map B = Bstar ∧ HcWitnessAt S ω R A α B φ x := by
  obtain ⟨D₀,d₀⟩ := Relative.ja_value_exists_l S (ZF.models_kpi_l ZM) α
  obtain ⟨D,d,ha,hb,sub,trueφ⟩ := candidate
  have same := Relative.ja_value_unique_l (e.map S) (ZF.models_kpi_l ZE)
    (Relative.ja_value_image_l e.map e.inj e.full d₀) d
  obtain ⟨B,_,eq⟩ := (e.full D₀ Bstar).mp (same.symm ▸ hb)
  exact ⟨B,eq,(hc_witness_at_image e ZM ZE ba baE dc φ x).mpr (eq.symm ▸ ⟨D,d,ha,hb,sub,trueφ⟩)⟩

/-- Minimality reflects for the very same candidate stage, rather than
selecting a new upper stage after changing model. -/
theorem hc_first_saved_witness_reflect {S ω R A α : M.Domain} {Bstar : E.Domain}
    (ba : Baire_d I ω R) (baE : Baire_d J (e.map ω) (e.map R)) (dc : Dc_d I ω)
    {n : Nat} (φ : HcTwoFormula n) (x : Fin n → M.Domain)
    (candidate : HcWitnessAt (e.map S) (e.map ω) (e.map R) (e.map A) (e.map α) Bstar φ (e.map ∘ x))
    (first : ∀ β, E.mem β (e.map α) → ∀ B, ¬
      HcWitnessAt (e.map S) (e.map ω) (e.map R) (e.map A) β B φ (e.map ∘ x)) :
    ∃ B, e.map B = Bstar ∧ HcWitnessAt S ω R A α B φ x ∧
      ∀ β, M.mem β α → ∀ W, ¬ HcWitnessAt S ω R A β W φ x := by
  obtain ⟨B,eq,hB⟩ := hc_saved_witness_reflect e ZM ZE ba baE dc φ x candidate
  exact ⟨B,eq,hB,fun β hβ W hW => first (e.map β) (e.mem.mpr hβ) (e.map W)
    ((hc_witness_at_image e ZM ZE ba baE dc φ x).mp hW)⟩

#print axioms hc_saved_witness_reflect
#print axioms hc_first_saved_witness_reflect
end UltimateL.Intro.WeakCollapse
