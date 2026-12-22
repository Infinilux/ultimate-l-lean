import UltimateL_SideClosed
import YesMetaZFC.Model.Forcing.Stage.AntichainChoice

/-!
# Internally selecting a long descending sequence through dense rows

The arbitrary ordinal used as the row index may be externally ill-founded.
The graph is obtained with ZFC's internal choice selector and ZF's internal
transfinite recursion. The operator is totalized by p (the fixed top of
the cone), not by a choice of an external sequence. Later we show that
a fallback is impossible, using closure of the side forcing.
-/

namespace UltimateL.CoveringInternal

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CaptureModel

universe u
variable {M : Structure.{u}}

set_predicate Round_d / round_m (R p H F q) in M :=
  ⟪entry_sat_l(q, p, R) ∧
    (∀ j, ∀ r, entry_sat_l(j, r, F) → entry_sat_l(q, r, R)) ∧
    (∃ i, (∀ j, j ∈ i ↔ (∃ r, entry_sat_l(j, r, F))) ∧ entry_sat_l(i, q, H))⟫

set_predicate SelectRound_d / selectRound_m (P R p H B F q) in M :=
  ⟪∃ T, (∀ x, x ∈ T ↔ x ∈ P ∧ round_sat_l(R, p, H, F, x)) ∧
    ((q ∈ T ∧ entry_sat_l(T, q, B)) ∨
      ((∀ y, y ∉ T) ∧ Formula.satisfies_extensionalEq_iff_eq(q, p)))⟫

variable (C : M.Models ZFC) {P R : M.Domain}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- A set-coded sequence. If no choice is available at a step,
the output is p. Otherwise it first meets the row and extends all
earlier entries. -/
theorem dense_history {μ : M.Domain} (ord : M.IsOrdinal μ) (P R p H : M.Domain) :
    ∃ F, M.IsSequenceOfLength I F μ ∧
      ∀ i q, Entry_d M i q F →
        ∃ f, M.IsRestrictionOf I f F i ∧
          ((M.mem q P ∧ Round_d R p H f q) ∨
            ((∀ y, M.mem y P → ¬ Round_d R p H f y) ∧ q = p)) := by
  classical
  obtain ⟨B, hb⟩ := ZFC.selector_l C I P
  let ρ : Env M 5 := ⟨fun i => [P, R, p, H, B].get i, fun _ => p⟩
  let φ : BinarySchema 5 := {
    code := closedₛ selectRound_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 1) .newest }
  have sat f q : φ.denote ρ f q ↔ SelectRound_d P R p H B f q :=
    readₛ selectRound_sat_l C.1 ..
  have functional : M.IsClassFunctionOnTransfiniteSequences I (φ.denote ρ) := by
    intro F _
    obtainₛ T, ht := ⟪x ∈ P | round_sat_l(R, p, H, F, x)⟫
    have uniq V (hv : ∀ x, M.mem x V ↔ M.mem x P ∧ Round_d R p H F x) : V = T :=
      C.1.eq_of_same_members V T (fun x => (hv x).trans (ht x).symm)
    by_cases ne : ∃ x, M.mem x T
    · obtain ⟨x, hx, hc, unique⟩ := hb T (fun x h => ((ht x).mp h).1) ne
      refine ⟨x, (sat F x).mpr ⟨T, ht, Or.inl ⟨hx, hc⟩⟩, fun y hy => ?_⟩
      obtain ⟨V, hv, hit⟩ := (sat F y).mp hy
      have := uniq V hv
      subst V
      exact hit.elim (fun h => unique y h.1 h.2) (fun h => (h.1 x hx).elim)
    · refine ⟨p, (sat F p).mpr ⟨T, ht, Or.inr ⟨fun x hx => ne ⟨x, hx⟩, rfl⟩⟩, fun y hy => ?_⟩
      obtain ⟨V, hv, hit⟩ := (sat F y).mp hy
      have := uniq V hv
      subst V
      exact hit.elim (fun h => (ne ⟨y, h.1⟩).elim) And.right
  obtain ⟨F, rec⟩ := ZF.recursiveSequence_exists Z I ρ φ functional ord
  refine ⟨F, rec.1, fun i q iq => ?_⟩
  obtain ⟨f, cut, step⟩ := rec.2 i ((rec.1.2.2 i).mpr ⟨q, iq⟩) q iq
  obtain ⟨T, ht, hit⟩ := (sat f q).mp step
  exact ⟨f, cut, hit.imp (fun h => (ht q).mp h.1)
    (fun h => ⟨fun x hx sub => h.1 x ((ht x).mpr ⟨hx, sub⟩), h.2⟩)⟩

end UltimateL.CoveringInternal
