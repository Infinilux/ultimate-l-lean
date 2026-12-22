import UltimateL_GroundedGammaMatch
import UltimateL_OriginalTowerSealing
import UltimateL_PovedaWeakSealingCitation
import UltimateL_PovedaCitation

/-!
# Poveda §§3.7–3.9 from the grounded comparison

The sole non-citation premise below is `GroundedMatchInputs`. Its real
side and grounded-representation obligations are not consequences of the
two Woodin statements or part of the Steel reverse inclusion. In particular
the following is a conditional proof, not an existence theorem for a
matching Lévy generic.

The others are precisely the countable-tower Steel inclusion used in §3.4,
the collapse clause of Woodin 4.9(2), and the choice consequence of
Woodin Remark 4.4. No extra maximality, complete trace test, well-founded
ground assumption, or coded-descent hypothesis is required.
-/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open UltimateL.Intro

universe u v

/-- Fill all four trace-test fields: maximality is already proved; the UB
comparison is derived from grounded representations rather than postulated. -/
theorem GroundedMatchInputs.traceTests (H : GroundedMatchInputs.{u})
    (steel : CountableTowerSteel.{u}) (woodin49 : Derives ZFC WeakCollapse.weakSentence) :
    TraceTests.{u} :=
  PovedaWeakSealingCitation.TowerAndMatching.traceTests
    ⟨countable_maximality_for_trace, steel, H.matching⟩ woodin49

/-- Theorem 3.7 in the original arbitrary ZFC ground, without Remark 4.4. -/
theorem GroundedMatchInputs.theorem37 (H : GroundedMatchInputs.{u})
    (steel : CountableTowerSteel.{u}) (woodin49 : Derives ZFC WeakCollapse.weakSentence)
    {M : Structure.{u}} (C : M.Models ZFC) {w δ R Γ : M.Domain}
    (sc : SupercompactAt (pairs C) δ) (pc : Wd_proper_d (pairs C))
    (real : Baire_d (pairs C) w R) (good : TopGamma (M := M) w R Γ) : Trace R Γ :=
  theorem37_sc C (H.traceTests steel woodin49) sc pc real good

/-- §§3.8–3.9. The contradiction holds inside any proposed inner model,
not just the ambient universe. Consistency is needed only to conclude
nonprovability over the theory with an extendible cardinal. -/
theorem GroundedMatchInputs.cor38_and_cor39 (H : GroundedMatchInputs.{0})
    (steel : CountableTowerSteel.{0}) (woodin49 : Derives ZFC WeakCollapse.weakSentence)
    (woodin44 : WoodinChoice) :
    Cor38 ∧ (∀ M : Structure.{v}, ¬ Candidate M) ∧
      (Consistent conjectureTheory →
        ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ) := by
  obtain ⟨cor38, cor39⟩ := PovedaCitation.cor38_and_cor39_checked (H.traceTests steel woodin49) woodin44
  exact ⟨cor38, refute_candidate cor38, cor39⟩

open Lean in
run_cmd do
  for n in [``GroundedMatchInputs.traceTests, ``GroundedMatchInputs.theorem37,
      ``GroundedMatchInputs.cor38_and_cor39] do
    if (← Lean.collectAxioms n).contains ``sorryAx then
      throwError "{n}: unexpected sorryAx in the Poveda conclusion"

#print axioms GroundedMatchInputs.traceTests
#print axioms GroundedMatchInputs.theorem37
#print axioms GroundedMatchInputs.cor38_and_cor39
end UltimateL.Sealing
