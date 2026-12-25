import UltimateL_WoodinSealing
import UltimateL_Intro_WeakCollapse
import Lean.Util.CollectAxioms

/-! Issue #30 downstream handoff. The reflection route's output is an
object-language derivation of the negated trace sentence. It supplies
the separation actually used by the corollaries, without proving or
assuming the stronger choice, free-coloring, or pointwise hypotheses. -/
namespace UltimateL.Intro.Issue30
open YesMetaZFC.SetTheory
open Definitional.Project
open UltimateL.Sealing

theorem countableSeparation_of_negTrace
    (reflected : Derives ultimateZFC (negative traceSentence)) :
    CountableSeparation := by
  intro A C _countable u w R Γ real good hTrace
  have bad := satisfies_negative.mp
    (FirstOrderSemantics.sound_l (models_ultimateZFC.mpr ⟨C,u⟩) reflected)
  exact bad ((satisfies_trace (ZFC.models_zf_l C)).mpr ⟨w,R,Γ,real,good,hTrace⟩)

theorem cor38_and_cor39_of_negTrace
    (tests : TraceTests.{0})
    (reflected : Derives ultimateZFC (negative traceSentence)) :
    Cor38 ∧ (Consistent conjectureTheory →
      ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ) :=
  ⟨native_cor38 tests.inputs (countableSeparation_of_negTrace reflected),
    native_no_definable_candidate tests.inputs (countableSeparation_of_negTrace reflected)⟩

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``cor38_and_cor39_of_negTrace
  if axioms.contains ``sorryAx then
    throwError "Issue #30 downstream depends on sorryAx"

#print axioms countableSeparation_of_negTrace
#print axioms cor38_and_cor39_of_negTrace
end UltimateL.Intro.Issue30
