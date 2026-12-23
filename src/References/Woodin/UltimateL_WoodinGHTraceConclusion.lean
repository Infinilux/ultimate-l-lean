import UltimateL_WoodinGHTraceScope
import UltimateL_Intro_Main

/-! The paper's last step only needs separation of its trace sentence.
This adapter does not assume a pointwise capture theorem or a well-ordering
of the entire relative power set. The presentation premise remains explicit;
the consistency premise of Corollary 3.9 is not removed. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive LargeCardinal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse

theorem gh_countable_separation_of_no_trace
    (h : Derives ultimateZFC (negative traceSentence)) : CountableSeparation := by
  intro A C _ u w R Γ real good tr
  exact satisfies_negative.mp
    (FirstOrderSemantics.sound_l (models_ultimateZFC.mpr ⟨C,u⟩) h)
    ((trace_iff (ZFC.models_zf_l C) real good).mpr tr)

theorem gh_cor38_of_trace_presentation
    (hyp : NativeInputs.{0}) (find : GhTracePresentation) : Cor38 :=
  native_cor38 hyp (gh_countable_separation_of_no_trace (gh_trace_separation_of_presentation find))

theorem gh_cor39_of_trace_presentation
    (hyp : NativeInputs.{0}) (find : GhTracePresentation)
    (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  native_no_definable_candidate hyp
    (gh_countable_separation_of_no_trace (gh_trace_separation_of_presentation find)) con

#print axioms gh_countable_separation_of_no_trace
#print axioms gh_cor38_of_trace_presentation
#print axioms gh_cor39_of_trace_presentation
end UltimateL.Intro.RankMarker
