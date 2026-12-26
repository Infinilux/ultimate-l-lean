import ColumnZhuUltimateTraceSeparation
import UltimateL_Intro_Main

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive LargeCardinal
open UltimateL.Sealing
open UltimateL.RouteCol

/-- Object-language bridge from the already established Poveda §3.7 trace
derivation to §3.8, using the exact opposite trace sentence proved by the
fixed-model Zhu/SCS construction. -/
theorem zhu_cor38_of_trace_derivation
    (section37 : Derives (withWoodins supercompactSentence) traceSentence) :
    Cor38 := by
  unfold Cor38
  apply FirstOrderSemantics.complete_l (complete_ext (.inl (.zf .extensionality)))
  intro M hm
  apply satisfies_negative.mpr
  intro hsc
  obtain ⟨C, u⟩ := models_ultimateZFC.mp hm
  have ht : M.SatisfiesSentence traceSentence :=
    FirstOrderSemantics.sound_l (withWoodins_iff.mpr ⟨C, u.woodins, hsc⟩) section37
  exact (satisfies_negative.mp (FirstOrderSemantics.sound_l hm zhu_ultimate_trace_separation)) ht

/-- The checked §3.9 consequence retains the original consistency premise. -/
theorem zhu_cor39_of_trace_derivation
    (section37 : Derives (withWoodins supercompactSentence) traceSentence)
    (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  OfNoCandidates.no_definable_candidate
    (fun M => refute_candidate (zhu_cor38_of_trace_derivation section37) M) con

#print axioms zhu_cor38_of_trace_derivation
#print axioms zhu_cor39_of_trace_derivation
end UltimateL.Intro
