import UltimateL_Woodin49
import ColumnZhuPovedaBridge
import Lean.Util.CollectAxioms

/-!
The actual §3.7 trace derivation and fixed-model Woodin trace separation
are instantiated together. Corollary 3.9 retains its consistency premise.
-/
namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive LargeCardinal

/-- Poveda Corollary 3.8, with both formerly separate derivations supplied. -/
theorem poveda38_final : Cor38 :=
  zhu_cor38_of_trace_derivation UltimateL.Intro.WeakCollapse.poveda37_derivation

/-- Poveda Corollary 3.9, retaining exactly its necessary consistency premise. -/
theorem poveda39_final (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  zhu_cor39_of_trace_derivation UltimateL.Intro.WeakCollapse.poveda37_derivation con

open Lean in
run_cmd do
  for n in [``poveda38_final, ``poveda39_final] do
    for a in (← Lean.collectAxioms n) do
      unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
        throwError "Final Poveda endpoint {n} depends on unexpected axiom {a}"

#print axioms poveda38_final
#print axioms poveda39_final

end UltimateL.Intro
