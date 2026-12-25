import UltimateL_Woodin49
import UltimateL_WoodinGHMartinTwoSuslin
import UltimateL_WoodinGHSteelTrangRealHull
import UltimateL_WoodinIssue30Downstream
import Lean.Util.CollectAxioms

-- Issue #30: fixed marked SCS basis is still an input.  Check only the actual downstream bridge and the proved trace tests.
#check UltimateL.Intro.WeakCollapse.trace_tests
#print axioms UltimateL.Intro.WeakCollapse.trace_tests
#check UltimateL.Intro.RankMarker.gh_martin_relative_scs
#print axioms UltimateL.Intro.RankMarker.gh_martin_relative_scs
#check UltimateL.Intro.RankMarker.gh_separation_of_marked_scs_martin
#print axioms UltimateL.Intro.RankMarker.gh_separation_of_marked_scs_martin
#check UltimateL.Intro.Issue30.countableSeparation_of_negTrace
#print axioms UltimateL.Intro.Issue30.countableSeparation_of_negTrace
#check UltimateL.Intro.Issue30.cor38_and_cor39_of_negTrace
#print axioms UltimateL.Intro.Issue30.cor38_and_cor39_of_negTrace

open Lean in
run_cmd do
  let checked := #[
    ``UltimateL.Intro.WeakCollapse.trace_tests,
    ``UltimateL.Intro.RankMarker.gh_martin_relative_scs,
    ``UltimateL.Intro.RankMarker.gh_separation_of_marked_scs_martin,
    ``UltimateL.Intro.Issue30.countableSeparation_of_negTrace,
    ``UltimateL.Intro.Issue30.cor38_and_cor39_of_negTrace]
  for decl in checked do
    for ax in (← Lean.collectAxioms decl) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
