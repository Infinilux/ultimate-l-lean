import UltimateL_WoodinGHSteelTrangRealHull
import UltimateL_WoodinGHMartinTwoSuslin
import UltimateL_WoodinIssue30Downstream
import UltimateL_Woodin49
import Lean.Util.CollectAxioms

/- A local audit of existing compositions. No new mathematical source,
no permission to interpret this conditional check as the basis proof. -/
namespace UltimateL.Intro.Issue30
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative
open Descriptive Internal LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open UltimateL.Intro.RankMarker

universe v

private theorem strict_fixed_basis_call
    (basis : GhTraced fun {L} B R => ∀ w x f g,
      Baire_d (kp_pair_l (ZF.modelsKP B)) w R → L.mem x R →
      Kc_index_d (kp_pair_l (ZF.modelsKP B)) w f g →
      GhMarkedSCSBasis B w R x f g) :
    Cor38 ∧ (∀ M : Structure.{v}, ¬ Candidate M) ∧
      (Consistent conjectureTheory → ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ) := by
  have negativeTrace := gh_separation_of_marked_scs_martin basis gh_martin_relative_scs
  obtain ⟨threeEight,threeNine⟩ :=
    cor38_and_cor39_of_negTrace (UltimateL.Intro.WeakCollapse.trace_tests) negativeTrace
  exact ⟨threeEight,refute_candidate threeEight,threeNine⟩

#print GhMarkedSCSBasis
#print GhTraced
#check gh_separation_of_marked_scs_martin
#check gh_martin_relative_scs
#check UltimateL.Intro.WeakCollapse.trace_tests
#check cor38_and_cor39_of_negTrace
#check strict_fixed_basis_call
#print axioms gh_separation_of_marked_scs_martin
#print axioms gh_martin_relative_scs
#print axioms UltimateL.Intro.WeakCollapse.trace_tests
#print axioms strict_fixed_basis_call

open Lean in
run_cmd do
  let axs ← Lean.collectAxioms ``strict_fixed_basis_call
  for ax in axs do
    if !(([``propext, ``Classical.choice, ``Quot.sound] : List Lean.Name).contains ax) then
      throwError "unexpected axiom {ax}"

end UltimateL.Intro.Issue30

