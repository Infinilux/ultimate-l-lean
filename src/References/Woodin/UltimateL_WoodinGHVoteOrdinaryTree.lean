import UltimateL_WoodinGHVoteBarrier
import UltimateL_WoodinGHVotePointTrees

/-! Ordinary projection trees suffice for the selector input to the vote
argument. This does not replace homogeneous presentation of the output. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ P G D : M.Domain} (real : Baire_d J w R)

include real in
theorem gh_vote_tests_of_ordinary_trees
    (space : Fseq_space_d J w P D) (chart : M.IsSetFunction J G)
    (cover : ∀ A, M.MemberSubset A D → ∃ y, M.mem y R ∧ Rd_entry_d y A G)
    (cols : ∀ d, M.mem d D → ∀ A, GhChartColumn (M := M) R G d A → GhPresented Z w R θ A)
    {qs : List GhRealQuery}
    (trees : ∀ n U f, M.mem n w → GhPoolEntry (M := M) w P n U → Od_d U →
      Map (M := M) w R f → GhSliceTrees Z w U R G f qs) :
    GhChartTests Z w R θ P qs := by
  refine ⟨D,G,space,chart,cover,cols,?_⟩
  intro n U f nw pool od map
  have ts : GhSliceTrees Z w U R G f qs := trees n U f nw pool od map
  obtain ⟨X,_,u,_⟩ := pool
  intro k p hp v vr large
  exact gh_slice_choice_of_trees Z real u ts p hp v vr large

#print axioms gh_vote_tests_of_ordinary_trees
end UltimateL.Intro.RankMarker
