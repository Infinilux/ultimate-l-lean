import UltimateL_WoodinGHLocalCodingDerivation
import UltimateL_WoodinGHDecoderTask

/-! The chart used by the decoder exists on every alphabet up to the first exit. Only the single word under consideration needs a presentation. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {w R θ P I F E D G U X Y W H κ η A B x y d i j Λ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

include Z in
theorem gh_plain_pointwise (space : Fseq_space_d J w P D)
    (chart : GhPlainChart Z w R θ D) :
    ∃ G, GhPointwiseChart Z w R θ P D G := by
  obtain ⟨G,fn,onto,each⟩ := chart
  exact ⟨G,space,fn,onto,each⟩

include real ad dc th ok small bad in
theorem gh_exit_pointwise (size : M.CardinalLessOrEqual J P κ) :
    ∃ D G, GhPointwiseChart Z w R θ P D G := by
  obtain ⟨D,space⟩ := ZF.fseq_space_exists_l J Z real.1 P
  obtain ⟨_,_,_,_,charts⟩ := gh_exit_package Z real ad dc th ok small bad
  exact ⟨D,gh_plain_pointwise Z space (charts P size D space)⟩

include real ad dc th ok small bad in
theorem gh_exit_vote (pt : M.mem P θ) (size : M.CardinalLessOrEqual J P κ)
    (no : ¬ GhMeasureCover Z w R P) :
    ∃ D G, GhPointwiseChart Z w R θ P D G ∧
      ∀ E, M.MemberSubset E R → ∃ X U f, GhActualVote (M := M) w R P G E X U f := by
  obtain ⟨D,G,chart⟩ := gh_exit_pointwise Z real ad dc th ok small bad size
  exact ⟨D,G,chart,fun _ => gh_pointwise_vote_exists Z real ad dc th pt no chart⟩

include real ad dc th ok small bad in
theorem gh_first_exit_alternatives :
    (GhMeasureCover Z w R κ ∧
      ∀ Y, M.MemberSubset Y R → GhOrdinaryProjection Z w κ Y → GhPresented Z w R θ Y) ∨
    ∃ D G, GhPointwiseChart Z w R θ κ D G ∧
      ∀ E, M.MemberSubset E R → ∃ X U f, GhActualVote (M := M) w R κ G E X U f := by
  have kt := (gh_exit_package Z real ad dc th ok small bad).2.1
  by_cases cov : GhMeasureCover Z w R κ
  · left
    refine ⟨cov,?_⟩
    rintro Y yr ⟨_,_,_,pair,space,tree,test⟩
    exact gh_wilson_tree Z dc real ad th kt pair space cov yr tree test
  exact .inr (gh_exit_vote Z real ad dc th ok small bad kt
    (ZF.exists_inclusionInjection Z J (fun _ h => h)) cov)

#print axioms gh_plain_pointwise
#print axioms gh_exit_pointwise
#print axioms gh_exit_vote
#print axioms gh_first_exit_alternatives
end UltimateL.Intro.RankMarker
