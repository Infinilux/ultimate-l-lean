import UltimateL_WoodinGHOriginalExitEscape
import UltimateL_WoodinGHIndexedGap
import UltimateL_WoodinGHProjectionExit

/-! If the decoded layer captures all first-exit unions, all fixed-test solutions, simultaneously, are
strictly above every first-exit union. The comparison is between an
arbitrary solution and an arbitrary union, using just one least solution. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R θ κ x f g I A S Y E D H B U β : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (ok : M.IsOrdinal κ) (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)

include real ad dc th finite mn ok small bad in
theorem gh_original_captured_degrees
    (orig : GhOriginalSeed (M:=M) R x A S Y)
    (capture : ∀ H, GhLevelUnion Z w R θ κ H → M.mem H Y) :
    ∀ B, M.MemberSubset B R → ¬ M.mem B Y →
      GhLargeGaps Z w R θ κ B ∧
      (∀ H, GhLevelUnion Z w R θ κ H →
        WadgeStrict w R H B ∧ ¬ EitherReduces (M:=M) w R B H) ∧
      ∀ P, M.IsOrdinal P → GhOrdinaryProjection Z w P B → M.mem κ P := by
  intro B br out
  refine ⟨?_,?_,?_⟩
  · exact fun _ size => gh_large_remainder Z real ad dc th br (fun lev => out (capture B lev)) size
  · intro H lev
    have no : ¬ EitherReduces (M:=M) w R B H := fun le =>
      out (gh_original_closed Z real orig (capture H lev) br le)
    obtain ⟨_,_,law⟩ := lev
    exact ⟨gh_wadge_strict_of_not_reverse Z real finite
      (unary_wadge_semilinearity_of_ad Z real ad) (fun y yh => ((law y).mp yh).1) br
      (fun le => no ((gh_signed_iff_either_reduces Z real finite br).mp le)),no⟩
  intro P op proj
  rcases KP.ordinal_trichotomy_l K ok op with eq|lt|gt
  · subst P
    exact (out (capture B (gh_level_union_of_projection Z real ad dc th ok small bad br proj))).elim
  · exact lt
  have bp := (gh_exit_short_cover Z real ad dc th ok small bad gt).2 B br proj
  obtain ⟨U,ur,_,levels,first⟩ := gh_first_omission_by_levels Z real ad dc th bad finite mn
  have low := gh_wadge_strict_of_not_reverse Z real finite
    (unary_wadge_semilinearity_of_ad Z real ad) br ur ((first B br).mp bp)
  exact (out (gh_original_closed Z real orig (capture U levels) br (.inl low.1))).elim

include ok small bad in
set_option maxHeartbeats 1500000 in
theorem gh_least_original_exit_alternative (gap : GhIndexedGap Z w R θ I x f g) :
    ∃ E A S Y D, M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R ∧
      GhOriginalSeed (M:=M) R x A S Y ∧ GhMarkedDiagonal (M:=M) w R f g E D ∧
      ¬ M.mem D Y ∧
      (∀ B, M.MemberSubset B R → GhFixedGoal (M:=M) x f g B R →
        EitherReduces (M:=M) w R E B ∧ ¬ M.mem B Y) ∧
      ((M.mem κ Y ∧ (∀ B, M.MemberSubset B R → M.mem B Y → GhPresented Z w R θ B) ∧
          ∀ U, Ja_d (M:=M) S κ U → ¬ GhNativeRootDecoder (M:=M) U x decode) ∨
        ((∀ H, GhLevelUnion Z w R θ κ H → M.mem H Y) ∧ GhLargeGaps Z w R θ κ D ∧
        ∀ B, M.MemberSubset B R → GhFixedGoal (M:=M) x f g B R →
          GhLargeGaps Z w R θ κ B ∧
          (∀ H, GhLevelUnion Z w R θ κ H →
            WadgeStrict w R H B ∧ ¬ EitherReduces (M:=M) w R B H) ∧
          ∀ P, M.IsOrdinal P → GhOrdinaryProjection Z w P B → M.mem κ P)) := by
  obtain ⟨E,A,S,Y,D,er,yes,orig,_,diag,out,_,_,least⟩ :=
    gh_least_original Z gap.real gap.ad gap.dc gap.idx gap.xr gap.finite gap.minimum gap.start
  refine ⟨E,A,S,Y,D,er,yes,orig,diag,out,least,?_⟩
  by_cases escape : ∃ H, GhLevelUnion Z w R θ κ H ∧ ¬ M.mem H Y
  · have all := (gh_original_escape_iff Z gap.real gap.ad gap.dc gap.theta gap.finite
      gap.minimum ok small bad orig).mp escape
    have pa := all A orig.1 orig.members.1
    have ky := gh_original_seed_above_exit Z gap.real gap.ad gap.dc gap.theta ok small bad
      gap.idx gap.xr gap.miss orig pa
    exact .inl ⟨ky,all,fun _ level top => gap.miss (gh_decoder_at_first_exit Z
      gap.real gap.ad gap.dc gap.theta ok small bad gap.idx gap.xr orig.1 orig.2.1 pa level top)⟩
  have capture H (lev : GhLevelUnion Z w R θ κ H) : M.mem H Y :=
    Classical.byContradiction fun out => escape ⟨H,lev,out⟩
  have all := gh_original_captured_degrees Z gap.real gap.ad gap.dc gap.theta
    gap.finite gap.minimum ok small bad orig capture
  exact .inr ⟨capture,(all D diag.1 out).1,fun B br b => all B br (least B br b).2⟩

#print axioms gh_original_captured_degrees
#print axioms gh_least_original_exit_alternative
end UltimateL.Intro.RankMarker
