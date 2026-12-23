import UltimateL_WoodinGHPullChoice
import UltimateL_WoodinGHResponseCover
import UltimateL_WoodinGHLocalVote

/-! One positive Wadge target for all ordinal projections. If its complement were a projection, or reduced to one, the row relation would have a selector and all the measures would be covered. -/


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

variable {f g h t u v a b c l k m n r s z V J₀ C L S T N Q o : M.Domain}
    (wk : M.mem w κ)
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M := M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M := M) R W κ A)

variable {p : M.Domain} (op : M.IsOrdinal p) (er : M.MemberSubset E R)
    (proj : GhOrdinaryProjection Z w p E) (nc : ¬ GhMeasureCover Z w R κ)

include real ad dc th in
set_option maxHeartbeats 2000000 in
theorem gh_common_projection_target (pt : M.mem P θ)
    (chart : GhPointwiseChart Z w R θ P D G) (size : M.CardinalLessOrEqual J D κ)
    (none : ¬ GhMeasureCover Z w R P) :
    ∃ B C, GhLevelUnion Z w R θ κ B ∧ Cm_d R B C ∧
      (∀ p, M.IsOrdinal p → ∀ E, M.MemberSubset E R → GhOrdinaryProjection Z w p E →
        Reduces (M := M) w R E B) ∧ ¬ ∃ p, M.IsOrdinal p ∧ GhOrdinaryProjection Z w p C := by
  obtain ⟨N,np,_⟩ := gh_pairing_od Z real
  obtain ⟨A,avoid,total⟩ := gh_row_relation Z real ad dc np th pt chart.1 G
  obtain ⟨B,C,levels,cm,rel⟩ :=
    gh_forbidden_pattern_levels Z real ad dc th np chart size avoid
  have impossible {p E} (op : M.IsOrdinal p) (proj : GhOrdinaryProjection Z w p E)
      (red : Reduces (M := M) w R C E) : False :=
    none (gh_cover_of_rows Z real ad np chart.2.1 chart.2.2.1 chart.1 avoid
      (gh_choice_of_reduced_tree Z real op total rel red proj))
  refine ⟨B,C,levels,cm,?_,?_⟩
  · intro p op E er proj
    have br : M.MemberSubset B R := by
      obtain ⟨_,_,law⟩ := levels
      exact fun x xb => ((law x).mp xb).1
    exact (unary_wadge_semilinearity_of_ad Z real ad B E C br er cm).resolve_right
      (impossible op proj)
  rintro ⟨p,op,proj⟩
  exact none (gh_cover_of_rows Z real ad np chart.2.1 chart.2.2.1 chart.1 avoid
    (gh_tree_choice Z real total (by
      obtain ⟨Q,H,T,pair,space,_,test⟩ := proj
      exact ⟨p,Q,H,T,op,pair,space,fun x xr s sr r rr split =>
        (test x (fn0_of_function_l K ((real.2 _).mp xr))).trans (rel x xr s sr r rr split)⟩)))

include real ad dc th ok small bad nc in
theorem gh_projection_target_at_exit :
    ∃ B C, GhLevelUnion Z w R θ κ B ∧ Cm_d R B C ∧
      (∀ p, M.IsOrdinal p → ∀ E, M.MemberSubset E R → GhOrdinaryProjection Z w p E →
        Reduces (M := M) w R E B) ∧ ¬ ∃ p, M.IsOrdinal p ∧ GhOrdinaryProjection Z w p C := by
  obtain ⟨inf,kt,_⟩ := gh_exit_package Z real ad dc th ok small bad
  have le : M.CardinalLessOrEqual J κ κ := ZF.exists_inclusionInjection Z J (fun _ h => h)
  obtain ⟨D,G,ch⟩ := gh_exit_pointwise Z real ad dc th ok small bad le
  exact gh_common_projection_target Z real ad dc th kt ch
    (ZF.fseq_bound_l J Z real.1 inf le ch.1) nc

include real ad dc th ok small bad op er proj nc in
theorem gh_levels_of_any_projection : GhLevelUnion Z w R θ κ E := by
  obtain ⟨_,_,levels,_,all,_⟩ := gh_projection_target_at_exit Z real ad dc th ok small bad nc
  exact gh_level_of_reduction Z real ad dc th levels er (all p op E er proj)

#print axioms gh_common_projection_target
#print axioms gh_projection_target_at_exit
#print axioms gh_levels_of_any_projection
end UltimateL.Intro.RankMarker
