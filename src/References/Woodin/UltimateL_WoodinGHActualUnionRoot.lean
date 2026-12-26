import UltimateL_WoodinGHReadyUnionExit
import UltimateL_WoodinGHReadyWadgeTable
import UltimateL_WoodinGHReadyPrograms

/-! Both components of closure hold for the actual selected Jensen
levels. No Wadge table, program, choice of reductions, or closure of
presentations in arbitrary inner models is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_actual_level_table_and_cover {w R : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) : GhLevelTableAndCover Z w R := by
  intro B S T _ seed tr st ready
  have bt : M.mem B T := by
    obtain ⟨p,hp,tc⟩ := seed
    exact tr S st B (tc.1 p tc.2.1 B ((hp B).mpr (.inl rfl)))
  exact ⟨gh_ready_real_table Z real seed tr st ready bt,
    fun _ _ _ ord fn onto ct cmp => gh_ready_program_cover Z real ad seed tr st ready ord fn onto ct cmp⟩

variable {w R θ κ I W E f g x : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (ko : M.IsOrdinal κ) (earlier : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (fail : ¬ GhUnionClosed Z w R θ κ)
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M:=M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M:=M) R W κ E)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i))

include real ad dc th finite mn ko earlier fail parts union idx xr yes in
theorem gh_actual_union_exit :
    GhAllTreeOriginalRoots Z w R θ κ ∨
      ∃ B S D, M.MemberSubset B R ∧ GhPresented Z w R θ B ∧ Seed (M:=M) B R S ∧
        GhNamedOriginalRoot Z R θ S x φ ∧ M.MemberSubset D R ∧ La_d S D ∧
        GhPresented Z w R θ D ∧ Rt_truth_d D R (ghTraceReal φ cl) (fun i => [x,f,g].get i) :=
  gh_ready_union_exit Z real ad dc th finite mn ko earlier fail
    (gh_actual_level_table_and_cover Z real ad) parts union idx xr φ cl yes

include real ad dc th finite mn ko earlier fail parts union idx xr yes in
theorem gh_actual_exit_tree_and_union (tree : GhOrdinaryProjection Z w κ E) :
    ∃ B S, M.MemberSubset B R ∧ GhPresented Z w R θ B ∧ Seed (M:=M) B R S ∧
      GhNamedOriginalRoot Z R θ S x φ :=
  gh_ready_exit_tree_and_union Z real ad dc th finite mn ko earlier fail
    (gh_actual_level_table_and_cover Z real ad) parts union idx xr φ cl yes tree

#print axioms gh_actual_level_table_and_cover
#print axioms gh_actual_union_exit
#print axioms gh_actual_exit_tree_and_union
end UltimateL.Intro.RankMarker
