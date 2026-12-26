import UltimateL_WoodinGHOriginalBoundary
import UltimateL_WoodinGHLevelBoundary
import UltimateL_WoodinGHJumpRoot
import UltimateL_WoodinGHOriginalExitHeight

/-! At the first failure, one escaping union suffices for presentation of
every real set in the *same* decoded layer. A single first omitted degree
tests escape simultaneously for all original seeds. -/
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
theorem gh_original_escape_iff (orig : GhOriginalSeed (M:=M) R x A S Y) :
    (∃ H, GhLevelUnion Z w R θ κ H ∧ ¬ M.mem H Y) ↔
      ∀ B, M.MemberSubset B R → M.mem B Y → GhPresented Z w R θ B := by
  constructor
  · rintro ⟨H,⟨W,parts,union⟩,outside⟩ B br by'
    obtain ⟨_,seed,tr,⟨sy,ready⟩,_⟩ := orig
    exact Classical.byContradiction fun miss =>
      outside (gh_jump_union_inside Z real ad dc th finite mn ok small bad br
        seed tr sy ready miss by' parts union)
  · intro all
    obtain ⟨H,hr,miss,levels,_⟩ := gh_first_omission_by_levels Z real ad dc th bad finite mn
    exact ⟨H,levels,fun hy => miss (all H hr hy)⟩

include real ad dc th finite mn ok small bad in
theorem gh_original_uniform_escape_test :
    ∃ U, M.MemberSubset U R ∧ ¬ GhPresented Z w R θ U ∧ GhLevelUnion Z w R θ κ U ∧
      (∀ B, M.MemberSubset B R → (GhPresented Z w R θ B ↔ ¬ GhSignedReducible Z R I U B)) ∧
      ∀ x A S Y, GhOriginalSeed (M:=M) R x A S Y →
        (M.mem U Y ↔ ∀ H, GhLevelUnion Z w R θ κ H → M.mem H Y) := by
  obtain ⟨U,ur,miss,levels,least⟩ := gh_first_omission_by_levels Z real ad dc th bad finite mn
  refine ⟨U,ur,miss,levels,least,fun x A S Y orig => ⟨?_,fun all => all U levels⟩⟩
  intro uy H lev
  exact Classical.byContradiction fun out =>
    miss ((gh_original_escape_iff Z real ad dc th finite mn ok small bad orig).mp
      ⟨H,lev,out⟩ U ur uy)

include real ad dc th finite mn ok small bad idx xr in
theorem gh_original_decoder_of_escape
    (orig : GhOriginalSeed (M:=M) R x A S Y) (cut : ¬ M.mem κ Y)
    (escape : ∃ H, GhLevelUnion Z w R θ κ H ∧ ¬ M.mem H Y) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  have pres := (gh_original_escape_iff Z real ad dc th finite mn ok small bad orig).mp escape
  exact Classical.byContradiction fun miss =>
    cut (gh_original_seed_above_exit Z real ad dc th ok small bad idx xr miss orig
      (pres A orig.1 orig.members.1))

include real ad dc th finite mn ok small bad idx xr in
theorem gh_original_decoder_of_signed_diagonal
    (orig : GhOriginalSeed (M:=M) R x A S Y) (cut : ¬ M.mem κ Y)
    (cols : GhReadsColumns (M:=M) w R f g E Y)
    (diag : GhMarkedDiagonal (M:=M) w R f g E D)
    (side : GhEitherLevels Z w R θ κ D) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  apply gh_original_decoder_of_escape Z real ad dc th finite mn ok small bad idx xr orig cut
  have out := gh_diagonal_outside Z real idx orig cols diag
  rcases side with lev|⟨C,cm,lev⟩
  · exact ⟨D,lev,out⟩
  refine ⟨C,lev,fun cy => out ?_⟩
  obtain ⟨_,lim,level,_⟩ := orig.2.2.2.2.1
  have ry := orig.members.2.2
  obtain ⟨V,vy,law⟩ := (plain_jensen_limit_rud Z lim level).exists_l K .diff ry cy ry
  have rev : Cm_d R C D := by
    intro y
    exact ⟨fun yd => ⟨diag.1 y yd,fun yc => ((cm y).mp yc).2 yd⟩,
      fun ⟨yr,h⟩ => Classical.byContradiction fun no => h ((cm y).mpr ⟨yr,no⟩)⟩
  exact cm_unique_l Z.1 (show Cm_d R C V from law) rev ▸ vy

#print axioms gh_original_escape_iff
#print axioms gh_original_uniform_escape_test
#print axioms gh_original_decoder_of_escape
#print axioms gh_original_decoder_of_signed_diagonal
end UltimateL.Intro.RankMarker
