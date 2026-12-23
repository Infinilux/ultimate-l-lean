import UltimateL_WoodinGHMeasureCoding
import UltimateL_WoodinGHKunenWords
import UltimateL_WoodinGHContinuous

/-! If real codes cannot enumerate the measures, their membership
tests are Wadge cofinal. This works for every fixed chart of subsets
of the finite words. No chooser for the escape relation is needed. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax
variable (chart : M.IsSetFunction J G)
    (cover : ∀ A, M.MemberSubset A D → ∃ y, M.mem y R ∧ Rd_entry_d y A G)
    (space : Fseq_space_d J w P D)

def GhVoteSet (R G U A : M.Domain) : Prop :=
  ∀ y, M.mem y A ↔ M.mem y R ∧ GhVote (M := M) G y U

include real ad chart cover space in
theorem gh_vote_cofinal (no : ¬ GhMeasureCover Z w R P) (br : M.MemberSubset B R) :
    ∃ n U A, M.mem n w ∧ GhPoolEntry (M := M) w P n U ∧
      GhVoteSet (M := M) R G U A ∧ Reduces (M := M) w R B A := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨L,runs⟩ := gh_responses Z real
  apply no
  apply gh_measure_cover_of_vote_codes Z real chart cover space (B := B) (L := L)
  intro n nw U row
  exact gh_vote_code_of_avoidance Z real ad runs
    (fun A read red => bad ⟨n,U,A,nw,row,read,red⟩) br

include real ad dc chart cover space in
theorem gh_od_vote_reduction (th : Theta J R θ) (pt : M.mem P θ)
    (no : ¬ GhMeasureCover Z w R P) (br : M.MemberSubset B R) :
    ∃ n U f, M.mem n w ∧ GhPoolEntry (M := M) w P n U ∧ Od_d U ∧
      Map (M := M) w R f ∧
      ∀ x, M.mem x R → ∀ y, M.mem y R → Rd_entry_d x y f →
        (M.mem x B ↔ GhVote (M := M) G y U) := by
  obtain ⟨n,U,A,nw,⟨X,xs,u,cc⟩,read,f,map,red⟩ := gh_vote_cofinal Z real ad chart cover space no br
  exact ⟨n,U,f,nw,⟨X,xs,u,cc⟩,gh_kunen_words Z real th pt nw xs ad dc u cc,map,
    fun x xr y yr xy => (red x xr y yr xy).trans ((read y).trans (and_iff_right yr))⟩

#print axioms gh_vote_cofinal
#print axioms gh_od_vote_reduction
end UltimateL.Intro.RankMarker
