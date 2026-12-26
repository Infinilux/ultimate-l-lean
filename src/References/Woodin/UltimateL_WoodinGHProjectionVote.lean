import UltimateL_WoodinGHProjectionTarget
import UltimateL_WoodinGHProjectionExit

/-! Apply a single non-cover at the first failed union length to all ordinal tree alphabets. The actual vote can still retain a prescribed presented part. -/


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

include real ad dc th ok small bad op er proj nc in
theorem gh_any_projection_vote_with_base (base : GhPresented Z w R θ A) (ae : M.MemberSubset A E) :
    ∃ W D G X U f, GhIndexUnion (M := M) R W κ E ∧
      (∀ i, M.mem i κ → ∀ B, GhIndexCell (M := M) R W i B → GhPresented Z w R θ B) ∧
      GhPointwiseChart Z w R θ κ D G ∧ GhActualVote (M := M) w R κ G E X U f ∧
      Ed_nonprincipal_d (M := M) U ∧ GhPrefixSlices (M := M) R κ W X U G f ∧
      ∃ B, M.mem B U ∧ ∀ d, M.mem d B → ∀ Y, GhWordSlice (M := M) R G f d Y →
        M.MemberSubset A Y ∧ M.MemberSubset Y E := by
  obtain ⟨_,each,law⟩ := gh_levels_of_any_projection Z real ad dc th ok small bad op er proj nc
  exact gh_martin_vote_with_base Z real ad dc th ok small bad each law base ae

include real ad dc th op er proj in
theorem gh_projection_cover_or_vote (miss : ¬ GhPresented Z w R θ E) :
    ∃ κ, M.mem κ θ ∧ M.MemberSubset κ p ∧ ¬ GhUnionClosed Z w R θ κ ∧
      (∀ i, M.mem i κ → GhUnionClosed Z w R θ i) ∧
        ((M.mem κ p ∧ GhMeasureCover Z w R κ) ∨
          (¬ GhMeasureCover Z w R κ ∧ ∃ W,
            (∀ i, M.mem i κ → ∀ A, GhIndexCell (M := M) R W i A → GhPresented Z w R θ A) ∧
            GhIndexUnion (M := M) R W κ E ∧ GhConcreteVote Z w R θ κ W E)) := by
  obtain ⟨κ,kt,sub,fail,init⟩ := gh_exit_of_projection Z real ad dc th op er proj miss
  have ord := th.1.mem kt
  refine ⟨κ,kt,sub,fail,init,?_⟩
  by_cases cover : GhMeasureCover Z w R κ
  · refine .inl ⟨?_,cover⟩
    rcases KP.ordinal_trichotomy_l K ord op with eq|kp|pk
    · subst p
      obtain ⟨_,_,_,pair,space,tree,test⟩ := proj
      exact (miss (gh_wilson_tree Z dc real ad th kt pair space cover er tree test)).elim
    · exact kp
    exact (KP.mem_irrefl_d K p (sub p pk)).elim
  obtain ⟨W,each,law⟩ := gh_levels_of_any_projection Z real ad dc th ord init fail op er proj cover
  exact .inr ⟨cover,W,each,law,gh_concrete_vote Z real ad dc th ord init fail each law⟩

#print axioms gh_any_projection_vote_with_base
#print axioms gh_projection_cover_or_vote
end UltimateL.Intro.RankMarker
