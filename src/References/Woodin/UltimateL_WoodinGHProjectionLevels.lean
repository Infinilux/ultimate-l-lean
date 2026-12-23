import UltimateL_WoodinGHBranchBound
import UltimateL_WoodinGHMartinVoteDerivation
import UltimateL_WoodinGHPrefixBase

/-! At the first failed union length, every projection on that alphabet is the increasing union of its presented restrictions. -/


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
variable {δ ν ρ : M.Domain}
    (pair : M.IsCartesianProduct J Q w κ)
    (space : Fseq_space_d J w Q H)
    (tree : Tree_d (M := M) H T)
    (pk : M.mem P κ)

set_predicate GhLevelUnion / ghLevelUnion_m (w R θ κ E) in M using Z :=
  ⟪∃ W, (∀ i ∈ κ, ∀ A, GhIndexCell(R,W,i,A) → GhPresented(w,R,θ,A)) ∧ GhIndexUnion(R,W,κ,E)⟫

include real ad dc th ok small bad pair space tree in
set_option maxHeartbeats 2400000 in
theorem gh_projection_levels (er : M.MemberSubset E R)
    (test : ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q H T x ↔ M.mem x E)) :
    ∃ W, (∀ i, M.mem i κ → ∀ A, GhIndexCell (M := M) R W i A → GhPresented Z w R θ A) ∧
      GhIndexUnion (M := M) R W κ E ∧
      (∀ i, M.mem i κ → ∀ x, M.mem x R → (Rd_entry_d i x W ↔ GhBoundedProjection Z w H T i x)) ∧
      ∀ i j, M.mem j κ → M.mem i j → ∀ x, M.mem x R → Rd_entry_d i x W → Rd_entry_d j x W := by
  obtainₛ V,un := ⟪κ ∪ R⟫
  obtainₛ W,_rel,read := ⟪i,x ∈ V | GhBoundedProjection(w,H,T,i,x)⟫ using J
  have eq i (ik : M.mem i κ) x (xr : M.mem x R) :
      Rd_entry_d i x W ↔ GhBoundedProjection Z w H T i x :=
    (read i x).trans ((and_iff_right ((un _).mpr (.inl ik))).trans
      (and_iff_right ((un _).mpr (.inr xr))))
  refine ⟨W,?_,?_,eq,?_⟩
  · intro i ik A cell
    refine (gh_exit_short_cover Z real ad dc th ok small bad ik).2 A
      (fun x ax => ((cell x).mp ax).1) ?_
    apply gh_bounded_projection_tree Z real pair space tree (ok.transitive.memberSubset ik)
    exact fun x => (cell x).trans (and_congr_right (eq i ik x))
  · intro x
    constructor
    · intro xe
      have xr := er x xe
      obtain ⟨i,ik,h⟩ := (gh_projection_bounded_iff Z real ad dc th ok small bad pair).mp
        ((test x (fn0_of_function_l K ((real.2 x).mp xr))).mpr xe)
      exact ⟨xr,i,ik,(eq i ik x xr).mpr h⟩
    rintro ⟨xr,i,ik,ix⟩
    exact (test x (fn0_of_function_l K ((real.2 x).mp xr))).mp
      (gh_bounded_projection_up Z pair (ok.transitive.memberSubset ik) ((eq i ik x xr).mp ix))
  intro i j jk ij x xr ix
  obtain ⟨D,p⟩ := ZF.exists_cartesianProduct Z J w j
  exact (eq j jk x xr).mpr ⟨D,p,gh_bounded_projection_up Z p ((ok.mem jk).transitive.memberSubset ij)
    ((eq i (ok.transitive _ jk _ ij) x xr).mp ix)⟩

include real ad dc th ok small bad in
theorem gh_level_union_of_projection (er : M.MemberSubset E R)
    (proj : GhOrdinaryProjection Z w κ E) : GhLevelUnion Z w R θ κ E := by
  obtain ⟨_,_,_,pair,space,tree,test⟩ := proj
  obtain ⟨W,each,law,_⟩ := gh_projection_levels Z real ad dc th ok small bad pair space tree er test
  exact ⟨W,each,law⟩

include real ad dc th ok small bad in
theorem gh_projection_vote_with_base (er : M.MemberSubset E R)
    (proj : GhOrdinaryProjection Z w κ E) (base : GhPresented Z w R θ A) (ae : M.MemberSubset A E) :
    ∃ W D G X U f, GhIndexUnion (M := M) R W κ E ∧
      (∀ i, M.mem i κ → ∀ B, GhIndexCell (M := M) R W i B → GhPresented Z w R θ B) ∧
      GhPointwiseChart Z w R θ κ D G ∧ GhActualVote (M := M) w R κ G E X U f ∧
      Ed_nonprincipal_d (M := M) U ∧ GhPrefixSlices (M := M) R κ W X U G f ∧
      ∃ B, M.mem B U ∧ ∀ d, M.mem d B → ∀ Y, GhWordSlice (M := M) R G f d Y →
        M.MemberSubset A Y ∧ M.MemberSubset Y E := by
  obtain ⟨_,each,law⟩ := gh_level_union_of_projection Z real ad dc th ok small bad er proj
  exact gh_martin_vote_with_base Z real ad dc th ok small bad each law base ae

#print axioms gh_projection_levels
#print axioms gh_level_union_of_projection
#print axioms gh_projection_vote_with_base
end UltimateL.Intro.RankMarker
