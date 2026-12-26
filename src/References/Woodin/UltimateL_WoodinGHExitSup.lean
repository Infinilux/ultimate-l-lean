import UltimateL_WoodinGHExitRegular
import UltimateL_WoodinGHKunenDerivation

/-! The least strict bound for the ranks of a countable set of reals, totalized on the whole domain of Martin's measure. -/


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

set_predicate GhBoundsRanks / ghBoundsRanks_m (F S b) in M :=
  ⟪∀ x ∈ S, ∀ i, rd_entry0_sat_l(x,i,F) → i ∈ b⟫

set_predicate GhRankBound / ghRankBound_m (κ F S b) in M :=
  ⟪b ∈ κ ∧ (GhBoundsRanks(F,S,b) ∨ ¬ ∃ k ∈ κ, GhBoundsRanks(F,S,k)) ∧
    ∀ j ∈ b, ¬ (GhBoundsRanks(F,S,j) ∨ ¬ ∃ k ∈ κ, GhBoundsRanks(F,S,k))⟫

include Z ok in
theorem gh_rank_bound_map (ne : ∃ i, M.mem i κ) (F D : M.Domain) :
    ∃ f, Fn0_d D κ f ∧ ∀ S b, Rd_entry_d S b f →
      (∃ j, M.mem j κ ∧ GhBoundsRanks (M := M) F S j) →
        GhBoundsRanks (M := M) F S b := by
  obtainₛ (point) f,fn,law := ⟪S ∈ D ↦ b ∈ κ | GhRankBound(κ,F,S,b)⟫ using J
  case value =>
    intro S _
    obtainₛ Y,p := ⟪b ∈ κ | GhBoundsRanks(F,S,b) ∨ ¬ ∃ j ∈ κ, GhBoundsRanks(F,S,j)⟫
    have ny : ∃ i, M.mem i Y := by
      by_cases h : ∃ i, M.mem i κ ∧ GhBoundsRanks (M := M) F S i
      · obtain ⟨i,ik,high⟩ := h
        exact ⟨i,(p i).mpr ⟨ik,.inl high⟩⟩
      obtain ⟨i,ik⟩ := ne
      exact ⟨i,(p i).mpr ⟨ik,.inr h⟩⟩
    obtain ⟨b,by',mn⟩ := KP.mem_minimal_exists_d K ny
    obtain ⟨bk,hit⟩ := (p b).mp by'
    have low i ib e := mn i ((p i).mpr ⟨ok.transitive b bk i ib,e⟩) ib
    refine ⟨b,bk,⟨bk,hit,low⟩,?_⟩
    rintro j ⟨jk,e,min⟩
    rcases ok.compare_eq_l Z.1 bk jk with h|bj|jb
    · exact h
    · exact (min b bj hit).elim
    exact (low j jb e).elim
  exact ⟨f,fn0_of_function_l K fn,fun S b sb good =>
    ((law S b).mp sb).2.2.1.resolve_right (fun h => h good)⟩

include real ad dc th ok small bad wk in
theorem gh_exit_bounds_ranks (rank : M.IsSetFunctionFromTo J F R κ)
    (sr : M.MemberSubset S R)
    (count : ∃ g, Fn0_d w S g ∧ M.IsSetSurjectiveOnto J g w S) :
    ∃ b, M.mem b κ ∧ GhBoundsRanks (M := M) F S b := by
  obtain ⟨g,gf,onto⟩ := count
  have gR : M.IsSetFunctionFromTo J g w R := by
    have h := fn0_function_l K gf
    refine ⟨h.1,h.2.1,?_⟩
    intro j jw
    obtain ⟨x,xs,jx⟩ := gf.2.1 j jw
    exact ⟨x,sr x xs,jx⟩
  obtainₛ h,hf,law := ⟪F ∘ g⟫ via gR, rank
  obtain ⟨b,bk,bound⟩ := gh_exit_short_bound Z real ad dc th ok small bad wk hf
  refine ⟨b,bk,?_⟩
  intro x xs i xi
  obtain ⟨j,jw,jx⟩ := onto x xs
  exact bound j i ((law _ _).mpr ⟨jw,x,jx,xi⟩)

#print axioms gh_rank_bound_map
#print axioms gh_exit_bounds_ranks
end UltimateL.Intro.RankMarker
