import UltimateL_WoodinGHSectionCeiling

/-! A failed ordinary projection forces a first failed wellordered union at or below its alphabet, even if the original alphabet is above Theta. -/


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
variable {α β γ q p e : M.Domain}
    (hw : M.IsOmega w)
    (size : M.CardinalLessOrEqual J T ν) (ord : M.IsOrdinal ν)
    (all : ∀ δ, M.IsOrdinal δ → GhUnionClosed Z w R θ δ)
variable (op : M.IsOrdinal P) (er : M.MemberSubset E R)
    (proj : GhOrdinaryProjection Z w P E) (miss : ¬ GhPresented Z w R θ E)

include real ad dc th all op er proj in
theorem gh_projection_of_all_unions : GhPresented Z w R θ E := by
  obtain ⟨_,_,_,pr,sp,tr,test⟩ := proj
  obtain ⟨ν,inf,pv⟩ := gh_large_alphabet Z real.1 op
  obtain ⟨α,succ,_⟩ := ZF.cardinalSuccessor_existsUnique Z J inf.1.1
  have bound := gh_tree_size Z sp tr real.1 pr inf pv
  exact gh_tree_of_closed_ranks Z real ad dc th sp tr bound inf.1.1 succ
    (fun i ia => all i (succ.1.1.mem ia)) (all α succ.1.1) er test

include real ad dc th op er proj miss in
theorem gh_exit_of_projection :
    ∃ κ, M.mem κ θ ∧ M.MemberSubset κ P ∧ ¬ GhUnionClosed Z w R θ κ ∧
      ∀ i, M.mem i κ → GhUnionClosed Z w R θ i := by
  have failure : ∃ Λ, M.IsOrdinal Λ ∧ ¬ GhUnionClosed Z w R θ Λ := by
    apply Classical.byContradiction
    intro no
    exact miss (gh_projection_of_all_unions Z real ad dc th (fun δ od' =>
      Classical.byContradiction fun bad => no ⟨δ,od',bad⟩) op er proj)
  obtain ⟨Λ,ol,fail⟩ := failure
  obtain ⟨κ,ok,_,bad,small⟩ := gh_first_union Z ol fail
  refine ⟨κ,(gh_exit_package Z real ad dc th ok small bad).2.1,?_,bad,small⟩
  rcases KP.ordinal_trichotomy_l K ok op with eq|kp|pk
  · exact fun _ h => eq ▸ h
  · exact op.transitive.memberSubset kp
  exact (miss ((gh_exit_short_cover Z real ad dc th ok small bad pk).2 E er proj)).elim

include real ad dc th op er proj in
theorem gh_projection_of_union_prefix
    (upto : ∀ δ, M.IsOrdinal δ → M.MemberSubset δ P → GhUnionClosed Z w R θ δ) :
    GhPresented Z w R θ E := by
  apply Classical.byContradiction
  intro no
  obtain ⟨κ,kt,kp,bad,_⟩ := gh_exit_of_projection Z real ad dc th op er proj no
  exact bad (upto κ (th.1.mem kt) kp)

include real ad dc th op er proj miss in
theorem gh_levels_of_first_tree_length
    (prior : ∀ i, M.mem i P → GhUnionClosed Z w R θ i) :
    ¬ GhUnionClosed Z w R θ P ∧ GhLevelUnion Z w R θ P E := by
  obtain ⟨κ,kt,kp,bad,_⟩ := gh_exit_of_projection Z real ad dc th op er proj miss
  have eq : κ = P := by
    rcases KP.ordinal_trichotomy_l K (th.1.mem kt) op with eq|lt|gt
    · exact eq
    · exact (bad (prior κ lt)).elim
    exact (KP.mem_irrefl_d K _ (kp P gt)).elim
  subst κ
  exact ⟨bad,gh_level_union_of_projection Z real ad dc th op prior bad er proj⟩

#print axioms gh_projection_of_all_unions
#print axioms gh_exit_of_projection
#print axioms gh_projection_of_union_prefix
#print axioms gh_levels_of_first_tree_length
end UltimateL.Intro.RankMarker
