import UltimateL_WoodinGHSectionRefusal

/-! Only the nodes need to be wellorderable. A surjective section rank then has a common strict bound in ZF, by least preimage numbers. -/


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

include ord size in
theorem gh_section_ceiling (succ : M.IsCardinalSuccessor J α ν)
    (sec : Mh_section_d w Q T x C) (rank : Cg_rank_d w Q C β f)
    (onto : M.IsSetSurjectiveOnto J f C β) : M.mem β α := by
  obtain ⟨g,gi⟩ := size
  obtain ⟨h,hi⟩ := ZF.exists_inclusionInjection Z J sec.1
  exact ZF.cardinal_succ_mem_l J Z succ rank.ordinal
    (ZF.ordinal_image_bound_l J Z ord (ZF.exists_compositionInjection Z J hi gi)
      (fn0_function_l K rank.function) onto)

include dc space tree hw size ord in
theorem gh_nonprojection_iff_bounded (succ : M.IsCardinalSuccessor J α ν)
    (xf : Fn0_d w w x) :
    ¬ Tp_projection_d J w w Q H T x ↔ GhSectionBounded (M := M) w Q T x α := by
  refine ⟨?_,gh_labelled_refusal Z space tree hw succ.1.1 xf⟩
  intro no
  obtain ⟨C,β,f,sec,rank,onto⟩ := gh_section_rank_onto Z dc space tree hw xf no
  exact gh_labels_of_rank sec rank (succ.1.1.transitive.memberSubset
    (gh_section_ceiling Z size ord succ sec rank onto))

include space tree hw in
theorem gh_tree_size (pr : M.IsCartesianProduct J Q w P)
    (inf : M.IsInfiniteCardinal J w ν) (pv : M.CardinalLessOrEqual J P ν) :
    M.CardinalLessOrEqual J T ν := by
  obtain ⟨g,gi⟩ := ZF.fseq_bound_l J Z hw inf (ZF.infinite_product_l J Z hw inf inf.2 pv pr) space
  obtain ⟨h,hi⟩ := ZF.exists_inclusionInjection Z J tree.1
  exact ZF.exists_compositionInjection Z J hi gi

include hw in
theorem gh_large_alphabet (op : M.IsOrdinal P) :
    ∃ ν, M.IsInfiniteCardinal J w ν ∧ M.CardinalLessOrEqual J P ν := by
  have ow := hw.isOrdinal K
  have bound : ∃ δ, M.IsOrdinal δ ∧ M.mem w δ ∧ M.mem P δ := by
    rcases KP.ordinal_trichotomy_l K ow op with eq|wp|pw
    · subst P
      obtain ⟨δ,o,s⟩ := KP.ordinal_successor_l K ow
      exact ⟨δ,o,s.predecessor_mem,s.predecessor_mem⟩
    · obtain ⟨δ,o,s⟩ := KP.ordinal_successor_l K op
      exact ⟨δ,o,(s w).mpr (.inl wp),s.predecessor_mem⟩
    obtain ⟨δ,o,s⟩ := KP.ordinal_successor_l K ow
    exact ⟨δ,o,s.predecessor_mem,(s P).mpr (.inl pw)⟩
  obtain ⟨δ,od',wd,pd⟩ := bound
  obtain ⟨ν,_,inf,pv,_⟩ := ZF.common_cardinal_l J Z od' wd pd wd
  exact ⟨ν,inf,pv⟩

include real ad dc th space tree size ord in
theorem gh_tree_of_closed_ranks (succ : M.IsCardinalSuccessor J α ν)
    (prior : ∀ i, M.mem i α → GhUnionClosed Z w R θ i) (last : GhUnionClosed Z w R θ α)
    (er : M.MemberSubset E R) (test : ∀ x, Fn0_d w w x → (Tp_projection_d J w w Q H T x ↔ M.mem x E)) :
    GhPresented Z w R θ E := by
  have stage := gh_pc_bounded_section Z (Q := Q) real ad dc th size (prior ν succ.2.1)
    succ.1.1 prior last
  apply gh_presented_of_pc Z real er
  apply gh_pc_congr Z (gh_pc_not Z real ad dc th stage)
  intro x xf
  have iff := gh_nonprojection_iff_bounded Z dc space tree real.1 size ord succ xf
  exact (not_congr iff.symm).trans (Iff.trans
    ⟨Classical.byContradiction,fun h n => n h⟩ (test x xf))

#print axioms gh_section_ceiling
#print axioms gh_nonprojection_iff_bounded
#print axioms gh_tree_size
#print axioms gh_large_alphabet
#print axioms gh_tree_of_closed_ranks
end UltimateL.Intro.RankMarker
