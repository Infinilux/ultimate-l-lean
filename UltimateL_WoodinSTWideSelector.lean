import UltimateL_WoodinSTShortUniform

/-! Under nonattainment of the width supremum, the failed selector
would itself exhibit an attained Suslin width between the quotient
height and that supremum.  In particular the two cuts must differ
strictly. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ f g U ζ δ A S H F : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (un : GhSCSUniverse Z w R f g U)
    (height : GhUnionHeight (M:=M) U ζ) (card : M.IsCardinal J ζ)

include real idx ad dc th un height card in
theorem gh_st_wide_selector (miss : GhSTFailedRelation Z w R θ A)
    (row : ∀ t, M.mem t R → ∀ x b, GhSplit Z w t x b →
      (M.mem t A ↔ GhSTEnumRow (M:=M) H S w F x b)) :
    ∃ κ, GhSTWidth Z w R κ ∧ M.MemberSubset ζ κ ∧
      GhOrdinaryProjection Z w κ A ∧ ∀ i, M.mem i κ → ¬ GhOrdinaryProjection Z w i A := by
  obtain ⟨ar,_,_,_,_,op,tree,_⟩ := gh_two_suslin_of_presented Z real ad dc th miss.1
  obtain ⟨κ,_,kc,root,min⟩ := gh_st_least_width Z real th op tree
  refine ⟨κ,⟨kc.1,A,ar,root,min⟩,?_,root,min⟩
  rcases KP.ordinal_trichotomy_l K card.1 kc.1 with eq|lt|gt
  · exact eq ▸ fun _ => id
  · exact kc.1.transitive.memberSubset lt
  obtain ⟨G,fn,test,good⟩ := gh_st_short_uniform Z real idx ad dc th un height card gt root miss.2.1
  exfalso
  refine miss.2.2 ⟨G,fn,@test,?_⟩
  intro x b xb t tr tb
  obtain ⟨y,yr,yb,ya⟩ := good _ _ xb
  exact (row _ tr _ _ tb).mpr ((row _ yr _ _ yb).mp ya)

include real idx ad dc th un height card in
theorem gh_st_strict_height (sup : GhSTWidthSup Z w R θ δ) (no : ¬ GhSTWidth Z w R δ)
    (wide : GhSTUnionProduct Z w R U ζ) :
    M.mem ζ δ ∧ ∃ κ, M.MemberSubset ζ κ ∧ M.mem κ δ ∧ GhSTWidth Z w R κ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,m⟩ :=
    gh_st_uniform_obstruction Z real idx ad dc th un height card wide
  obtain ⟨A,bad,row⟩ := gh_st_failed_relation Z real m
  obtain ⟨κ,width,le,_,_⟩ := gh_st_wide_selector Z real idx ad dc th un height card bad row
  have kc := gh_st_width_cardinal Z real.1 width
  have kd : M.mem κ δ := by
    rcases KP.ordinal_trichotomy_l K kc.1 sup.card.1 with eq|lt|gt
    · exact (no (eq ▸ width)).elim
    · exact lt
    exact (KP.mem_irrefl_d K δ ((sup.sup δ).mpr ⟨κ,width,gt⟩)).elim
  exact ⟨KP.ordinal_mem_transitive_of_subset_l K card.1 kc.1 le sup.card.1.transitive kd,
    κ,le,kd,width⟩

#print axioms gh_st_wide_selector
#print axioms gh_st_strict_height
end UltimateL.Intro.RankMarker
