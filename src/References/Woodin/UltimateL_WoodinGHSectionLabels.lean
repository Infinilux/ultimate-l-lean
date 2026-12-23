import UltimateL_WoodinGHLevelBoundaryDerivation

/-! A local certificate permits many ordinal labels on a node. Amalgamating all lower certificates proves the recursion law without choosing a certificate for each successor. -/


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

set_predicate GhFitsReal / ghFitsReal_m (w Q s x) in M :=
  ⟪∃ n ∈ w, Fn0_d(n,Q,s) ∧ Mh_match_d(n,w,Q,x,s)⟫

set_predicate GhGrows / ghGrows_m (w Q x s t) in M :=
  ⟪s ⊆ t ∧ ¬ GhEqual(s,t) ∧ GhFitsReal(w,Q,t,x)⟫

set_predicate GhLabelledNode / ghLabelledNode_m (w Q T x s i) in M :=
  ⟪∃ F, rd_entry0_sat_l(s,i,F) ∧ ∀ a b, rd_entry0_sat_l(a,b,F) →
    ∀ t ∈ T, GhGrows(w,Q,x,a,t) → ∃ j ∈ b, rd_entry0_sat_l(t,j,F)⟫

theorem gh_labelled_lower (label : GhLabelledNode (M := M) w Q T x s i) (tt : M.mem t T)
    (grow : GhGrows (M := M) w Q x s t) : ∃ j, M.mem j i ∧ GhLabelledNode (M := M) w Q T x t j := by
  obtain ⟨F,si,rule⟩ := label
  obtain ⟨j,ji,tj⟩ := rule s i si t tt grow
  exact ⟨j,ji,F,tj,rule⟩

include Z in
set_option maxHeartbeats 1700000 in
theorem gh_labelled_iff (st : M.mem s T) (oi : M.IsOrdinal i) :
    GhLabelledNode (M := M) w Q T x s i ↔
      ∀ t, M.mem t T → GhGrows (M := M) w Q x s t → ∃ j, M.mem j i ∧ GhLabelledNode (M := M) w Q T x t j := by
  refine ⟨fun h _ => gh_labelled_lower h,?_⟩
  intro next
  obtain ⟨k,_,succ⟩ := KP.ordinal_successor_l K oi
  obtainₛ V,un := ⟪T ∪ k⟫
  obtainₛ F,_rel,law := ⟪a,b ∈ V | (GhEqual(a,s) ∧ GhEqual(b,i)) ∨
    (b ∈ i ∧ GhLabelledNode(w,Q,T,x,a,b))⟫ using J
  refine ⟨F,(law s i).mpr ⟨(un _).mpr (.inl st),(un _).mpr
    (.inr succ.predecessor_mem),.inl ⟨rfl,rfl⟩⟩,?_⟩
  intro a b ab t tt grow
  have push j (ji : M.mem j i) (hit : GhLabelledNode (M := M) w Q T x t j) :
      Rd_entry_d t j F := (law _ _).mpr ⟨(un _).mpr (.inl tt),
        (un _).mpr (.inr ((succ j).mpr (.inl ji))),.inr ⟨ji,hit⟩⟩
  rcases ((law a b).mp ab).2.2 with ⟨rfl,rfl⟩|⟨bi,yes⟩
  · obtain ⟨j,ji,h⟩ := next t tt grow
    exact ⟨j,ji,push j ji h⟩
  obtain ⟨j,jb,h⟩ := gh_labelled_lower yes tt grow
  exact ⟨j,jb,push j (oi.transitive b bi j jb) h⟩

#print axioms gh_labelled_lower
#print axioms gh_labelled_iff
end UltimateL.Intro.RankMarker
