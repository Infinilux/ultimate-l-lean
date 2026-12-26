import UltimateL_WoodinGHProjectionPoint

/-! A local tree criterion for the actual finite queries. The tree
may vary with the word, and its projection need only be a nonempty
subset of the acceptable answers. There is no bound on its ordinal
alphabet. No internal array of trees is required. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

def GhPointTree (w R a d : M.Domain) (accept : M.Domain → Prop) : Prop :=
  ∃ b η Q H T, KPair_d M b a d ∧ M.IsOrdinal η ∧ M.IsCartesianProduct J Q w η ∧
    Fseq_space_d J w Q H ∧ Ob_d b T ∧
    (∃ y, M.mem y R ∧ Tp_projection_d J w w Q H T y) ∧
    ∀ y, M.mem y R → Tp_projection_d J w w Q H T y → accept y

def GhSliceTrees (w U R G f : M.Domain) (qs : List GhRealQuery) : Prop :=
  ∀ {k} (p : Rt_form_m (k+1)), (⟨k,p⟩ : GhRealQuery) ∈ qs →
    ∀ v : Fin k → M.Domain, (∀ i, M.mem (v i) R) →
    ∀ A, M.mem A U →
      (∀ d Y, M.mem d A → GhWordSlice (M := M) R G f d Y →
        ∃ y, M.mem y R ∧ Rt_truth_d Y R p (Fin.cases y v)) →
      ∃ a, ∀ B, M.mem B U → M.MemberSubset B A →
        ∃ d Y, M.mem d B ∧ GhWordSlice (M := M) R G f d Y ∧
          GhPointTree Z w R a d (fun y => Rt_truth_d Y R p (Fin.cases y v))

include real in
theorem gh_point_tree_answer {d : M.Domain} {accept : M.Domain → Prop}
    (tree : GhPointTree Z w R a d accept) :
    ∃ y, M.mem y R ∧ accept y ∧ ∃ t, KPair_d M t a d ∧ Ob_d t y := by
  obtain ⟨b,η,Q,H,T,pair,ord,pr,space,ot,ne,good⟩ := tree
  obtain ⟨y,yr,hit,ob⟩ := gh_projection_point_ob Z real ord pr space ot ne
  exact ⟨y,yr,good y yr hit,b,pair,ob⟩

include real in
set_option maxHeartbeats 1700000 in
theorem gh_slice_choice_of_trees (u : Maximal_d (ℳ := M) X U)
    {qs} (trees : GhSliceTrees Z w U R G f qs) : GhSliceChoice Z U R G f qs := by
  rintro k p hp v vr ⟨A,au,hit⟩
  obtain ⟨W,read⟩ := gh_slice_relation Z A R G f p v
  obtain ⟨a,meets⟩ := trees p hp v vr A au hit
  have choice : GhPartialSelector Z U A R W := by
    apply Classical.byContradiction
    intro fail
    obtain ⟨B,bu,ba,none⟩ := gh_escape_local Z u au fail a
    obtain ⟨d,Y,db,sl,tree⟩ := meets B bu ba
    obtain ⟨y,yr,yes,t,pair,ob⟩ := gh_point_tree_answer Z real tree
    apply none d db
    refine ⟨y,yr,(read d y).mpr ⟨ba d db,yr,?_⟩,t,pair,ob⟩
    intro T st
    obtain rfl := gh_word_slice_unique Z sl st
    exact yes
  obtain ⟨B,h,bu,_,fn,sel⟩ := choice
  refine ⟨B,h,bu,fn,?_⟩
  intro d db
  obtain ⟨y,dy,yr,wit⟩ := sel d db
  exact ⟨y,dy,yr,((read d y).mp wit).2.2⟩

#print axioms gh_point_tree_answer
#print axioms gh_slice_choice_of_trees
end UltimateL.Intro.RankMarker
