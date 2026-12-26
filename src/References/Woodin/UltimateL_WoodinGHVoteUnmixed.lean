import UltimateL_WoodinGHVoteMixedAnswers

/-! A selector-free criterion at a single quantifier. A failure
forces mixing for every sequence of tests, even after restricting
the words to avoid all answers definable from a given parameter. -/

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

variable (u : Maximal_d (ℳ := M) X U) (cc : FilterZF.Cc_d w X U)

/-- No uniform choice of a witness, tree, or presentation occurs
in this condition. H codes any countable sequence of real tests. -/
def GhUnmixedQuery (w X U R G f : M.Domain) : GhQueryCondition M :=
  fun p v => ¬ ∃ W A,
    (∀ d y, Rd_entry_d (M := M) d y W ↔ M.mem d X ∧ M.mem y R ∧
      ∀ Y, GhWordSlice (M := M) R G f d Y → Rt_truth_d Y R p (Fin.cases y v)) ∧
    M.mem A U ∧ (∀ d, M.mem d A → ∃ y, Rd_entry_d d y W) ∧
    ∀ a H C, M.mem C U → M.MemberSubset C A →
      ∃ L B, M.mem B U ∧ M.MemberSubset B C ∧
        (∀ d, M.mem d B → ¬ GhLocalAnswer (M := M) R W a d) ∧
        (∀ y, M.mem y L → ∃ d, M.mem d C ∧ Rd_entry_d d y W) ∧
        GhMixedAnswers (M := M) w R W H L B

include real dc u cc in
set_option maxHeartbeats 1800000 in
theorem gh_fixed_of_unmixed {k} (p : Rt_form_m (k+1)) (v : Fin k → M.Domain)
    (good : GhUnmixedQuery (M := M) w X U R G f p v) :
    GhFixedAnswer (M := M) U R G f p v := by
  rintro ⟨A,au,yes⟩
  apply Classical.byContradiction
  intro none
  obtain ⟨W,read⟩ := gh_slice_relation Z X R G f p v
  have rangeW d y (dy : Rd_entry_d d y W) := ((read d y).mp dy).2.1
  have total d (da : M.mem d A) : ∃ y, Rd_entry_d d y W := by
    obtain ⟨Y,sl⟩ := gh_word_slice Z R G f d
    obtain ⟨y,yr,pass⟩ := yes d Y da sl
    refine ⟨y,(read d y).mpr ⟨u.1.1 A au d da,yr,?_⟩⟩
    intro T st
    exact gh_word_slice_unique Z sl st ▸ pass
  have miss y (yr : M.mem y R) :
      ¬ ∃ C, M.mem C U ∧ ∀ d, M.mem d C → Rd_entry_d d y W := by
    rintro ⟨C,cu,hit⟩
    exact none ⟨y,yr,C,cu,fun d Y dh sl => ((read d y).mp (hit d dh)).2.2 Y sl⟩
  apply good
  refine ⟨W,A,read,au,total,?_⟩
  intro a H C cu ca
  have bad : ¬ GhPartialSelector Z U C R W := by
    rintro ⟨B,h,bu,_,fn,sel⟩
    apply none
    apply gh_slice_pick_of_selector Z real dc u cc p v
    refine ⟨B,h,bu,fn,?_⟩
    intro d db
    obtain ⟨y,dy,yr,hit⟩ := sel d db
    exact ⟨y,dy,yr,((read d y).mp hit).2.2⟩
  obtain ⟨D,du,dc',avoid⟩ := gh_escape_local Z u cu bad a
  obtain ⟨L,B,bu,bd,hit,mix⟩ := gh_mixed_answers Z u cc du rangeW
    (fun d dd => total d (ca d (dc' d dd))) miss H
  refine ⟨L,B,bu,fun d db => dc' d (bd d db),fun d db => avoid d (bd d db),?_,mix⟩
  intro y yl
  obtain ⟨d,dd,dy⟩ := hit y yl
  exact ⟨d,dc' d dd,dy⟩

#print axioms gh_fixed_of_unmixed
end UltimateL.Intro.RankMarker
