import YesMetaZFC.SetTheory.CumulativeRelativeComparison
import UltimateL_WoodinGHRichRank

/-! A proper change of answer in nested models at a fixed code
requires a new subset of a set at the old rank. The old domain
is exactly the intersection with the smaller model. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w B C U V α β x y q D E : M.Domain} (hw : M.IsOmega w)

def GhRichGrowth (B C U V : M.Domain) : Prop :=
  (∀ z, M.mem z U ↔ M.mem z V ∧ M.mem z B) ∧
    ∃ A, M.mem A U ∧ ∃ t, M.mem t C ∧ M.MemberSubset t A ∧
      M.mem t V ∧ ¬ M.mem t B ∧ ¬ M.mem t U

include Z in
theorem gh_rich_growth (tb : M.TransitiveSet B) (tc : M.TransitiveSet C)
    (bc : M.MemberSubset B C) (ub : M.mem U B) (vc : M.mem V C)
    (left : Vr_d B α U) (right : Vr_d C α V) (ne : U ≠ V) :
    GhRichGrowth (M:=M) B C U V := by
  have sub : M.MemberSubset U V := fun z zu =>
    gh_rich_rank_up Z tb tc ub vc left right zu (bc z (tb U ub z zu))
  refine ⟨fun z => ⟨fun a => ⟨sub z a,tb U ub z a⟩,
    fun h => gh_rich_rank_up Z tc tb vc ub right left h.1 h.2⟩,?_⟩
  apply Classical.byContradiction
  intro none
  apply ne
  apply vr_cross_l Z tb tc ub vc left right (fun z zu => bc z (tb U ub z zu))
  intro A au t tC ta
  apply Classical.byContradiction
  intro out
  exact none ⟨A,au,t,tC,ta,right.subset_mem_l tc vc (sub A au) tC ta,
    out,fun h => out (tb U ub t h)⟩

include hw in
theorem gh_rich_change (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (bc : M.MemberSubset B C)
    (first : GhCutFrame Z B w q x α U D) (second : GhCutFrame Z C w q y β V E)
    (ne : y ≠ x) : α = β ∧ GhRichGrowth (M:=M) B C U V := by
  have distinct : U ≠ V := by
    rintro rfl
    exact ne (gh_move_unique Z hw tb rb tc rc first second)
  obtain rfl := gh_move_height Z first second
  obtain ⟨_,_,_,_,_,_,_,_,ub,_,_,_,_,_,left,_⟩ := first
  obtain ⟨_,_,_,_,_,_,_,_,vc,_,_,_,_,_,right,_⟩ := second
  exact ⟨rfl,gh_rich_growth Z tb tc bc ub vc left right distinct⟩

#print axioms gh_rich_growth
#print axioms gh_rich_change
end UltimateL.Intro.RankMarker
