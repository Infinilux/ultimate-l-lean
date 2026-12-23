import UltimateL_WoodinGHPrefixTruth

/-! One measure-one set gives the correct answer on every member of a prescribed family of size less than the first failed length. -/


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

variable (slices : GhPrefixSlices (M := M) R κ W X U H f)

include Z ok wk union in
theorem gh_indices_for_tests (fn : Fn0_d l R g) :
    ∃ h, M.IsSetFunctionFromTo J h l κ ∧
      ∀ t i x, Rd_entry_d t i h → Rd_entry_d t x g → M.mem x A → Rd_entry_d i x W := by
  obtainₛ (point) h,hf,law := ⟪t ∈ l ↦ i ∈ κ |
    ∃ x, rd_entry0_sat_l(t,x,g) ∧
      ((x ∈ A ∧ i ∈ κ ∧ GhNewHit(W,i,x)) ∨ (x ∉ A ∧ GhEqual(i,w)))⟫ using J
  case value =>
    intro t tl
    obtain ⟨x,xr,tx⟩ := fn.2.1 t tl
    by_cases xa : M.mem x A
    · obtain ⟨i,ik,ix⟩ := gh_first_hit Z ok ((union x).mp xa).2
      refine ⟨i,ik,⟨x,tx,.inl ⟨xa,ik,ix⟩⟩,?_⟩
      rintro j ⟨y,ty,hit⟩
      obtain rfl := (fn0_function_l K fn).1.2 _ _ _ tx ty
      obtain ⟨_,jk,jx⟩ := hit.resolve_right (fun no => no.1 xa)
      exact gh_new_hit_unique Z ok ik jk ix jx
    refine ⟨w,wk,⟨x,tx,.inr ⟨xa,rfl⟩⟩,?_⟩
    rintro j ⟨y,ty,hit⟩
    obtain rfl := (fn0_function_l K fn).1.2 _ _ _ tx ty
    exact (hit.resolve_left (fun h => xa h.1)).2.symm
  refine ⟨h,hf,?_⟩
  intro t i x ti tx xa
  obtain ⟨_,y,ty,hit⟩ := (law t i).mp ti
  obtain rfl := (fn0_function_l K fn).1.2 _ _ _ tx ty
  exact (hit.resolve_right (fun h => h.1 xa)).2.2.1

include real ad dc th ok small bad union slices in
theorem gh_prefix_agreement (maxU : Maximal_d (ℳ := M) X U)
    (lk : M.mem l κ) (fn : Fn0_d l R g) :
    ∃ B, M.mem B U ∧ ∀ d, M.mem d B → ∀ Y, GhWordSlice (M := M) R H f d Y →
      M.MemberSubset Y A ∧ ∀ t x, Rd_entry_d t x g → (M.mem x Y ↔ M.mem x A) := by
  have wk := gh_exit_uncountable Z real ad dc th ok bad
  obtain ⟨h,hf,keep⟩ := gh_indices_for_tests Z ok wk union fn
  obtain ⟨i,ik,bd⟩ := gh_exit_short_bound Z real ad dc th ok small bad lk hf
  obtain ⟨B,bu,save⟩ := gh_prefix_retained Z ok slices ik
  refine ⟨B,bu,?_⟩
  intro d db Y sl
  have sub := gh_prefix_no_extra Z ok union slices (maxU.1.1 B bu d db) sl
  refine ⟨sub,fun t x tx => ⟨sub x,?_⟩⟩
  intro xa
  obtain ⟨tl,xr⟩ := fn.bound_l tx
  obtain ⟨j,_,tj⟩ := hf.2.2 t tl
  exact save d db Y sl x xr j (.inl (bd t j tj)) (keep t j x tj tx xa)

#print axioms gh_indices_for_tests
#print axioms gh_prefix_agreement
end UltimateL.Intro.RankMarker
