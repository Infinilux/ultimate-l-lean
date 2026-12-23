import UltimateL_WoodinGHUnionLevels
import UltimateL_WoodinGHVoteChartedBoundary

/-! A presented subgraph can be put into every nonempty prefix of an
existing presented ordinal decomposition. No new choices of presentations
are made, and no edge outside the original union is introduced. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ κ W E B : M.Domain}

theorem gh_presented_union_insert_base
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

    (total : GhIndexUnion (M := M) R W κ E)
    (each : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M := M) R W i A →
      GhPresented Z w R θ A)
    (be : M.MemberSubset B E) (bp : GhPresented Z w R θ B) :
    ∃ W', GhIndexUnion (M := M) R W' κ E ∧
      (∀ i, M.mem i κ → ∀ A, GhIndexCell (M := M) R W' i A →
        GhPresented Z w R θ A) ∧
      ∀ j, M.MemberSubset j κ → (∃ i, M.mem i j) → ∀ A,
        GhIndexUnion (M := M) R W' j A → M.MemberSubset B A ∧ M.MemberSubset A E := by
  obtainₛ U,un := ⟪κ ∪ R⟫
  obtainₛ W',_rel,read := ⟪i,x ∈ U | i ∈ κ ∧ x ∈ R ∧
    (rd_entry0_sat_l(i,x,W) ∨ x ∈ B)⟫ using J
  have br (x) (xb : M.mem x B) : M.mem x R := ((total x).mp (be x xb)).1
  have hit i x (ik : M.mem i κ) (xr : M.mem x R) (h : Rd_entry_d i x W ∨ M.mem x B) :
      Rd_entry_d i x W' :=
    (read i x).mpr ⟨(un i).mpr (.inl ik),(un x).mpr (.inr xr),ik,xr,h⟩
  have back i x (r : Rd_entry_d i x W') : Rd_entry_d i x W ∨ M.mem x B :=
    ((read i x).mp r).2.2.2.2
  refine ⟨W',?_,?_,?_⟩
  · intro x
    apply (total x).trans
    constructor
    · rintro ⟨xr,i,ik,ix⟩
      exact ⟨xr,i,ik,hit i x ik xr (.inl ix)⟩
    · rintro ⟨xr,i,ik,ix⟩
      rcases back i x ix with old | base
      · exact ⟨xr,i,ik,old⟩
      · exact (total x).mp (be x base)
  · intro i ik A cell
    obtain ⟨A₀,c₀⟩ := gh_index_cell Z R W i
    have p₀ : GhPointclass Z w R θ (fun x => Rd_entry_d i x W) :=
      ⟨A₀,each i ik A₀ c₀,fun x xf =>
        (c₀ x).trans (and_iff_right ((real.2 x).mpr (fn0_function_l K xf)))⟩
    have b₀ : GhPointclass Z w R θ (fun x => M.mem x B) := ⟨B,bp,fun _ _ => Iff.rfl⟩
    apply gh_presented_of_pc Z real (fun x xa => ((cell x).mp xa).1)
    apply gh_pc_congr Z (gh_pc_or Z real ad dc th p₀ b₀)
    intro x xf
    have xr := (real.2 x).mpr (fn0_function_l K xf)
    exact ⟨fun a => (cell x).mpr ⟨xr,hit i x ik xr a⟩,
      fun xa => back i x ((cell x).mp xa).2⟩
  · intro j le ⟨i,ij⟩ A cut
    refine ⟨fun x xb => (cut x).mpr ⟨br x xb,i,ij,hit i x (le i ij) (br x xb) (.inr xb)⟩,?_⟩
    intro x xa
    obtain ⟨xr,i,ij,ix⟩ := (cut x).mp xa
    rcases back i x ix with old | base
    · exact (total x).mpr ⟨xr,i,le i ij,old⟩
    · exact be x base

#print axioms gh_presented_union_insert_base
end UltimateL.Intro.RankMarker
