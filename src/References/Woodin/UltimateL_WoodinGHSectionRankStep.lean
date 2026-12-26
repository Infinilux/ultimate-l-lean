import UltimateL_WoodinGHSectionIntersection

/-! Separate the two operations in a rank step, taking the union over smaller labels and intersecting conditions over the nodes. -/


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

set_predicate GhEarlierLabel / ghEarlierLabel_m (w Q T x t i) in M :=
  ⟪∃ j ∈ i, GhLabelledNode(w,Q,T,x,t,j)⟫

set_predicate GhLabelStage / ghLabelStage_m (w R θ Q T i) in M using Z :=
  ⟪∀ t ∈ T, ∃ E, GhPresented(w,R,θ,E) ∧
    ∀ x ∈ R, x ∈ E ↔ GhLabelledNode(w,Q,T,x,t,i)⟫

include real in
set_option maxHeartbeats 1800000 in
theorem gh_pc_earlier_label (close : GhUnionClosed Z w R θ i)
    (prior : ∀ j, M.mem j i → GhLabelStage Z w R θ Q T j) (tt : M.mem t T) :
    GhPointclass Z w R θ (fun x => GhEarlierLabel (M := M) w Q T x t i) := by
  obtainₛ V,un := ⟪i ∪ R⟫
  obtainₛ W,_rel,read := ⟪j,x ∈ V | GhLabelledNode(w,Q,T,x,t,j)⟫ using J
  have eq j (ji : M.mem j i) x (xr : M.mem x R) :
      Rd_entry_d j x W ↔ GhLabelledNode (M := M) w Q T x t j :=
    (read _ _).trans ((and_iff_right ((un _).mpr (.inl ji))).trans
      (and_iff_right ((un _).mpr (.inr xr))))
  have levels j (ji : M.mem j i) : GhPointclass Z w R θ (fun x => Rd_entry_d j x W) := by
    obtain ⟨E,h,law⟩ := prior j ji t tt
    refine ⟨E,h,fun x xf => ?_⟩
    have xr := (real.2 _).mpr (fn0_function_l K xf)
    exact (law x xr).trans (eq j ji x xr).symm
  apply gh_pc_congr Z (gh_pc_union Z real close levels)
  intro x xf
  have xr := (real.2 _).mpr (fn0_function_l K xf)
  exact ⟨fun ⟨j,ji,h⟩ => ⟨j,ji,(eq j ji x xr).mp h⟩,
    fun ⟨j,ji,h⟩ => ⟨j,ji,(eq j ji x xr).mpr h⟩⟩

include real ad dc th size in
set_option maxHeartbeats 2200000 in
theorem gh_label_stage_step (wide : GhUnionClosed Z w R θ ν)
    (oi : M.IsOrdinal i) (close : GhUnionClosed Z w R θ i)
    (prior : ∀ j, M.mem j i → GhLabelStage Z w R θ Q T j) : GhLabelStage Z w R θ Q T i := by
  intro s st
  obtainₛ V,un := ⟪T ∪ R⟫
  obtainₛ W,_rel,read := ⟪t,x ∈ V | GhGrows(w,Q,x,s,t) → GhEarlierLabel(w,Q,T,x,t,i)⟫ using J
  let test t x := GhGrows (M := M) w Q x s t → GhEarlierLabel (M := M) w Q T x t i
  have eq t (tt : M.mem t T) x (xr : M.mem x R) : Rd_entry_d t x W ↔ test t x :=
    (read _ _).trans ((and_iff_right ((un _).mpr (.inl tt))).trans
      (and_iff_right ((un _).mpr (.inr xr))))
  have each t (tt : M.mem t T) : GhPointclass Z w R θ (test t) :=
    gh_pc_imp Z real ad dc th (gh_pc_grows Z real ad dc th)
      (gh_pc_earlier_label Z real close prior tt)
  obtain ⟨E,h,law⟩ := gh_pc_node_intersection Z real ad dc th size wide eq each
  exact ⟨E,h,fun x xr =>
    (law x (fn0_of_function_l K ((real.2 x).mp xr))).trans (gh_labelled_iff Z st oi).symm⟩

#print axioms gh_pc_earlier_label
#print axioms gh_label_stage_step
end UltimateL.Intro.RankMarker
