import UltimateL_WoodinGHSectionRankStep

/-! Ordinal induction inside the set-theoretic model on the separated set of failed stages. -/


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

set_predicate GhSectionBounded / ghSectionBounded_m (w Q T x α) in M :=
  ⟪∀ s ∈ T, GhFitsReal(w,Q,s,x) → GhEarlierLabel(w,Q,T,x,s,α)⟫

include real ad dc th size in
set_option maxHeartbeats 2100000 in
theorem gh_label_stages (wide : GhUnionClosed Z w R θ ν) (oa : M.IsOrdinal α)
    (prior : ∀ i, M.mem i α → GhUnionClosed Z w R θ i) :
    ∀ i, M.mem i α → GhLabelStage Z w R θ Q T i := by
  obtainₛ D,read := ⟪i ∈ α | ¬ GhLabelStage(w,R,θ,Q,T,i)⟫
  intro i ia
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,bd,first⟩ := KP.mem_minimal_exists_d K ⟨i,(read i).mpr ⟨ia,bad⟩⟩
  obtain ⟨ba,no⟩ := (read _).mp bd
  apply no
  apply gh_label_stage_step Z real ad dc th size wide (oa.mem ba) (prior b ba)
  intro j jb
  exact Classical.byContradiction fun miss =>
    first j ((read j).mpr ⟨oa.transitive b ba j jb,miss⟩) jb

include real ad dc th size in
set_option maxHeartbeats 2200000 in
theorem gh_pc_bounded_section (wide : GhUnionClosed Z w R θ ν) (oa : M.IsOrdinal α)
    (prior : ∀ i, M.mem i α → GhUnionClosed Z w R θ i) (last : GhUnionClosed Z w R θ α) :
    GhPointclass Z w R θ (fun x => GhSectionBounded (M := M) w Q T x α) := by
  have levels := gh_label_stages Z (Q := Q) real ad dc th size wide oa prior
  obtainₛ V,un := ⟪T ∪ R⟫
  obtainₛ W,_rel,read := ⟪t,x ∈ V | GhFitsReal(w,Q,t,x) → GhEarlierLabel(w,Q,T,x,t,α)⟫ using J
  let test t x := GhFitsReal (M := M) w Q t x → GhEarlierLabel (M := M) w Q T x t α
  have eq t (tt : M.mem t T) x (xr : M.mem x R) : Rd_entry_d t x W ↔ test t x :=
    (read _ _).trans ((and_iff_right ((un _).mpr (.inl tt))).trans
      (and_iff_right ((un _).mpr (.inr xr))))
  exact gh_pc_node_intersection Z real ad dc th size wide eq (fun _ tt =>
    gh_pc_imp Z real ad dc th (gh_pc_fits_real Z real ad dc th)
      (gh_pc_earlier_label Z real last levels tt))

#print axioms gh_label_stages
#print axioms gh_pc_bounded_section
end UltimateL.Intro.RankMarker
