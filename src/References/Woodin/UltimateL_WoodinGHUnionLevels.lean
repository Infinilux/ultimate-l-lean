import UltimateL_WoodinGHCutCoding

/-! Internal ordinal unions of sets of reals. No family of witnesses to presentation is assumed. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {w R θ P I F E D G U L A B p q d κ x y z f g a b s t n i j N : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    {h k : M.Domain → Prop} {l r : M.Domain → M.Domain}
    (index : Fseq_space_d J w w I)
variable {m v u c e o X H T V W : M.Domain} (np : Npair_d J w N)
    (zero : ∀ d, ¬ M.mem d z) (zw : M.mem z w)
variable {α β γ δ ε : M.Domain → M.Domain}
    (coord : GhCoordinates (M := M) w l r)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (r x))
    (top : GhPointclass Z w R θ (fun _ => True))

variable {η : M.Domain} (ord : M.IsOrdinal η) (rank : M.IsSetFunctionFromTo J F R η)

variable {C S Y ρ σ ν τ δ₁ ξ h₀ : M.Domain}
    (ok : M.IsOrdinal κ)
    (below : M.MemberSubset κ η)

set_predicate GhIndexCell / ghIndexCell_m (R W i A) in M :=
  ⟪∀ x, x ∈ A ↔ x ∈ R ∧ rd_entry0_sat_l(i,x,W)⟫

set_predicate GhIndexUnion / ghIndexUnion_m (R W κ A) in M :=
  ⟪∀ x, x ∈ A ↔ x ∈ R ∧ ∃ i ∈ κ, rd_entry0_sat_l(i,x,W)⟫

set_option maxHeartbeats 2000000 in
set_predicate GhUnionClosed / ghUnionClosed_m (w R θ κ) in M using Z :=
  ⟪∀ W, (∀ i ∈ κ, ∀ A, GhIndexCell(R,W,i,A) → GhPresented(w,R,θ,A)) →
    ∀ A, GhIndexUnion(R,W,κ,A) → GhPresented(w,R,θ,A)⟫

include Z in
theorem gh_index_cell (R W i : M.Domain) :
    ∃ A, GhIndexCell (M := M) R W i A := by
  obtainₛ A,h := ⟪x ∈ R | rd_entry0_sat_l(i,x,W)⟫
  exact ⟨A,h⟩

include Z in
theorem gh_index_union (R W κ : M.Domain) :
    ∃ A, GhIndexUnion (M := M) R W κ A := by
  obtainₛ A,h := ⟪x ∈ R | ∃ i ∈ κ, rd_entry0_sat_l(i,x,W)⟫
  exact ⟨A,h⟩

include real in
theorem gh_index_member (h : GhIndexCell (M := M) R W i A)
    (pc : GhPointclass Z w R θ (fun x => Rd_entry_d i x W)) :
    GhPresented Z w R θ A :=
  gh_presented_of_pc Z real (fun x m => ((h x).mp m).1)
    (gh_pc_congr Z pc fun x xf => ((h x).trans (and_iff_right
      ((real.2 x).mpr (fn0_function_l K xf)))).symm)

include real in
theorem gh_pc_union (closed : GhUnionClosed Z w R θ κ)
    (each : ∀ i, M.mem i κ → GhPointclass Z w R θ (fun x => Rd_entry_d i x W)) :
    GhPointclass Z w R θ (fun x => ∃ i, M.mem i κ ∧ Rd_entry_d i x W) := by
  obtain ⟨A,h⟩ := gh_index_union Z R W κ
  exact ⟨A,closed W (fun i ik _ a => gh_index_member Z real a (each i ik)) A h,
    fun x xf => (h x).trans (and_iff_right ((real.2 x).mpr (fn0_function_l K xf)))⟩

include real ad dc th in
theorem gh_pc_union_through (closed : GhUnionClosed Z w R θ i)
    (each : ∀ j, M.mem j i ∨ j = i → GhPointclass Z w R θ (fun x => Rd_entry_d j x W)) :
    GhPointclass Z w R θ (fun x => ∃ j, (M.mem j i ∨ j = i) ∧ Rd_entry_d j x W) := by
  have init := gh_pc_union Z real closed (W := W) fun j ji => each j (.inl ji)
  apply gh_pc_congr Z (gh_pc_or Z real ad dc th init (each i (.inr rfl)))
  intro x _
  exact ⟨fun h => h.elim (fun ⟨j,ji,r⟩ => ⟨j,.inl ji,r⟩) (fun r => ⟨i,.inr rfl,r⟩),
    fun ⟨j,ji,r⟩ => ji.elim (fun u => .inl ⟨j,u,r⟩) (fun e => .inr (e ▸ r))⟩

#print axioms gh_index_cell
#print axioms gh_index_union
#print axioms gh_index_member
#print axioms gh_pc_union
#print axioms gh_pc_union_through
end UltimateL.Intro.RankMarker
