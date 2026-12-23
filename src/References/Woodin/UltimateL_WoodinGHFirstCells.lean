import UltimateL_WoodinGHUnionNorm

/-! Remove earlier hits from each layer of an indexed union. -/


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

variable (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (cells : ∀ i, M.mem i κ → GhPointclass Z w R θ (fun x => Rd_entry_d x i F))

variable (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M := M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M := M) R W κ A) (miss : ¬ GhPresented Z w R θ A)

set_predicate GhNewHit / ghNewHit_m (W i x) in M :=
  ⟪rd_entry0_sat_l(i,x,W) ∧ ∀ j ∈ i, ¬ rd_entry0_sat_l(j,x,W)⟫

set_predicate GhUsed / ghUsed_m (R W i) in M :=
  ⟪∃ x ∈ R, GhNewHit(W,i,x)⟫

include Z ok in
theorem gh_new_hit_unique (ik : M.mem i κ) (jk : M.mem j κ)
    (a : GhNewHit (M := M) W i x) (b : GhNewHit (M := M) W j x) : i = j := by
  rcases KP.ordinal_trichotomy_l K (ok.mem ik) (ok.mem jk) with h|ij|ji
  · exact h
  · exact (b.2 i ij a.1).elim
  exact (a.2 j ji b.1).elim

include Z ok in
theorem gh_first_hit (hit : ∃ i, M.mem i κ ∧ Rd_entry_d i x W) :
    ∃ i, M.mem i κ ∧ GhNewHit (M := M) W i x := by
  obtainₛ D,d := ⟪i ∈ κ | rd_entry0_sat_l(i,x,W)⟫
  obtain ⟨j,jk,jx⟩ := hit
  obtain ⟨i,it,least⟩ := KP.mem_minimal_exists_d K ⟨j,(d j).mpr ⟨jk,jx⟩⟩
  obtain ⟨ik,ix⟩ := (d i).mp it
  exact ⟨i,ik,ix,fun h hi hx => least h ((d h).mpr ⟨ok.transitive i ik h hi,hx⟩) hi⟩

include real parts in
theorem gh_pc_index_level (ik : M.mem i κ) :
    GhPointclass Z w R θ (fun x => Rd_entry_d i x W) := by
  obtain ⟨E,h⟩ := gh_index_cell Z R W i
  exact ⟨E,parts i ik E h,fun x xf =>
    (h x).trans (and_iff_right ((real.2 x).mpr (fn0_function_l K xf)))⟩

include real ad dc th ok small parts in
theorem gh_pc_first_cell (ik : M.mem i κ) :
    GhPointclass Z w R θ (fun x => GhNewHit (M := M) W i x) := by
  have init := gh_pc_union Z real (small i ik) (W := W)
    fun j ji => gh_pc_index_level Z real parts (ok.transitive i ik j ji)
  apply gh_pc_congr Z (gh_pc_and Z real ad dc th
    (gh_pc_index_level Z real parts ik) (gh_pc_not Z real ad dc th init))
  intro x _
  exact and_congr_right fun _ =>
    ⟨fun no j ji jx => no ⟨j,ji,jx⟩,fun h ⟨j,ji,jx⟩ => h j ji jx⟩

#print axioms gh_new_hit_unique
#print axioms gh_first_hit
#print axioms gh_pc_index_level
#print axioms gh_pc_first_cell
end UltimateL.Intro.RankMarker
