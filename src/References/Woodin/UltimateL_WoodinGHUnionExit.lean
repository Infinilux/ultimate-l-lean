import UltimateL_WoodinGHUnionSlots

/-! At the first length where a wellordered union leaves the pointclass, all columns can still be coded. -/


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

variable (support : ∀ i, M.mem i S ↔ M.mem i κ ∧ GhUsed (M := M) R W i)

variable (inj : M.IsSetInjectionFromTo J H κ S)

include real ad dc th ok small parts union miss in
set_option maxHeartbeats 2000000 in
theorem gh_exit_norm : GhLocalNorm Z w R θ κ := by
  obtainₛ S,s := ⟪i ∈ κ | GhUsed(R,W,i)⟫
  obtain ⟨H,fn⟩ := gh_enumerate_used Z ok small parts union miss s
  obtain ⟨ν,on',succ⟩ := KP.ordinal_successor_l K ok
  obtain ⟨F,ff,read⟩ := gh_slot_function Z ok s fn succ
  have le : M.MemberSubset κ ν := fun j jk => (succ j).mpr (.inl jk)
  refine gh_local_norm_of_fibers Z real ad dc th on' ff ok le small ?_ ?_
  · intro i ik
    obtain ⟨j,js,ij⟩ := fn.1.2.2 i ik
    have pc := gh_pc_first_cell Z real ad dc th ok small parts ((s j).mp js).1
    apply gh_pc_congr Z pc
    intro x xf
    have xr := (real.2 x).mpr (fn0_function_l K xf)
    refine ((gh_slot_iff Z fn ik ij).symm.trans ⟨fun a => (read x i).mpr ⟨xr,.inl a⟩,?_⟩)
    intro xi
    rcases ((read x i).mp xi).2 with h|⟨e,_⟩
    · exact h
    · exact (KP.mem_irrefl_d K κ (e ▸ ik)).elim
  · intro i it
    rcases (succ i).mp it with ik|eq
    · obtain ⟨j,js,ij⟩ := fn.1.2.2 i ik
      obtain ⟨_,x,xr,hit⟩ := (s j).mp js
      exact ⟨x,xr,(read x i).mpr ⟨xr,.inl ⟨ik,j,ij,hit⟩⟩⟩
    · obtain rfl := Z.1.eq_of_same_members _ _ eq
      obtain ⟨x,xr,no⟩ := gh_absent_real Z real ad dc th union miss
      refine ⟨x,xr,(read x _).mpr ⟨xr,.inr ⟨rfl,?_⟩⟩⟩
      intro j jk hit
      obtain ⟨u,us,ju⟩ := fn.1.2.2 j jk
      exact no ((union x).mpr ⟨xr,u,((s u).mp us).1,((gh_slot_iff Z fn jk ju).mp hit).1⟩)

include real ad dc th ok small parts union miss in
theorem gh_exit_chart (size : M.CardinalLessOrEqual J X κ) : GhPlainChart Z w R θ X := by
  have big := gh_union_infinite Z real ad dc th ok small parts union miss
  obtain ⟨_,a⟩ := big.2
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨i,ik,_⟩ := a.1.2.2 z zw
  exact gh_local_norm_chart Z real ad dc th ⟨i,ik⟩ size
    (gh_exit_norm Z real ad dc th ok small parts union miss)

#print axioms gh_exit_norm
#print axioms gh_exit_chart
end UltimateL.Intro.RankMarker
