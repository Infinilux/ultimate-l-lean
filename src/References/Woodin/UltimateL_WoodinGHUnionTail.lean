import UltimateL_WoodinGHUnionLevels

/-! Every bounded comparison follows from the fibers and closure under shorter unions. -/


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

include real ad dc th ord rank ok below small cells in
theorem gh_pc_above_level (ik : M.mem i κ) :
    GhPointclass Z w R θ (fun x => ∃ j, M.mem j η ∧ Rd_entry_d x j F ∧ M.mem i j) := by
  obtainₛ V,un := ⟪κ ∪ R⟫
  obtainₛ W,_rel,read := ⟪j,x ∈ V | rd_entry0_sat_l(x,j,F)⟫ using J
  have jk j (h : M.mem j i ∨ j = i) : M.mem j κ :=
    h.elim (fun m => ok.transitive i ik j m) (fun e => e.symm ▸ ik)
  have eq j (h : M.mem j i ∨ j = i) x (xf : Fn0_d w w x) :
      Rd_entry_d j x W ↔ Rd_entry_d x j F :=
    (read j x).trans ((and_iff_right ((un _).mpr (.inl (jk j h)))).trans
      (and_iff_right ((un _).mpr (.inr ((real.2 _).mpr (fn0_function_l K xf))))))
  have low := gh_pc_union_through Z real ad dc th (small i ik) (W := W)
    fun j h => gh_pc_congr Z (cells j (jk j h)) (fun x xf => (eq j h x xf).symm)
  apply gh_pc_congr Z (gh_pc_not Z real ad dc th low)
  intro x xf
  obtain ⟨j,jt,xj⟩ := rank.2.2 x ((real.2 _).mpr (fn0_function_l K xf))
  constructor
  · intro no
    refine ⟨j,jt,xj,?_⟩
    rcases KP.ordinal_trichotomy_l K (ord.mem jt) (ord.mem (below i ik)) with e|ji|ij
    · exact (no ⟨j,.inr e,(eq j (.inr e) x xf).mpr xj⟩).elim
    · exact (no ⟨j,.inl ji,(eq j (.inl ji) x xf).mpr xj⟩).elim
    exact ij
  · rintro ⟨k,_,xk,ik'⟩ ⟨l,li,lx⟩
    obtain rfl := rank.1.2 _ _ _ xk ((eq l li x xf).mp lx)
    rcases li with ki|rfl
    · exact KP.mem_irrefl_d K i ((ok.mem ik).transitive _ ki i ik')
    exact KP.mem_irrefl_d K _ ik'

set_predicate GhCompareCell / ghCompareCell_m (w R η F j p) in M using Z :=
  ⟪∃ x ∈ R, ∃ y ∈ R, GhSplit(w,p,x,y) ∧ rd_entry0_sat_l(x,j,F) ∧
    ∃ k ∈ η, rd_entry0_sat_l(y,k,F) ∧ j ∈ k⟫

include real ad dc th coord spl ord rank ok below small cells in
theorem gh_pc_compare_cell (jk : M.mem j κ) :
    GhPointclass Z w R θ (fun p => GhCompareCell Z w R η F j p) := by
  have high := gh_pc_above_level Z real ad dc th ord rank ok below small cells jk
  apply gh_pc_congr Z (gh_pc_and Z real ad dc th
    (gh_pc_subst Z real ad dc th coord.1 (cells j jk)) (gh_pc_subst Z real ad dc th coord.2.1 high))
  intro p pf
  constructor
  · rintro ⟨xj,hi⟩
    exact ⟨_,(real.2 _).mpr (fn0_function_l K (coord.1.2.2 p pf)),
      _,(real.2 _).mpr (fn0_function_l K (coord.2.1.2.2 p pf)),spl p pf,xj,hi⟩
  · rintro ⟨x,_,y,_,h,rest⟩
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl p pf) h
    exact rest

#print axioms gh_pc_above_level
#print axioms gh_pc_compare_cell
end UltimateL.Intro.RankMarker
