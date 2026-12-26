import UltimateL_WoodinGHUnionReindex
import UltimateL_WoodinGHGuardedFlip

/-! The first failure of union closure has infinite cardinal length, and omits at least one real. -/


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

include real ad dc th ok small parts union miss in
theorem gh_union_infinite : M.IsInfiniteCardinal J w κ := by
  refine ⟨gh_union_cardinal Z ok small parts union miss, ZF.exists_inclusionInjection Z J ?_⟩
  rcases KP.ordinal_trichotomy_l K (real.1.isOrdinal K) ok with eq|wk|kw
  · exact fun _ h => eq ▸ h
  · exact ok.transitive.memberSubset wk
  apply False.elim
  apply miss
  rcases Internal.omega_cases_l K real.1 kw with empty|⟨i,_,s⟩
  · apply gh_presented_empty Z real ad dc th
    intro x xa
    obtain ⟨_,j,jk,_⟩ := (union x).mp xa
    exact empty j jk
  have read j : M.mem j κ ↔ M.mem j i ∨ j = i := by
    refine (s j).trans (or_congr Iff.rfl ⟨Z.1.eq_of_same_members _ _,?_⟩)
    rintro rfl y
    exact Iff.rfl
  have pc := gh_pc_union_through Z real ad dc th (small i s.predecessor_mem)
    (W := W) fun j h => gh_pc_index_level Z real parts ((read j).mpr h)
  apply gh_presented_of_pc Z real (fun x xa => ((union x).mp xa).1)
  apply gh_pc_congr Z pc
  intro x xf
  refine Iff.trans ?_ ((union x).trans (and_iff_right
    ((real.2 x).mpr (fn0_function_l K xf)))).symm
  exact exists_congr fun j => and_congr (read j).symm Iff.rfl

include real ad dc th union miss in
theorem gh_absent_real : ∃ x, M.mem x R ∧ ¬ M.mem x A := by
  apply Classical.byContradiction
  intro none
  obtain ⟨z,h,_⟩ := real.1.1.1
  have top' := gh_pc_true Z real ad dc th (h := fun x => M.mem x z)
    ⟨z,gh_presented_empty Z real ad dc th h,fun _ _ => Iff.rfl⟩
  apply miss
  refine gh_presented_of_pc Z real (fun x xa => ((union x).mp xa).1) (gh_pc_congr Z top' ?_)
  intro x xf
  exact iff_of_true trivial (Classical.byContradiction fun a =>
    none ⟨x,(real.2 _).mpr (fn0_function_l K xf),a⟩)

#print axioms gh_union_infinite
#print axioms gh_absent_real
end UltimateL.Intro.RankMarker
