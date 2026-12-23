import UltimateL_WoodinGHUnionSize

/-! Reindex the nonempty first-hit fibers. A final value handles the unused reals. -/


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

set_predicate GhSlotAt / ghSlotAt_m (W H κ i x) in M :=
  ⟪i ∈ κ ∧ ∃ j, rd_entry0_sat_l(i,j,H) ∧ GhNewHit(W,j,x)⟫

set_predicate GhSlotRank / ghSlotRank_m (W H κ i x) in M :=
  ⟪GhSlotAt(W,H,κ,i,x) ∨ (GhEqual(i,κ) ∧ ∀ j ∈ κ, ¬ GhSlotAt(W,H,κ,j,x))⟫

include inj in
theorem gh_slot_iff (ik : M.mem i κ) (ij : Rd_entry_d i j H) :
    GhSlotAt (M := M) W H κ i x ↔ GhNewHit (M := M) W j x := by
  refine ⟨?_,fun hit => ⟨ik,j,ij,hit⟩⟩
  rintro ⟨_,k,k',hit⟩
  obtain rfl := inj.1.1.2 _ _ _ ij k'
  exact hit

include ok support inj in
theorem gh_slot_unique (a : GhSlotRank (M := M) W H κ i x)
    (b : GhSlotRank (M := M) W H κ j x) : i = j := by
  rcases a with a|⟨l,n⟩ <;> rcases b with b|⟨r,m⟩
  · obtain ⟨s,ss,is'⟩ := inj.1.2.2 i a.1
    obtain ⟨t,ts,jt⟩ := inj.1.2.2 j b.1
    have eq := gh_new_hit_unique Z ok ((support s).mp ss).1 ((support t).mp ts).1
      ((gh_slot_iff Z inj a.1 is').mp a) ((gh_slot_iff Z inj b.1 jt).mp b)
    obtain rfl := eq
    exact inj.2 _ _ _ is' jt
  · exact (m i a.1 a).elim
  · exact (n j b.1 b).elim
  · exact l.trans r.symm

include ok support inj in
set_option maxHeartbeats 1500000 in
theorem gh_slot_function {ν : M.Domain} (suc : M.SuccessorOf ν κ) :
    ∃ F, M.IsSetFunctionFromTo J F R ν ∧ ∀ x i, Rd_entry_d x i F ↔
      M.mem x R ∧ GhSlotRank (M := M) W H κ i x := by
  obtainₛ (point) F,fn,read := ⟪x ∈ R ↦ i ∈ ν | GhSlotRank(W,H,κ,i,x)⟫ using J
  case value =>
    intro x _
    by_cases h : ∃ i, GhSlotAt (M := M) W H κ i x
    · obtain ⟨i,m⟩ := h
      exact ⟨i,(suc i).mpr (.inl m.1),.inl m,fun _ => gh_slot_unique Z ok support inj (.inl m)⟩
    have last : GhSlotRank (M := M) W H κ κ x :=
      .inr ⟨rfl,fun j _ hit => h ⟨j,hit⟩⟩
    exact ⟨κ,suc.predecessor_mem,last,fun _ => gh_slot_unique Z ok support inj last⟩
  exact ⟨F,fn,read⟩

#print axioms gh_slot_iff
#print axioms gh_slot_unique
#print axioms gh_slot_function
end UltimateL.Intro.RankMarker
