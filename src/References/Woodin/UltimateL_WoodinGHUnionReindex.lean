import UltimateL_WoodinGHFirstCells

/-! An enumeration of active indices also enumerates a cover of the same omitted set. -/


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

include small parts union miss in
set_option maxHeartbeats 1500000 in
theorem gh_no_short_indices (nk : M.mem ν κ) (fn : M.IsSetFunctionFromTo J H ν κ)
    (hit : ∀ i, M.mem i κ → GhUsed (M := M) R W i →
      ∃ j, M.mem j ν ∧ Rd_entry_d j i H) (ok' : M.IsOrdinal κ) : False := by
  obtainₛ V,un := ⟪ν ∪ R⟫
  obtainₛ T,_rel,read := ⟪j,x ∈ V | ∃ i ∈ κ, rd_entry0_sat_l(j,i,H) ∧ rd_entry0_sat_l(i,x,W)⟫ using J
  have law j (jn : M.mem j ν) x (xr : M.mem x R) :
      Rd_entry_d j x T ↔ ∃ i, M.mem i κ ∧ Rd_entry_d j i H ∧ Rd_entry_d i x W :=
    (read j x).trans ((and_iff_right ((un _).mpr (.inl jn))).trans
      (and_iff_right ((un _).mpr (.inr xr))))
  apply miss
  refine small ν nk T ?_ A ?_
  · intro j jn B h
    obtain ⟨i,ik,ji⟩ := fn.2.2 j jn
    refine parts i ik B (fun x => (h x).trans (and_congr_right fun xr =>
      (law j jn x xr).trans ⟨?_,fun ix => ⟨i,ik,ji,ix⟩⟩))
    rintro ⟨k,_,jk,kx⟩
    obtain rfl := fn.1.2 _ _ _ ji jk
    exact kx
  · intro x
    refine (union x).trans (and_congr_right fun xr => ⟨?_,?_⟩)
    · intro e
      obtain ⟨i,ik,first⟩ := gh_first_hit Z ok' e
      obtain ⟨j,jn,ji⟩ := hit i ik ⟨x,xr,first⟩
      exact ⟨j,jn,(law j jn x xr).mpr ⟨i,ik,ji,first.1⟩⟩
    · rintro ⟨j,jn,jx⟩
      obtain ⟨i,ik,_,ix⟩ := (law j jn x xr).mp jx
      exact ⟨i,ik,ix⟩

include ok small parts union miss in
theorem gh_union_cardinal : M.IsCardinal J κ := by
  refine ⟨ok,?_⟩
  rintro ν nk ⟨H,b⟩
  exact gh_no_short_indices Z small parts union miss nk b.1.1 (fun i ik _ => b.2 i ik) ok

include ok small parts union miss support in
theorem gh_enumerate_used : M.CardinalLessOrEqual J κ S := by
  have sub : M.MemberSubset S κ := fun i m => ((support i).mp m).1
  obtain ⟨ν,H,card,bij⟩ := ZF.bounded_cardinal_l J Z ok (ZF.exists_inclusionInjection Z J sub)
  have le : M.MemberSubset κ ν := by
    rcases KP.ordinal_trichotomy_l K ok card.1 with eq|kn|nk
    · exact fun _ h => eq ▸ h
    · exact card.1.transitive.memberSubset kn
    have fn : M.IsSetFunctionFromTo J H ν κ := by
      refine ⟨bij.1.1.1,bij.1.1.2.1,?_⟩
      intro i it
      obtain ⟨j,js,ij⟩ := bij.1.1.2.2 i it
      exact ⟨j,sub j js,ij⟩
    exact (gh_no_short_indices Z small parts union miss nk fn
      (fun i ik used => bij.2 i ((support i).mpr ⟨ik,used⟩)) ok).elim
  obtain ⟨_,f⟩ := ZF.exists_inclusionInjection Z J le
  exact ZF.exists_compositionInjection Z J f bij.1

#print axioms gh_no_short_indices
#print axioms gh_union_cardinal
#print axioms gh_enumerate_used
end UltimateL.Intro.RankMarker
