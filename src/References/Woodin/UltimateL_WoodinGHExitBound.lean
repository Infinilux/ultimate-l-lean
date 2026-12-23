import UltimateL_WoodinGHLocalCodingDerivation

/-! A short family of proper initial segments, each with its last term included, cannot exhaust the first length of a failed union. -/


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
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M := M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M := M) R W κ A)

include real ad dc th ok small parts in
theorem gh_pc_exit_segment (ik : M.mem i κ) :
    GhPointclass Z w R θ (fun x => ∃ j, (M.mem j i ∨ j = i) ∧ Rd_entry_d j x W) := by
  apply gh_pc_union_through Z real ad dc th (small i ik)
  intro j h
  exact gh_pc_index_level Z real parts (h.elim (fun a => ok.transitive i ik j a)
    (fun e => e.symm ▸ ik))

include real ad dc th ok small bad in
set_option maxHeartbeats 1600000 in
theorem gh_exit_short_bound (lk : M.mem l κ) (fn : M.IsSetFunctionFromTo J f l κ) :
    ∃ b, M.mem b κ ∧ ∀ j i, Rd_entry_d j i f → M.mem i b := by
  apply Classical.byContradiction
  intro no
  have cofinal i (ik : M.mem i κ) : ∃ j, M.mem j l ∧
      ∃ k, Rd_entry_d j k f ∧ (M.mem i k ∨ i = k) := by
    apply Classical.byContradiction
    intro miss
    refine no ⟨i,ik,?_⟩
    intro j k jk
    have jl := fn.input_mem_of_pairMember jk
    have kk := fn.output_mem_of_pairMember jk
    rcases KP.ordinal_trichotomy_l K (ok.mem ik) (ok.mem kk) with e|h|h
    · exact (miss ⟨j,jl,k,jk,.inr e⟩).elim
    · exact (miss ⟨j,jl,k,jk,.inl h⟩).elim
    exact h
  apply bad
  intro W each A law
  obtainₛ T,un := ⟪l ∪ R⟫
  obtainₛ G,_rel,read := ⟪j,x ∈ T | ∃ k, rd_entry0_sat_l(j,k,f) ∧
    ∃ i, (i ∈ k ∨ GhEqual(i,k)) ∧ rd_entry0_sat_l(i,x,W)⟫ using J
  apply small l lk G
  · intro j jl B col
    obtain ⟨k,kk,jk⟩ := fn.2.2 j jl
    refine gh_index_member Z real col (gh_pc_congr Z
      (gh_pc_exit_segment Z real ad dc th ok small each kk) ?_)
    intro x xf
    refine ⟨fun h => (read j x).mpr ⟨(un j).mpr (.inl jl),
      (un x).mpr (.inr ((real.2 x).mpr (fn0_function_l K xf))),k,jk,h⟩,?_⟩
    intro r
    obtain ⟨_,_,a,ja,h⟩ := (read j x).mp r
    obtain rfl := fn.1.2 _ _ _ jk ja
    exact h
  intro x
  refine (law x).trans (and_congr_right fun xr => ⟨?_,?_⟩)
  · rintro ⟨i,ik,ix⟩
    obtain ⟨j,jl,k,jk,cmp⟩ := cofinal i ik
    exact ⟨j,jl,(read _ _).mpr ⟨(un _).mpr (.inl jl),(un _).mpr (.inr xr),k,jk,i,cmp,ix⟩⟩
  rintro ⟨j,_,jx⟩
  obtain ⟨_,_,k,jk,i,cmp,ix⟩ := (read j x).mp jx
  have kk := fn.output_mem_of_pairMember jk
  exact ⟨i,cmp.elim (fun h => ok.transitive k kk i h) (fun e => e.symm ▸ kk),ix⟩

#print axioms gh_pc_exit_segment
#print axioms gh_exit_short_bound
end UltimateL.Intro.RankMarker
