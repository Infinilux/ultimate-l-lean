import UltimateL_WoodinGHPointPairs
import UltimateL_WoodinGHWadgeTable

/-! A universal closed relation for real codes of continuous maps. -/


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

variable (enum : GhSchedule (M := M) w L) (dw : M.mem d w)

set_predicate GhSlotBit / ghSlotBit_m (w N L H k) in M using Z, J :=
  ⟪∃ i ∈ w, ∃ j ∈ w, Np_d(N,i,j,k) ∧ ∃ s t, rd_entry0_sat_l(i,s,L) ∧
    rd_entry0_sat_l(j,t,L) ∧ rd_entry0_sat_l(s,t,H)⟫

set_predicate GhClosedRun / ghClosedRun_m (w N L z c x y) in M using Z, J :=
  ⟪∀ n s t, n ∈ w → Fn0_d(n,w,s) → s ⊆ x → Fn0_d(n,w,t) → t ⊆ y →
    ∀ i ∈ w, ∀ j ∈ w, ∀ k ∈ w, rd_entry0_sat_l(i,s,L) → rd_entry0_sat_l(j,t,L) →
      Np_d(N,i,j,k) → rd_entry0_sat_l(k,z,c)⟫

include real zero zw in
theorem gh_slot_code (N L H : M.Domain) : ∃ c, M.mem c R ∧ ∀ k, M.mem k w →
    (Rd_entry_d k z c ↔ GhSlotBit Z w N L H k) := by
  obtain ⟨d,suc,dw⟩ := real.1.1.2 z zw
  have ne : d ≠ z := fun e => zero z (e ▸ suc.predecessor_mem)
  obtainₛ (point) c,cf,read := ⟪k ∈ w ↦ i ∈ w |
    (GhSlotBit(w,N,L,H,k) ∧ GhEqual(i,z)) ∨ (¬ GhSlotBit(w,N,L,H,k) ∧ GhEqual(i,d))⟫ using J
  case value =>
    intro k _
    by_cases h : GhSlotBit Z w N L H k
    · exact ⟨z,zw,.inl ⟨h,rfl⟩,fun _ e => e.elim (fun p => p.2.symm) (fun p => (p.1 h).elim)⟩
    exact ⟨d,dw,.inr ⟨h,rfl⟩,fun _ e => e.elim (fun p => (h p.1).elim) (fun p => p.2.symm)⟩
  refine ⟨c,(real.2 c).mpr cf,fun k kw => (read k z).trans ?_⟩
  exact ⟨fun h => h.2.elim And.left (fun p => (ne p.2.symm).elim),fun h => ⟨kw,.inl ⟨h,rfl⟩⟩⟩

include real np zero zw enum in
theorem gh_code_closed_pair (H : M.Domain) :
    ∃ c, M.mem c R ∧ ∀ x y, GhClosedRun Z w N L z c x y ↔ GhClosedPair (M := M) w H x y := by
  obtain ⟨c,cr,code⟩ := gh_slot_code Z real zero zw N L H
  refine ⟨c,cr,fun x y => ⟨?_,?_⟩⟩
  · intro h n s t nw sf sx tf ty
    obtain ⟨i,iw,is'⟩ := enum.2.2.2 n s nw sf
    obtain ⟨j,jw,jt⟩ := enum.2.2.2 n t nw tf
    obtain ⟨k,kw,p⟩ := np_total_l J np iw jw
    obtain ⟨a,_,b,_,q,u,v,au,bv,uv⟩ :=
      (code k kw).mp (h n s t nw sf sx tf ty i iw j jw k kw is' jt p)
    obtain ⟨rfl,rfl⟩ := np_injective_l J np p q
    obtain rfl := enum.2.1 i s u is' au
    obtain rfl := enum.2.1 j t v jt bv
    exact uv
  · intro h n s t nw sf sx tf ty i iw j jw k kw u v p
    exact (code k kw).mpr ⟨i,iw,j,jw,p,s,t,u,v,h n s t nw sf sx tf ty⟩

#print axioms gh_slot_code
#print axioms gh_code_closed_pair
end UltimateL.Intro.RankMarker
