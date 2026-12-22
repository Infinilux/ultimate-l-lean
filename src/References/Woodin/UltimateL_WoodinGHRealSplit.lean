import UltimateL_WoodinGHDegreeClass

/-! Definable pairing without fixing a real parameter. Only
surjectivity onto pairs and uniqueness of the readout are needed. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge

set_predicate GhDigits / ghDigits_m (ω L H) in M using J :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(L,ω,ω) ∧
    Formula.satisfies_isFunctionFromTo_iff(H,ω,ω) ∧
    (∀ i n, rd_entry0_sat_l(i,n,L) → Formula.satisfies_isOrdinalAddition_iff(n,i,i)) ∧
    ∀ i m, rd_entry0_sat_l(i,m,H) → ∃ n ∈ ω, Formula.satisfies_isOrdinalAddition_iff(n,i,i) ∧
      Formula.satisfies_isSuccessor_iff(m,n)⟫

set_predicate GhSplit / ghSplit_m (ω r x y) in M using Z, Z.1, J :=
  ⟪∃ L H, GhDigits(ω,L,H) ∧ Re_d(L,r,x) ∧ Re_d(H,r,y)⟫

variable {ω R L H r x y x' y' : M.Domain}

include Z in
theorem gh_digits_eq (hw : M.IsOmega ω) (h : GhDigits Z ω L H)
    {L' H' : M.Domain} (k : GhDigits Z ω L' H') : L = L' ∧ H = H' := by
  have unique i (hi : M.mem i ω) n m (a : M.IsOrdinalAddition J n i i)
      (b : M.IsOrdinalAddition J m i i) : n = m := by
    obtain ⟨_,_,u⟩ := ZF.ordinalAddition_existsUnique Z J i ((hw.isOrdinal K).mem hi)
    exact (u n a).trans (u m b).symm
  constructor
  · apply (fn0_of_function_l K h.1).ext_l Z.1 (fn0_of_function_l K k.1)
    intro i hi
    obtain ⟨n,_,hn⟩ := h.1.2.2 i hi
    obtain ⟨m,_,hm⟩ := k.1.2.2 i hi
    obtain rfl := unique i hi n m (h.2.2.1 i n hn) (k.2.2.1 i m hm)
    exact ⟨n,hn,hm⟩
  · apply (fn0_of_function_l K h.2.1).ext_l Z.1 (fn0_of_function_l K k.2.1)
    intro i hi
    obtain ⟨n,_,hn⟩ := h.2.1.2.2 i hi
    obtain ⟨m,_,hm⟩ := k.2.1.2.2 i hi
    obtain ⟨u,_,a,s⟩ := h.2.2.2 i n hn
    obtain ⟨v,_,b,t⟩ := k.2.2.2 i m hm
    obtain rfl := unique i hi u v a b
    obtain rfl := s.eq Z.1 t
    exact ⟨n,hn,hm⟩

include Z in
theorem gh_split_eq (hw : M.IsOmega ω) (a : GhSplit Z ω r x y) (b : GhSplit Z ω r x' y') :
    x = x' ∧ y = y' := by
  obtain ⟨L,H,h,rx,ry⟩ := a
  obtain ⟨_,_,k,rx',ry'⟩ := b
  obtain ⟨rfl,rfl⟩ := gh_digits_eq Z hw h k
  exact ⟨re_unique_l J Z.1 rx rx',re_unique_l J Z.1 ry ry'⟩

include Z in
theorem gh_split_pair (real : Baire_d J ω R) (xr : M.mem x R) (yr : M.mem y R) :
    ∃ r, M.mem r R ∧ GhSplit Z ω r x y := by
  obtain ⟨L,H,h⟩ := gh_clock_exists Z real.1
  obtain ⟨r,fn,rx,ry⟩ := h.turns.join ((real.2 x).mp xr) ((real.2 y).mp yr)
  exact ⟨r,(real.2 r).mpr fn,L,H,⟨h.turns.left.1,h.turns.right.1,h.left_read,h.right_read⟩,rx,ry⟩

#print axioms gh_digits_eq
#print axioms gh_split_eq
#print axioms gh_split_pair
end UltimateL.Intro.RankMarker
