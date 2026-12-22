import UltimateL_WoodinGHAlmostChoice
import UltimateL_WoodinGHReflectingRanks

/-! Real-indexed collection in L(A,ℝ). Keep a real parameter free in
each section, so that taking a least ordinal does not require choice. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open InnerModel.Relative
variable {ω R A S θ : M.Domain} (real : Baire_d J ω R)
    (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ x, La_d S x) (th : Theta J R θ)

include Z real sub seed all in
theorem gh_real_collection {n} (φ : BinarySchema n) (ρ : Env M n)
    (total : ∀ x, M.mem x R → ∃ y, φ.denote ρ x y) :
    ∃ G, (∀ r y z, Rd_entry_d (M := M) r y G → Rd_entry_d r z G → y = z) ∧
      (∀ r y, Rd_entry_d r y G → ∃ x, M.mem x R ∧ φ.denote ρ x y) ∧
      ∀ x, M.mem x R → ∃ r, M.mem r R ∧ ∃ y, Rd_entry_d r y G ∧ φ.denote ρ x y := by
  obtain ⟨B,collect⟩ := ZF.collection_exists_d Z φ ρ R total
  obtainₛ W,w := ⟪R ∪ B⟫
  obtain ⟨P,_,law⟩ := ZF.exists_setRelationOn_of_denote Z J φ ρ W
  obtainₛ G,_gr,g := ⟪r,y ∈ W | ∃ x ∈ R, ∃ t ∈ R, GhSplit(ω,r,x,t) ∧
    GhLeastValue(P,B,A,x,t,y)⟫ using J
  refine ⟨G,?_,?_,?_⟩
  · intro r y z ry rz
    obtain ⟨_,_,_,_,_,_,s,p⟩ := (g r y).mp ry
    obtain ⟨_,_,_,_,_,_,t,q⟩ := (g r z).mp rz
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 s t
    exact gh_least_value_unique Z p q
  · intro r y ry
    obtain ⟨_,_,x,xr,_,_,_,p⟩ := (g r y).mp ry
    exact ⟨x,xr,((law x y).mp p.2.1).2.2⟩
  · intro x xr
    obtain ⟨b,bb,xb⟩ := collect x xr
    obtain ⟨q,t,oq,tr,val⟩ := gh_one_real_parameter Z real sub seed (all b)
    have xp := (law x b).mpr ⟨(w x).mpr (.inl xr),(w b).mpr (.inr bb),xb⟩
    obtain ⟨y,v⟩ := gh_least_value Z (P := P) (B := B) (A := A) (i := x) (r := t)
      ⟨q,oq,b,bb,xp,val⟩
    obtain ⟨r,rr,h⟩ := gh_split_pair Z real xr tr
    exact ⟨r,rr,y,(g r y).mpr ⟨(w r).mpr (.inl rr),(w y).mpr (.inr v.1),x,xr,t,tr,h,v⟩,
      ((law x y).mp v.2.1).2.2⟩

include Z real th in
theorem gh_theta_limit : M.IsLimitOrdinal θ := by
  refine ⟨th.1,th.2.1.1,fun ν vt => ?_⟩
  obtain ⟨κ,_,vk,_,kt,_⟩ := gh_reflecting_ranks Z real th vt ν
  exact ⟨κ,kt,vk⟩

#print axioms gh_real_collection
#print axioms gh_theta_limit
end UltimateL.Intro.RankMarker
