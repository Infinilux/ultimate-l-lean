import UltimateL_WoodinGHBookPair
import UltimateL_WoodinGHBookQuantifiers

/-! Rudimentary operations whose outputs are subsets of the old domain. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative

variable {w R θ A B C D G E F I J₀ H L P Q S T U V W X Y N o r i j k s t b x y z : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable {π f g h u v α β γ : M.Domain → M.Domain} {n m : Nat}
    {p q : M.Domain → M.Domain → Prop}
variable (book : GhBook Z w R θ π)

variable (a : GhBookValue Z w R θ π 0 f) (b' : GhBookValue Z w R θ π 0 g)
    (c : GhBookValue Z w R θ π 0 h)

include real ad dc th book a b' in
theorem gh_value_difference (law : ∀ x, Fn0_d w w x → ∀ y,
    M.mem y (u x) ↔ M.mem y (f x) ∧ ¬ M.mem y (g x)) :
    GhBookValue Z w R θ π 1 u := by
  rw [GhBookValue]
  intro α na p test
  have code := gh_book_some Z real ad dc th (π := π)
    (p := fun x y => (M.mem y (f (α x)) ∧ ¬ M.mem y (g (α x))) ∧ p x y)
    fun {β v} nb nv =>
      let e := gh_real_comp Z real na nb
      gh_pc_and Z real ad dc th (gh_pc_and Z real ad dc th
        (gh_value_member Z real ad dc th book nv (gh_value_comp Z real a e))
        (gh_pc_not Z real ad dc th (gh_value_member Z real ad dc th book nv (gh_value_comp Z real b' e))))
        (test nb nv)
  apply gh_pc_congr Z code
  intro x xf
  have af := na.2.2 x xf
  refine exists_congr fun y => ⟨fun h => ⟨(law _ af y).mpr h.2.1,h.2.2⟩,?_⟩
  rintro ⟨hy,t⟩
  have m := (law _ af y).mp hy
  exact ⟨gh_listed_mem Z real book (gh_value_listed Z real a af) m.1,m,t⟩

include real ad dc th book a in
theorem gh_value_big_union (law : ∀ x, Fn0_d w w x → ∀ y,
    M.mem y (u x) ↔ ∃ z, M.mem z (f x) ∧ M.mem y z) :
    GhBookValue Z w R θ π 1 u := by
  rw [GhBookValue]
  intro α na p test
  have code := gh_book_two Z real ad dc th (π := π)
    (t := fun x y z => (M.mem z (f (α x)) ∧ M.mem y z) ∧ p x y)
    fun {_ _ _} nb nv nh =>
      gh_pc_and Z real ad dc th (gh_pc_and Z real ad dc th
        (gh_value_member Z real ad dc th book nh (gh_value_comp Z real a (gh_real_comp Z real na nb)))
        (gh_value_member Z real ad dc th book nv nh)) (test nb nv)
  apply gh_pc_congr Z code
  intro x xf
  have af := na.2.2 x xf
  constructor
  · rintro ⟨y,_,z,_,h,t⟩
    exact ⟨y,(law _ af _).mpr ⟨z,h⟩,t⟩
  rintro ⟨y,m,t⟩
  obtain ⟨z,zh,yz⟩ := (law _ af y).mp m
  have l := gh_listed_mem Z real book (gh_value_listed Z real a af) zh
  exact ⟨y,gh_listed_mem Z real book l yz,z,l,⟨zh,yz⟩,t⟩

include real ad dc th book a b' in
theorem gh_value_fiber (law : ∀ x, Fn0_d w w x → ∀ y,
    M.mem y (u x) ↔ Rd_entry_d y (g x) (f x)) :
    GhBookValue Z w R θ π 1 u := by
  rw [GhBookValue]
  intro α na p test
  have code := gh_book_some Z real ad dc th (π := π)
    (p := fun x y => Rd_entry_d y (g (α x)) (f (α x)) ∧ p x y)
    fun {_ _} nb nv =>
      let e := gh_real_comp Z real na nb
      gh_pc_and Z real ad dc th (gh_value_entry Z real ad dc th book nv
        (gh_value_comp Z real b' e) (gh_value_comp Z real a e)) (test nb nv)
  apply gh_pc_congr Z code
  intro x xf
  have af := na.2.2 x xf
  refine exists_congr fun y => ⟨fun h => ⟨(law _ af y).mpr h.2.1,h.2.2⟩,?_⟩
  rintro ⟨m,t⟩
  have hit := (law _ af y).mp m
  exact ⟨(gh_listed_entry Z real book (gh_value_listed Z real a af) hit).1,hit,t⟩

include real ad dc th book a in
theorem gh_value_range (law : ∀ x, Fn0_d w w x → ∀ y,
    M.mem y (u x) ↔ ∃ z, Rd_entry_d z y (f x)) :
    GhBookValue Z w R θ π 1 u := by
  rw [GhBookValue]
  intro α na p test
  have code := gh_book_two Z real ad dc th (π := π)
    (t := fun x y z => Rd_entry_d z y (f (α x)) ∧ p x y)
    fun {_ _ _} nb nv nh =>
      gh_pc_and Z real ad dc th (gh_value_entry Z real ad dc th book nh nv
        (gh_value_comp Z real a (gh_real_comp Z real na nb))) (test nb nv)
  apply gh_pc_congr Z code
  intro x xf
  have af := na.2.2 x xf
  constructor
  · rintro ⟨y,_,z,_,h,t⟩
    exact ⟨y,(law _ af _).mpr ⟨z,h⟩,t⟩
  rintro ⟨y,m,t⟩
  obtain ⟨z,h⟩ := (law _ af y).mp m
  obtain ⟨lz,ly⟩ := gh_listed_entry Z real book (gh_value_listed Z real a af) h
  exact ⟨y,ly,z,lz,h,t⟩

#print axioms gh_value_difference
#print axioms gh_value_big_union
#print axioms gh_value_fiber
#print axioms gh_value_range
end UltimateL.Intro.RankMarker
