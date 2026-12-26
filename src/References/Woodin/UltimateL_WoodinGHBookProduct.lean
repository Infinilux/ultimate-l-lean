import UltimateL_WoodinGHBookPair
import UltimateL_WoodinGHBookQuantifiers

/-! Build products and restricted membership from their two coordinates. Both coordinates range over the given enumeration. -/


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

include real ad dc th in
set_option maxHeartbeats 1800000 in
theorem gh_value_pair_image {t : M.Domain → M.Domain → M.Domain → Prop}
    (law : ∀ x, Fn0_d w w x → ∀ z, M.mem z (u x) ↔
      ∃ a b, t x a b ∧ KPair_d M z a b)
    (sub : ∀ x, Fn0_d w w x → ∀ a b, t x a b →
      GhListed (M := M) R π a ∧ GhListed (M := M) R π b)
    (pred : ∀ ⦃α f g⦄, GhRealName (M := M) w α → GhBookValue Z w R θ π 0 f →
      GhBookValue Z w R θ π 0 g → GhPointclass Z w R θ (fun x => t (α x) (f x) (g x))) :
    GhBookValue Z w R θ π 3 u := by
  rw [GhBookValue]
  intro α na p test
  have code := gh_book_two Z real ad dc th (π := π)
    (t := fun x y z => t (α x) y z ∧ p x (ghOrdered Z y z))
    fun {_ _ _} nb nv nh => gh_pc_and Z real ad dc th
      (pred (gh_real_comp Z real na nb) nv nh) (test nb (gh_value_ordered Z real ad dc th nv nh))
  apply gh_pc_congr Z code
  intro x xf
  have af := na.2.2 x xf
  constructor
  · rintro ⟨y,_,z,_,h,t'⟩
    exact ⟨_,(law _ af _).mpr ⟨y,z,h,gh_ordered_pair Z y z⟩,t'⟩
  rintro ⟨v,m,t'⟩
  obtain ⟨y,z,h,pair⟩ := (law _ af v).mp m
  obtain ⟨ly,lz⟩ := sub _ af y z h
  exact ⟨y,ly,z,lz,h,(kpair_unique_l M Z.1 pair (gh_ordered_pair Z y z)) ▸ t'⟩

include real ad dc th book a b' in
theorem gh_value_prod (law : ∀ x, Fn0_d w w x → ∀ z, M.mem z (u x) ↔
    ∃ y t, M.mem y (f x) ∧ M.mem t (g x) ∧ KPair_d M z y t) :
    GhBookValue Z w R θ π 3 u := by
  apply gh_value_pair_image Z real ad dc th (t := fun x y t => M.mem y (f x) ∧ M.mem t (g x))
  · intro x xf z
    exact (law x xf z).trans (exists_congr fun y => exists_congr fun t => and_assoc.symm)
  · exact fun _ xf _ _ h => ⟨gh_listed_mem Z real book (gh_value_listed Z real a xf) h.1,
      gh_listed_mem Z real book (gh_value_listed Z real b' xf) h.2⟩
  intro α j k d e t
  exact gh_pc_and Z real ad dc th (gh_value_member Z real ad dc th book e (gh_value_comp Z real a d))
    (gh_value_member Z real ad dc th book t (gh_value_comp Z real b' d))

include real ad dc th book a in
theorem gh_value_membership (law : ∀ x, Fn0_d w w x → ∀ z, M.mem z (u x) ↔
    ∃ y t, M.mem y (f x) ∧ M.mem t (f x) ∧ M.mem y t ∧ KPair_d M z y t) :
    GhBookValue Z w R θ π 3 u := by
  apply gh_value_pair_image Z real ad dc th (t := fun x y t =>
    M.mem y (f x) ∧ M.mem t (f x) ∧ M.mem y t)
  · intro x xf z
    exact (law x xf z).trans (exists_congr fun y => exists_congr fun t =>
      ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩,fun h => ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩⟩)
  · exact fun _ xf _ _ h => ⟨gh_listed_mem Z real book (gh_value_listed Z real a xf) h.1,
      gh_listed_mem Z real book (gh_value_listed Z real a xf) h.2.1⟩
  intro α j k d e t
  have r := gh_value_comp Z real a d
  exact gh_pc_and Z real ad dc th (gh_value_member Z real ad dc th book e r)
    (gh_pc_and Z real ad dc th (gh_value_member Z real ad dc th book t r)
      (gh_value_member Z real ad dc th book e t))

#print axioms gh_value_pair_image
#print axioms gh_value_prod
#print axioms gh_value_membership
end UltimateL.Intro.RankMarker
