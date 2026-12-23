import UltimateL_WoodinGHBookPair
import UltimateL_WoodinGHBookQuantifiers

/-! The two coordinate insertions use the ordered triple convention of the Jensen library. -/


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

theorem gh_triple_read {d : M.Domain} :
    Rd_triple_d d x y z ↔ d = ghOrdered Z x (ghOrdered Z y z) := by
  constructor
  · rintro ⟨q,e,h⟩
    obtain rfl := kpair_unique_l M Z.1 e (gh_ordered_pair Z y z)
    exact kpair_unique_l M Z.1 h (gh_ordered_pair Z x _)
  rintro rfl
  exact ⟨_,gh_ordered_pair Z _ _,gh_ordered_pair Z _ _⟩

include real ad dc th book in
set_option maxHeartbeats 1900000 in
theorem gh_value_triple_image {t : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (law : ∀ x, Fn0_d w w x → ∀ d, M.mem d (u x) ↔
      ∃ a b c, t x a b c ∧ Rd_triple_d d a b c)
    (sub : ∀ x, Fn0_d w w x → ∀ a b c, t x a b c →
      GhListed (M := M) R π a ∧ GhListed (M := M) R π b ∧ GhListed (M := M) R π c)
    (pred : ∀ ⦃α f g h⦄, GhRealName (M := M) w α → GhBookValue Z w R θ π 0 f →
      GhBookValue Z w R θ π 0 g → GhBookValue Z w R θ π 0 h →
      GhPointclass Z w R θ (fun x => t (α x) (f x) (g x) (h x))) :
    GhBookValue Z w R θ π 5 u := by
  rw [GhBookValue]
  intro α na p test
  have code := gh_book_three Z real ad dc th (π := π)
    (t := fun x y z r => t (α x) y z r ∧ p x (ghOrdered Z y (ghOrdered Z z r)))
    fun {_ _ _ _} nb nv nh nl => gh_pc_and Z real ad dc th
      (pred (gh_real_comp Z real na nb) nv nh nl)
      (test nb (gh_value_triple Z real ad dc th book nv nh nl))
  apply gh_pc_congr Z code
  intro x xf
  have af := na.2.2 x xf
  constructor
  · rintro ⟨y,_,z,_,r,_,h,t'⟩
    exact ⟨_,(law _ af _).mpr ⟨y,z,r,h,(gh_triple_read Z).mpr rfl⟩,t'⟩
  rintro ⟨v,m,t'⟩
  obtain ⟨y,z,r,h,pair⟩ := (law _ af v).mp m
  obtain ⟨ly,lz,lr⟩ := sub _ af y z r h
  exact ⟨y,ly,z,lz,r,lr,h,(gh_triple_read Z).mp pair ▸ t'⟩

include real ad dc th book a b' in
theorem gh_value_mid (law : ∀ x, Fn0_d w w x → ∀ d, M.mem d (u x) ↔
    ∃ y z r, M.mem z (f x) ∧ Rd_entry_d y r (g x) ∧ Rd_triple_d d y z r) :
    GhBookValue Z w R θ π 5 u := by
  apply gh_value_triple_image Z real ad dc th book (t := fun x y z r =>
    M.mem z (f x) ∧ Rd_entry_d y r (g x))
  · intro x xf d
    exact (law x xf d).trans (exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩)
  · intro x xf y z r t
    have j := gh_listed_mem Z real book (gh_value_listed Z real a xf) t.1
    obtain ⟨s,l⟩ := gh_listed_entry Z real book (gh_value_listed Z real b' xf) t.2
    exact ⟨s,j,l⟩
  intro α s t r na ns nt nr
  exact gh_pc_and Z real ad dc th (gh_value_member Z real ad dc th book nt (gh_value_comp Z real a na))
    (gh_value_entry Z real ad dc th book ns nr (gh_value_comp Z real b' na))

include real ad dc th book a b' in
theorem gh_value_last (law : ∀ x, Fn0_d w w x → ∀ d, M.mem d (u x) ↔
    ∃ y z r, M.mem r (f x) ∧ Rd_entry_d y z (g x) ∧ Rd_triple_d d y z r) :
    GhBookValue Z w R θ π 5 u := by
  apply gh_value_triple_image Z real ad dc th book (t := fun x y z r =>
    M.mem r (f x) ∧ Rd_entry_d y z (g x))
  · intro x xf d
    exact (law x xf d).trans (exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩)
  · intro x xf y z r t
    have j := gh_listed_mem Z real book (gh_value_listed Z real a xf) t.1
    obtain ⟨s,l⟩ := gh_listed_entry Z real book (gh_value_listed Z real b' xf) t.2
    exact ⟨s,l,j⟩
  intro α s t r na ns nt nr
  exact gh_pc_and Z real ad dc th (gh_value_member Z real ad dc th book nr (gh_value_comp Z real a na))
    (gh_value_entry Z real ad dc th book ns nt (gh_value_comp Z real b' na))

#print axioms gh_triple_read
#print axioms gh_value_triple_image
#print axioms gh_value_mid
#print axioms gh_value_last
end UltimateL.Intro.RankMarker
