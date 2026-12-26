import UltimateL_WoodinGHBookBasic

/-! Families of fibers and adjoining a coded pair to a two-element set. -/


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

noncomputable def ghRd (op : Rd_sym) (x y z : M.Domain) : M.Domain :=
  Classical.choose (rd_fun_exists_l K op x y z)

theorem gh_rd_read (op : Rd_sym) (x y z : M.Domain) :
    Rd_fun_d op x y z (ghRd Z op x y z) :=
  Classical.choose_spec (rd_fun_exists_l K op x y z)

include real ad dc th book a b' in
set_option maxHeartbeats 1400000 in
theorem gh_value_fibers (law : ∀ x, Fn0_d w w x → ∀ t,
    M.mem t (u x) ↔ ∃ y, M.mem y (g x) ∧ Rd_fiber_d (f x) y t) :
    GhBookValue Z w R θ π 2 u := by
  rw [GhBookValue]
  intro α na p test
  have code := gh_book_some Z real ad dc th (π := π)
    (p := fun x y => M.mem y (g (α x)) ∧ p x (ghRd Z .fiber (f (α x)) y y))
    fun {β v} nb nv =>
      let e := gh_real_comp Z real na nb
      gh_pc_and Z real ad dc th
        (gh_value_member Z real ad dc th book nv (gh_value_comp Z real b' e))
        (test nb (gh_value_fiber Z real ad dc th book (gh_value_comp Z real a e) nv
          (u := fun x => ghRd Z .fiber (f (α (β x))) (v x) (v x))
          (fun _ _ => gh_rd_read Z .fiber _ _ _)))
  apply gh_pc_congr Z code
  intro x xf
  have af := na.2.2 x xf
  constructor
  · rintro ⟨y,_,m,t⟩
    exact ⟨_,(law _ af _).mpr ⟨y,m,gh_rd_read Z .fiber _ _ y⟩,t⟩
  rintro ⟨i,m,t⟩
  obtain ⟨y,yg,fi⟩ := (law _ af _).mp m
  have eq := rd_fun_unique_l Z.1 (gh_rd_read Z .fiber (f (α x)) y y) fi
  exact ⟨y,gh_listed_mem Z real book (gh_value_listed Z real b' af) yg,yg,eq.symm ▸ t⟩

include real ad dc th book a b' c in
theorem gh_value_adj (law : ∀ x, Fn0_d w w x → ∀ y,
    M.mem y (u x) ↔ y = f x ∨ KPair_d M y (g x) (h x)) :
    GhBookValue Z w R θ π 3 u := by
  apply gh_value_congr Z (gh_value_pair Z real ad dc th
    (gh_value_lift Z real ad dc th book a (by decide : 0 ≤ 2))
    (gh_value_ordered Z real ad dc th b' c))
  intro x xf
  apply Z.1.eq_of_same_members
  intro y
  exact (gh_upair_read Z _ _ _).trans ((or_congr Iff.rfl
    ⟨fun e => e.symm ▸ gh_ordered_pair Z _ _,
      fun k => kpair_unique_l M Z.1 k (gh_ordered_pair Z _ _)⟩).trans (law x xf y).symm)

#print axioms gh_rd_read
#print axioms gh_value_fibers
#print axioms gh_value_adj
end UltimateL.Intro.RankMarker
