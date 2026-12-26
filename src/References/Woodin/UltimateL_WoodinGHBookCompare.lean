import UltimateL_WoodinGHBookBase

/-! Evaluate equality and membership of finite expressions in the original homogeneous pointclass. -/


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

include real in
theorem gh_value_ex_id (val : GhBookValue Z w R θ π (n+1) f)
    (test : GhBookValueTest Z w R θ π n p) :
    GhPointclass Z w R θ (fun x => ∃ y, M.mem y (f x) ∧ p x y) :=
  gh_value_ex Z val (gh_real_id Z real) test

include real in
theorem gh_value_member_step (a : GhBookValue Z w R θ π n f)
    (b : GhBookValue Z w R θ π (n+1) g)
    (eq : ∀ {u v}, GhBookValue Z w R θ π n u → GhBookValue Z w R θ π n v →
      GhPointclass Z w R θ (fun x => u x = v x)) :
    GhPointclass Z w R θ (fun x => M.mem (f x) (g x)) := by
  apply gh_pc_congr Z (gh_value_ex_id Z real b (p := fun x y => f x = y)
    fun {_ _} h c => eq (gh_value_comp Z real a h) c)
  exact fun _ _ => ⟨fun ⟨_,p,e⟩ => e.symm ▸ p,fun h => ⟨_,h,rfl⟩⟩

include real ad dc th in
theorem gh_value_diff_step (a : GhBookValue Z w R θ π (n+1) f)
    (b : GhBookValue Z w R θ π (n+1) g)
    (eq : ∀ {u v}, GhBookValue Z w R θ π n u → GhBookValue Z w R θ π n v →
      GhPointclass Z w R θ (fun x => u x = v x)) :
    GhPointclass Z w R θ (fun x => ∃ y, M.mem y (f x) ∧ ¬ M.mem y (g x)) :=
  gh_value_ex_id Z real a (p := fun x y => ¬ M.mem y (g x)) fun {_ _} h c =>
    gh_pc_not Z real ad dc th (gh_value_member_step Z real c (gh_value_comp Z real b h) eq)

include real ad dc th book in
theorem gh_value_eq (a : GhBookValue Z w R θ π n f) (b : GhBookValue Z w R θ π n g) :
    GhPointclass Z w R θ (fun x => f x = g x) := by
  induction n generalizing f g with
  | zero =>
    rw [GhBookValue] at a b
    obtain ⟨α,na,ra⟩ := a
    obtain ⟨β,nb,rb⟩ := b
    apply gh_pc_congr Z (gh_book_equality Z real ad dc th book na nb)
    intro x xf
    rw [ra x xf,rb x xf]
  | succ n ih =>
    have left := gh_value_diff_step Z real ad dc th a b (fun {_ _} => ih)
    have right := gh_value_diff_step Z real ad dc th b a (fun {_ _} => ih)
    apply gh_pc_congr Z (gh_pc_not Z real ad dc th (gh_pc_or Z real ad dc th left right))
    intro x _
    constructor
    · intro no
      exact Z.1.eq_of_same_members _ _ fun y =>
        ⟨fun h => Classical.byContradiction fun t => no (.inl ⟨y,h,t⟩),
         fun h => Classical.byContradiction fun t => no (.inr ⟨y,h,t⟩)⟩
    rintro eq (⟨_,h,t⟩|⟨_,h,t⟩)
    · exact t (eq ▸ h)
    exact t (eq.symm ▸ h)

include real ad dc th book in
theorem gh_value_member (a : GhBookValue Z w R θ π n f) (b : GhBookValue Z w R θ π m g) :
    GhPointclass Z w R θ (fun x => M.mem (f x) (g x)) :=
  gh_value_member_step Z real (gh_value_lift Z real ad dc th book a (Nat.le_max_left n m))
    (gh_value_raise Z real ad dc th book (gh_value_lift Z real ad dc th book b (Nat.le_max_right n m)))
    (fun {_ _} => gh_value_eq Z real ad dc th book)

#print axioms gh_value_ex_id
#print axioms gh_value_member_step
#print axioms gh_value_diff_step
#print axioms gh_value_eq
#print axioms gh_value_member
end UltimateL.Intro.RankMarker
