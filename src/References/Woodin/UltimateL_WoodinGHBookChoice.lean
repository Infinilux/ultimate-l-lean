import UltimateL_WoodinGHBookRud

/-! Finite case distinctions on real codes preserve all tests of a fixed depth. -/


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

/-- A real-indexed choice of values can be used in any test that accepts
all values of the indicated depth, with arbitrary changes of real coordinates. -/
def GhBookChoice (w R θ : M.Domain) (π : M.Domain → M.Domain) (n : Nat)
    (f : M.Domain → M.Domain) : Prop :=
  ∀ ⦃α⦄, GhRealName (M := M) w α → ∀ p : M.Domain → M.Domain → Prop,
    GhBookValueTest Z w R θ π n p → GhPointclass Z w R θ (fun x => p x (f (α x)))

include real in
theorem gh_choice_value (val : GhBookValue Z w R θ π n f) :
    GhBookChoice Z w R θ π n f :=
  fun {_} a _ test => test (gh_real_id Z real) (gh_value_comp Z real val a)

include real ad dc th book in
theorem gh_choice_member (a : GhBookChoice Z w R θ π n f) (b : GhBookChoice Z w R θ π m g) :
    GhBinaryTest Z w R θ (fun x y => M.mem (f x) (g y)) := by
  intro α β na nb
  apply a na (fun x y => M.mem y (g (β x)))
  intro γ h ng nh
  apply b (gh_real_comp Z real nb ng) (fun x y => M.mem (h x) y)
  intro δ u nd nu
  exact gh_value_member Z real ad dc th book (gh_value_comp Z real nh nd) nu

include real ad dc th book in
theorem gh_choice_eq (a : GhBookChoice Z w R θ π n f) (b : GhBookChoice Z w R θ π n g) :
    GhBinaryTest Z w R θ (fun x y => f x = g y) := by
  intro α β na nb
  apply a na (fun x y => y = g (β x))
  intro γ h ng nh
  apply b (gh_real_comp Z real nb ng) (fun x y => h x = y)
  intro δ u nd nu
  exact gh_value_eq Z real ad dc th book (gh_value_comp Z real nh nd) nu

include real ad dc th book in
theorem gh_book_true : GhPointclass Z w R θ (fun _ => True) :=
  gh_pc_true Z real ad dc th (book.edge (gh_real_id Z real) (gh_real_id Z real))

include real ad dc th book in
theorem gh_choice_old (n : Nat) : GhBookChoice Z w R θ π n π :=
  gh_choice_value Z real (gh_value_lift Z real ad dc th book
    (gh_value_read Z π (gh_real_id Z real)) (Nat.zero_le n))

include real ad dc th in
theorem gh_choice_switch {cond : M.Domain → Prop}
    (tag : GhPointclass Z w R θ cond) (a : GhBookChoice Z w R θ π n f)
    (b : GhBookChoice Z w R θ π n g)
    (yes : ∀ x, Fn0_d w w x → cond x → u x = f x)
    (no : ∀ x, Fn0_d w w x → ¬ cond x → u x = g x) :
    GhBookChoice Z w R θ π n u := by
  intro α na p test
  have check := gh_pc_subst Z real ad dc th na tag
  apply gh_pc_congr Z (gh_pc_or Z real ad dc th
    (gh_pc_and Z real ad dc th check (a na p test))
    (gh_pc_and Z real ad dc th (gh_pc_not Z real ad dc th check) (b na p test)))
  intro x xf
  have af := na.2.2 x xf
  by_cases hx : cond (α x)
  · exact ⟨fun h => (yes _ af hx).symm ▸ (h.resolve_right (fun k => k.1 hx)).2,
      fun h => .inl ⟨hx,yes _ af hx ▸ h⟩⟩
  · exact ⟨fun h => (no _ af hx).symm ▸ (h.resolve_left (fun k => hx k.1)).2,
      fun h => .inr ⟨hx,no _ af hx ▸ h⟩⟩

#print axioms gh_choice_value
#print axioms gh_choice_member
#print axioms gh_choice_eq
#print axioms gh_book_true
#print axioms gh_choice_old
#print axioms gh_choice_switch
end UltimateL.Intro.RankMarker
