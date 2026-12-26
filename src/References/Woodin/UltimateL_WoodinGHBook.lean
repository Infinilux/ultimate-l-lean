import UltimateL_WoodinGHPointPairs
import UltimateL_WoodinGHSectionClosed

/-! Finite levels of comprehension over a real enumeration of a transitive family. The natural index bounds the depth of one fixed expression. It does not index the internal Jensen iteration. -/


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

structure GhBook (w R θ : M.Domain) (π : M.Domain → M.Domain) : Prop where
  down : ∀ x, Fn0_d w w x → ∀ y, M.mem y (π x) → ∃ u, M.mem u R ∧ π u = y
  edge : GhBinaryTest Z w R θ (fun a b => M.mem (π a) (π b))

/-- Eliminate a bounded quantifier against any test on values one level lower.
All substitutions include the ambient real variable, so quantifiers can nest. -/
def GhBookValue (w R θ : M.Domain) (π : M.Domain → M.Domain) : Nat → (M.Domain → M.Domain) → Prop
  | 0, f => ∃ α, GhRealName (M := M) w α ∧ ∀ x, Fn0_d w w x → f x = π (α x)
  | n+1, f => ∀ ⦃α⦄, GhRealName (M := M) w α → ∀ p : M.Domain → M.Domain → Prop,
      (∀ ⦃β g⦄, GhRealName (M := M) w β → GhBookValue w R θ π n g →
        GhPointclass Z w R θ (fun x => p (β x) (g x))) →
      GhPointclass Z w R θ (fun x => ∃ y, M.mem y (f (α x)) ∧ p x y)

def GhBookValueTest (w R θ : M.Domain) (π : M.Domain → M.Domain) (n : Nat)
    (p : M.Domain → M.Domain → Prop) : Prop :=
  ∀ ⦃β g⦄, GhRealName (M := M) w β → GhBookValue Z w R θ π n g →
    GhPointclass Z w R θ (fun x => p (β x) (g x))

theorem gh_value_read (π : M.Domain → M.Domain) (a : GhRealName (M := M) w α) :
    GhBookValue Z w R θ π 0 (fun x => π (α x)) := by
  rw [GhBookValue]
  exact ⟨α,a,fun _ _ => rfl⟩

include real in
theorem gh_value_comp (val : GhBookValue Z w R θ π n f) (a : GhRealName (M := M) w α) :
    GhBookValue Z w R θ π n (fun x => f (α x)) := by
  cases n with
  | zero =>
    rw [GhBookValue] at val ⊢
    obtain ⟨β,b,eq⟩ := val
    exact ⟨β ∘ α,gh_real_comp Z real b a,fun x xf => eq _ (a.2.2 x xf)⟩
  | succ n =>
    rw [GhBookValue] at val ⊢
    intro β b p check
    exact val (gh_real_comp Z real a b) p check

theorem gh_value_ex (val : GhBookValue Z w R θ π (n+1) f)
    (a : GhRealName (M := M) w α) (test : GhBookValueTest Z w R θ π n p) :
    GhPointclass Z w R θ (fun x => ∃ y, M.mem y (f (α x)) ∧ p x y) := by
  rw [GhBookValue] at val
  exact val a p test

theorem gh_value_congr (val : GhBookValue Z w R θ π n f)
    (eq : ∀ x, Fn0_d w w x → f x = g x) : GhBookValue Z w R θ π n g := by
  cases n with
  | zero =>
    rw [GhBookValue] at val ⊢
    obtain ⟨a,h₁,h₂⟩ := val
    exact ⟨a,h₁,fun x xf => (eq x xf).symm.trans (h₂ x xf)⟩
  | succ n =>
    rw [GhBookValue] at val ⊢
    intro α a p check
    apply gh_pc_congr Z (val a p check)
    intro x xf
    rw [eq _ (a.2.2 x xf)]

#print axioms gh_value_read
#print axioms gh_value_comp
#print axioms gh_value_ex
#print axioms gh_value_congr
end UltimateL.Intro.RankMarker
