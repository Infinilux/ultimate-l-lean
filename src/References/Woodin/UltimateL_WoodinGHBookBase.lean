import UltimateL_WoodinGHBook

/-! Extensionality and quantification over a transitive enumeration at level zero. -/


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

include real ad dc th book in
theorem gh_book_equality :
    GhBinaryTest Z w R θ (fun a b => π a = π b) := by
  intro α β a b
  obtain ⟨l,r,coord⟩ := gh_coordinates Z real
  have test := gh_pc_iff Z real ad dc th
    (book.edge coord.2.1 (gh_real_comp Z real a coord.1))
    (book.edge coord.2.1 (gh_real_comp Z real b coord.1))
  apply gh_pc_congr Z (gh_pc_all Z real ad dc th coord (body := fun x y =>
    M.mem (π y) (π (α x)) ↔ M.mem (π y) (π (β x))) test)
  intro x xf
  constructor
  · intro eq
    apply Z.1.eq_of_same_members
    intro y
    constructor
    · intro h
      obtain ⟨u,ur,rfl⟩ := book.down _ (a.2.2 x xf) y h
      exact (eq u ur).mp h
    intro h
    obtain ⟨u,ur,rfl⟩ := book.down _ (b.2.2 x xf) y h
    exact (eq u ur).mpr h
  intro eq y _
  rw [eq]

include real ad dc th book in
theorem gh_value_raise (val : GhBookValue Z w R θ π n f) : GhBookValue Z w R θ π (n+1) f := by
  induction n generalizing f with
  | zero =>
    rw [GhBookValue] at val
    obtain ⟨α,a,law⟩ := val
    rw [GhBookValue]
    intro β b p test
    obtain ⟨l,r,coord⟩ := gh_coordinates Z real
    have mem := book.edge coord.2.1 (gh_real_comp Z real (gh_real_comp Z real a b) coord.1)
    have pred := test coord.1 (gh_value_read Z π coord.2.1)
    apply gh_pc_congr Z (gh_pc_ex Z real ad dc th coord (body := fun x y =>
      M.mem (π y) (π (α (β x))) ∧ p x (π y)) (gh_pc_and Z real ad dc th mem pred))
    intro x xf
    rw [law _ (b.2.2 x xf)]
    refine ⟨fun ⟨u,_,h,t⟩ => ⟨π u,h,t⟩,?_⟩
    rintro ⟨y,h,t⟩
    obtain ⟨u,ur,rfl⟩ := book.down _ (a.2.2 _ (b.2.2 x xf)) y h
    exact ⟨u,ur,h,t⟩
  | succ n ih =>
    rw [GhBookValue] at val ⊢
    intro α a p test
    exact val a p fun {_ _} b h => test b (ih h)

include real ad dc th book in
theorem gh_value_lift (val : GhBookValue Z w R θ π n f) (le : n ≤ m) :
    GhBookValue Z w R θ π m f := by
  induction le with
  | refl => exact val
  | step _ ih => exact gh_value_raise Z real ad dc th book ih

#print axioms gh_book_equality
#print axioms gh_value_raise
#print axioms gh_value_lift
end UltimateL.Intro.RankMarker
