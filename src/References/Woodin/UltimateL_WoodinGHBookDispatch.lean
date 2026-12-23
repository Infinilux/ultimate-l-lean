import UltimateL_WoodinGHBookSelect

/-! Convert the digit specifying a rudimentary instruction into a finite disjunction of homogeneous tests. -/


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

variable {a c d e j₁ t₁ O H₁ : M.Domain} {l r τ δ : M.Domain → M.Domain}
    (ew : M.mem e w) (ez : ∀ i, ¬ M.mem i e)
    (coord : GhCoordinates (M := M) w l r)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (r x))
    (top : GhPointclass Z w R θ (fun _ => True))

include real ad dc th ew top in
theorem gh_pc_numeral (na : GhRealName (M := M) w α)
    (read : ∀ x, Fn0_d w w x → Rd_entry_d e (δ x) (α x)) (m : Nat) :
    GhPointclass Z w R θ (fun x => Num_d m (δ x)) := by
  obtain ⟨d,nd⟩ := num_exists_l K m
  apply gh_pc_congr Z (gh_pc_digit Z real ad dc th ew top na d)
  intro x xf
  constructor
  · intro ent
    have eq := (fn0_function_l K (na.2.2 x xf)).1.2 e d (δ x) ent (read x xf)
    exact eq ▸ nd
  · exact fun num => num_unique_l Z.1 num nd ▸ read x xf

include real ad dc th book ew in
set_option maxHeartbeats 2000000 in
theorem gh_choice_pick (na : GhRealName (M := M) w α)
    (read : ∀ x, Fn0_d w w x → Rd_entry_d e (δ x) (α x))
    (va : GhBookValue Z w R θ π 0 f) (vb : GhBookValue Z w R θ π 0 g)
    (vc : GhBookValue Z w R θ π 0 h)
    (pick : ∀ x, Fn0_d w w x → GhPick (M := M) (δ x) (f x) (g x) (h x) (u x)) :
    GhBookChoice Z w R θ π 5 u := by
  intro β nb p test
  have top' := gh_book_true Z real ad dc th book
  have lt (k : Rd_sym) := gh_pc_subst Z real ad dc th nb
    (gh_pc_numeral Z real ad dc th ew top' na read (pc_tag_l k))
  have arm (k : Rd_sym) := test (gh_real_id Z real) (gh_value_apply_rd Z real ad dc th book
    (gh_value_comp Z real va nb) (gh_value_comp Z real vb nb) (gh_value_comp Z real vc nb) k)
  have skip := test (gh_real_id Z real) (gh_value_lift Z real ad dc th book
    (gh_value_comp Z real va nb) (by decide : 0 ≤ 5))
  have pos := gh_pc_menu Z real ad dc th top' (test := fun k x =>
    Num_d (pc_tag_l k) (δ (β x)) ∧ p x (ghRd Z k (f (β x)) (g (β x)) (h (β x))))
    (fun k => gh_pc_and Z real ad dc th (lt k) (arm k))
  have deflt := gh_pc_not Z real ad dc th (gh_pc_menu Z real ad dc th top'
    (test := fun k x => Num_d (pc_tag_l k) (δ (β x))) lt)
  apply gh_pc_congr Z (gh_pc_or Z real ad dc th pos (gh_pc_and Z real ad dc th deflt skip))
  intro x xf
  have hit := pick _ (nb.2.2 x xf)
  constructor
  · rintro (⟨k,tag,ok⟩ | ⟨none,ok⟩)
    · have eq := gh_pick_unique Z hit (gh_pick_iff.mpr (.inl ⟨k,tag,gh_rd_read Z k _ _ _⟩))
      exact eq.symm ▸ ok
    have eq := gh_pick_unique Z hit (gh_pick_iff.mpr (.inr ⟨none,rfl⟩))
    exact eq.symm ▸ ok
  · intro ok
    rcases gh_pick_iff.mp hit with ⟨k,tag,law⟩ | ⟨none,eq⟩
    · have eq := rd_fun_unique_l Z.1 law (gh_rd_read Z k _ _ _)
      exact .inl ⟨k,tag,eq ▸ ok⟩
    exact .inr ⟨none,eq ▸ ok⟩

#print axioms gh_pc_numeral
#print axioms gh_choice_pick
end UltimateL.Intro.RankMarker
