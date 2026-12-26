import UltimateL_WoodinGHBookCompare

/-! Bounded coordinates for rudimentary operations, including coordinates of arbitrary pairs found in a transitive set. -/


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

def GhListed (R : M.Domain) (π : M.Domain → M.Domain) (y : M.Domain) : Prop :=
  ∃ a, M.mem a R ∧ π a = y

include real in
theorem gh_value_listed (val : GhBookValue Z w R θ π 0 f) (xf : Fn0_d w w x) :
    GhListed (M := M) R π (f x) := by
  rw [GhBookValue] at val
  obtain ⟨a,na,eq⟩ := val
  exact ⟨a x,(real.2 _).mpr (fn0_function_l K (na.2.2 x xf)),(eq x xf).symm⟩

include real book in
theorem gh_listed_mem (h : GhListed (M := M) R π y) (xy : M.mem x y) :
    GhListed (M := M) R π x := by
  obtain ⟨a,ar,rfl⟩ := h
  exact book.down a (fn0_of_function_l K ((real.2 _).mp ar)) x xy

include real book in
theorem gh_listed_entry (h : GhListed (M := M) R π z) (xy : Rd_entry_d x y z) :
    GhListed (M := M) R π x ∧ GhListed (M := M) R π y := by
  obtain ⟨d,⟨_,t,_,pair,code⟩,dz⟩ := xy
  have t' := gh_listed_mem Z real book (gh_listed_mem Z real book h dz)
    ((code t).mpr (.inr rfl))
  exact ⟨gh_listed_mem Z real book t' ((pair x).mpr (.inl rfl)),
    gh_listed_mem Z real book t' ((pair y).mpr (.inr rfl))⟩

include real ad dc th in
theorem gh_book_some (test : GhBookValueTest Z w R θ π 0 p) :
    GhPointclass Z w R θ (fun x => ∃ y, GhListed (M := M) R π y ∧ p x y) := by
  obtain ⟨l,r,coord⟩ := gh_coordinates Z real
  apply gh_pc_congr Z (gh_pc_ex Z real ad dc th coord (body := fun x y => p x (π y))
    (test coord.1 (gh_value_read Z π coord.2.1)))
  intro x _
  refine ⟨fun ⟨y,yr,h⟩ => ⟨π y,⟨y,yr,rfl⟩,h⟩,?_⟩
  rintro ⟨_,⟨y,yr,rfl⟩,h⟩
  exact ⟨y,yr,h⟩

include real ad dc th in
theorem gh_book_two {t : M.Domain → M.Domain → M.Domain → Prop}
    (test : ∀ ⦃α f g⦄, GhRealName (M := M) w α → GhBookValue Z w R θ π 0 f →
      GhBookValue Z w R θ π 0 g → GhPointclass Z w R θ (fun x => t (α x) (f x) (g x))) :
    GhPointclass Z w R θ (fun x => ∃ a, GhListed (M := M) R π a ∧ ∃ b,
      GhListed (M := M) R π b ∧ t x a b) := by
  apply gh_book_some Z real ad dc th (π := π)
  intro α f a h
  apply gh_book_some Z real ad dc th (π := π)
  intro β g b k
  exact test (gh_real_comp Z real a b) (gh_value_comp Z real h b) k

include real ad dc th in
theorem gh_book_three {t : M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (test : ∀ ⦃α f g h⦄, GhRealName (M := M) w α → GhBookValue Z w R θ π 0 f →
      GhBookValue Z w R θ π 0 g → GhBookValue Z w R θ π 0 h →
      GhPointclass Z w R θ (fun x => t (α x) (f x) (g x) (h x))) :
    GhPointclass Z w R θ (fun x => ∃ a, GhListed (M := M) R π a ∧ ∃ b,
      GhListed (M := M) R π b ∧ ∃ c, GhListed (M := M) R π c ∧ t x a b c) := by
  apply gh_book_some Z real ad dc th (π := π)
  intro α f a e
  apply gh_book_two Z real ad dc th (π := π)
  intro β g h b u v
  exact test (gh_real_comp Z real a b) (gh_value_comp Z real e b) u v

#print axioms gh_value_listed
#print axioms gh_listed_mem
#print axioms gh_listed_entry
#print axioms gh_book_some
#print axioms gh_book_two
#print axioms gh_book_three
end UltimateL.Intro.RankMarker
