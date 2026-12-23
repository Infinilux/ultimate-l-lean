import UltimateL_WoodinGHBookCompare

/-! Only the uniquely determined values of set operations are used to describe the varying arguments of pointclass tests. -/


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

noncomputable def ghUPair (x y : M.Domain) : M.Domain :=
  Classical.choose (KP.exists_pair K x y)

theorem gh_upair_read (x y z : M.Domain) :
    M.mem z (ghUPair Z x y) ↔ z = x ∨ z = y :=
  Classical.choose_spec (KP.exists_pair K x y) z

noncomputable def ghOrdered (x y : M.Domain) : M.Domain :=
  ghUPair Z (ghUPair Z x x) (ghUPair Z x y)

theorem gh_ordered_pair (x y : M.Domain) : KPair_d M (ghOrdered Z x y) x y :=
  ⟨ghUPair Z x x,ghUPair Z x y,(fun u => (gh_upair_read Z x x u).trans ⟨fun h => h.elim id id,Or.inl⟩),
    gh_upair_read Z x y,gh_upair_read Z _ _⟩

theorem gh_ordered_entry (x y G : M.Domain) :
    Rd_entry_d x y G ↔ M.mem (ghOrdered Z x y) G :=
  ⟨fun ⟨_,h,a⟩ => (kpair_unique_l M Z.1 h (gh_ordered_pair Z x y)) ▸ a,
    fun h => ⟨_,gh_ordered_pair Z x y,h⟩⟩

include real ad dc th in
theorem gh_value_pair (a : GhBookValue Z w R θ π n f) (b : GhBookValue Z w R θ π n g) :
    GhBookValue Z w R θ π (n+1) (fun x => ghUPair Z (f x) (g x)) := by
  rw [GhBookValue]
  intro α na p test
  have first := test (gh_real_id Z real) (gh_value_comp Z real a na)
  have second := test (gh_real_id Z real) (gh_value_comp Z real b na)
  apply gh_pc_congr Z (gh_pc_or Z real ad dc th first second)
  intro x _
  constructor
  · rintro (h|h)
    · exact ⟨_,(gh_upair_read Z _ _ _).mpr (.inl rfl),h⟩
    exact ⟨_,(gh_upair_read Z _ _ _).mpr (.inr rfl),h⟩
  rintro ⟨y,h,t⟩
  rcases (gh_upair_read Z _ _ _).mp h with rfl|rfl
  · exact .inl t
  exact .inr t

include real ad dc th in
theorem gh_value_ordered (a : GhBookValue Z w R θ π n f) (b : GhBookValue Z w R θ π n g) :
    GhBookValue Z w R θ π (n+2) (fun x => ghOrdered Z (f x) (g x)) :=
  gh_value_pair Z real ad dc th (gh_value_pair Z real ad dc th a a)
    (gh_value_pair Z real ad dc th a b)

include real ad dc th book in
theorem gh_value_triple (a : GhBookValue Z w R θ π n f) (b : GhBookValue Z w R θ π n g)
    (c : GhBookValue Z w R θ π n h) :
    GhBookValue Z w R θ π (n+4) (fun x => ghOrdered Z (f x) (ghOrdered Z (g x) (h x))) :=
  gh_value_ordered Z real ad dc th
    (gh_value_raise Z real ad dc th book (gh_value_raise Z real ad dc th book a))
    (gh_value_ordered Z real ad dc th b c)

include real ad dc th book in
theorem gh_value_entry (a : GhBookValue Z w R θ π n f) (b : GhBookValue Z w R θ π n g)
    (c : GhBookValue Z w R θ π m h) :
    GhPointclass Z w R θ (fun x => Rd_entry_d (f x) (g x) (h x)) :=
  gh_pc_congr Z (gh_value_member Z real ad dc th book (gh_value_ordered Z real ad dc th a b) c)
    (fun _ _ => (gh_ordered_entry Z _ _ _).symm)

#print axioms gh_upair_read
#print axioms gh_ordered_pair
#print axioms gh_ordered_entry
#print axioms gh_value_pair
#print axioms gh_value_ordered
#print axioms gh_value_triple
#print axioms gh_value_entry
end UltimateL.Intro.RankMarker
