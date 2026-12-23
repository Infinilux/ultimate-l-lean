import UltimateL_WoodinGHBookChoice
import UltimateL_WoodinGHSliceReads

/-! Read the fixed tags of the YesMetaZFC proof code language. Zero and all unused tags retain the first argument. -/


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

set_predicate GhPick / ghPick_m (i a b c y) in M using Z.1, K :=
  ⟪(⋁ˡ k ∈ rd_menu_l, num0_sat_l[pc_tag_l k] (i) ∧ rd_graph_sat_l[k] (a,b,c,y)) ∨
    ((¬ (⋁ˡ k ∈ rd_menu_l, num0_sat_l[pc_tag_l k] (i))) ∧
       Formula.satisfies_extensionalEq_iff_eq(y,a))⟫

theorem gh_pick_iff : GhPick (M := M) i a b c y ↔
    (∃ k, Num_d (pc_tag_l k) i ∧ Rd_fun_d k a b c y) ∨
    ((¬ ∃ k, Num_d (pc_tag_l k) i) ∧ y = a) := by
  unfold GhPick
  exact or_congr
    ⟨fun ⟨k,_,h⟩ => ⟨k,h⟩,fun ⟨k,h⟩ => ⟨k,rd_menu_mem_l k,h⟩⟩
    (and_congr (not_congr ⟨fun ⟨k,_,h⟩ => ⟨k,h⟩,fun ⟨k,h⟩ => ⟨k,rd_menu_mem_l k,h⟩⟩)
      Iff.rfl)

include Z in
theorem gh_pick_exists (i a b c : M.Domain) : ∃ y, GhPick (M := M) i a b c y := by
  by_cases tag : ∃ k, Num_d (pc_tag_l k) i
  · obtain ⟨k,hk⟩ := tag
    exact ⟨_,gh_pick_iff.mpr (.inl ⟨k,hk,gh_rd_read Z k a b c⟩)⟩
  exact ⟨a,gh_pick_iff.mpr (.inr ⟨tag,rfl⟩)⟩

include Z in
theorem gh_pick_unique (h : GhPick (M := M) i a b c x) (g : GhPick (M := M) i a b c y) :
    x = y := by
  rcases gh_pick_iff.mp h with ⟨k,ki,h⟩ | ⟨none,rfl⟩ <;>
    rcases gh_pick_iff.mp g with ⟨m,mi,g⟩ | ⟨miss,eq⟩
  · obtain rfl := pc_tag_inj_l (num_injective_l K ki mi)
    exact rd_fun_unique_l Z.1 h g
  · exact (miss ⟨k,ki⟩).elim
  · exact (none ⟨m,mi⟩).elim
  · exact eq.symm

include Z ez in
theorem gh_pick_zero (a b c : M.Domain) : GhPick (M := M) e a b c a := by
  apply gh_pick_iff.mpr
  refine .inr ⟨?_,rfl⟩
  rintro ⟨k,kn⟩
  exact Nat.ne_of_gt (pc_tag_pos_l k) (num_injective_l K kn ez)

include real ad dc th top in
theorem gh_pc_menu {test : Rd_sym → M.Domain → Prop}
    (all : ∀ k, GhPointclass Z w R θ (test k)) :
    GhPointclass Z w R θ (fun x => ∃ k, test k x) := by
  have aux (ops : List Rd_sym) : GhPointclass Z w R θ (fun x => ∃ k, k ∈ ops ∧ test k x) := by
    induction ops with
    | nil =>
      apply gh_pc_congr Z (gh_pc_not Z real ad dc th top)
      intro x _
      simp
    | cons k ops ih =>
      apply gh_pc_congr Z (gh_pc_or Z real ad dc th (all k) ih)
      intro x _
      simp only [List.mem_cons,exists_eq_or_imp]
  exact gh_pc_congr Z (aux rd_menu_l) fun _ _ =>
    ⟨fun ⟨k,_,h⟩ => ⟨k,h⟩,fun ⟨k,h⟩ => ⟨k,rd_menu_mem_l k,h⟩⟩

include real ad dc th ew top in
theorem gh_pc_digit (name : GhRealName (M := M) w α) (d : M.Domain) :
    GhPointclass Z w R θ (fun x => Rd_entry_d e d (α x)) := by
  apply gh_pc_subst Z real ad dc th name (h := fun x => Rd_entry_d e d x)
  obtainₛ A,get := ⟪x ∈ R | rd_entry0_sat_l(e,d,x)⟫
  apply gh_pc_closed Z real ad dc th top (A := A)
  · exact fun x xf => (get x).trans (and_iff_right ((real.2 _).mpr (fn0_function_l K xf)))
  intro x xf lim
  obtain ⟨n,nw,h⟩ := gh_named_digit Z real (gh_real_id Z real) xf ew
  obtain ⟨v,vf,near,m⟩ := lim n nw
  exact (h v vf near d).mpr m

#print axioms gh_pick_iff
#print axioms gh_pick_exists
#print axioms gh_pick_unique
#print axioms gh_pick_zero
#print axioms gh_pc_menu
#print axioms gh_pc_digit
end UltimateL.Intro.RankMarker
