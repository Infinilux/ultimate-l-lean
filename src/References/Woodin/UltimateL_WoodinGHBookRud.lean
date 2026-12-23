import UltimateL_WoodinGHBookProduct
import UltimateL_WoodinGHBookFiber
import UltimateL_WoodinGHBookTriple

/-! A uniform bound on the depth of a single rudimentary operation. The parameters are arbitrary names from the original transitive range. -/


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

include real ad dc th book a b' c in
set_option maxHeartbeats 2500000 in
theorem gh_value_rd (op : Rd_sym)
    (law : ∀ x, Fn0_d w w x → Rd_fun_d op (f x) (g x) (h x) (u x)) :
    GhBookValue Z w R θ π 5 u := by
  cases op with
  | pair =>
    apply gh_value_lift Z real ad dc th book _ (by decide : 1 ≤ 5)
    apply gh_value_congr Z (gh_value_pair Z real ad dc th a b')
    exact fun x xf => rd_fun_unique_l Z.1 (k := .pair)
      (gh_upair_read Z _ _) (law x xf)
  | opair =>
    apply gh_value_lift Z real ad dc th book _ (by decide : 2 ≤ 5)
    apply gh_value_congr Z (gh_value_ordered Z real ad dc th a b')
    exact fun x xf => rd_fun_unique_l Z.1 (rd_opair_value_l Z.1
      (gh_ordered_pair Z _ _)) (law x xf)
  | triple =>
    apply gh_value_lift Z real ad dc th book _ (by decide : 4 ≤ 5)
    apply gh_value_congr Z (gh_value_triple Z real ad dc th book a b' c)
    exact fun x xf => rd_fun_unique_l Z.1 (rd_triple_value_l Z.1
      ⟨_,gh_ordered_pair Z _ _,gh_ordered_pair Z _ _⟩) (law x xf)
  | diff =>
    apply gh_value_lift Z real ad dc th book _ (by decide : 1 ≤ 5)
    exact gh_value_difference Z real ad dc th book a b' (fun x xf => law x xf)
  | prod =>
    apply gh_value_lift Z real ad dc th book _ (by decide : 3 ≤ 5)
    exact gh_value_prod Z real ad dc th book a b' (fun x xf => law x xf)
  | mid =>
    exact gh_value_mid Z real ad dc th book a b' (fun x xf => law x xf)
  | last =>
    exact gh_value_last Z real ad dc th book a b' (fun x xf => law x xf)
  | union =>
    apply gh_value_lift Z real ad dc th book _ (by decide : 1 ≤ 5)
    exact gh_value_big_union Z real ad dc th book a (fun x xf => law x xf)
  | range =>
    apply gh_value_lift Z real ad dc th book _ (by decide : 1 ≤ 5)
    exact gh_value_range Z real ad dc th book a (fun x xf => law x xf)
  | mem =>
    apply gh_value_lift Z real ad dc th book _ (by decide : 3 ≤ 5)
    exact gh_value_membership Z real ad dc th book a (fun x xf => law x xf)
  | fibers =>
    apply gh_value_lift Z real ad dc th book _ (by decide : 2 ≤ 5)
    exact gh_value_fibers Z real ad dc th book a b' (fun x xf => law x xf)
  | adj =>
    apply gh_value_lift Z real ad dc th book _ (by decide : 3 ≤ 5)
    exact gh_value_adj Z real ad dc th book a b' c (fun x xf => law x xf)
  | fiber =>
    apply gh_value_lift Z real ad dc th book _ (by decide : 1 ≤ 5)
    exact gh_value_fiber Z real ad dc th book a b' (fun x xf => law x xf)

include real ad dc th book a b' c in
theorem gh_value_apply_rd (op : Rd_sym) :
    GhBookValue Z w R θ π 5 (fun x => ghRd Z op (f x) (g x) (h x)) :=
  gh_value_rd Z real ad dc th book a b' c op (fun _ _ => gh_rd_read Z op _ _ _)

#print axioms gh_value_rd
#print axioms gh_value_apply_rd
end UltimateL.Intro.RankMarker
