import UltimateL_WoodinGHPointQuantifiers

/-! Strict order, successor and fixed-position lookup for natural variables. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax
variable {w R θ P I F E D G U L A B p q d κ x y z f g a b s t n i j N : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    {h k : M.Domain → Prop} {l r : M.Domain → M.Domain}
    (index : Fseq_space_d J w w I)
variable {m v u c e o X H T V W : M.Domain} (np : Npair_d J w N)
    (zero : ∀ d, ¬ M.mem d z) (zw : M.mem z w)
variable {α β γ δ ε : M.Domain → M.Domain}
    (coord : GhCoordinates (M := M) w l r)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (r x))
    (top : GhPointclass Z w R θ (fun _ => True))

variable {δ₀ : M.Domain → M.Domain} (out : ∀ x, Fn0_d w w x → Rd_entry_d z (δ₀ x) x)

include real ad dc th zw top out in
theorem gh_pc_digit_relation {rel : M.Domain → M.Domain → Prop}
    (read : ∀ i j, Rd_entry_d i j H ↔ M.mem i w ∧ M.mem j w ∧ rel i j)
    (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β) :
    GhPointclass Z w R θ (fun x => rel (δ₀ (α x)) (δ₀ (β x))) := by
  apply gh_pc_congr Z (gh_pc_head Z real ad dc th top na nb z H zw)
  intro x xf
  have a := na.2.2 x xf
  have b := nb.2.2 x xf
  have i := (a.bound_l (out _ a)).2
  have j := (b.bound_l (out _ b)).2
  refine ⟨?_,fun h => ⟨_,i,_,j,out _ a,out _ b,(read _ _).mpr ⟨i,j,h⟩⟩⟩
  rintro ⟨_,_,_,_,at',bt,ok⟩
  rw [gh_digit_eq Z out a at',gh_digit_eq Z out b bt]
  exact ((read _ _).mp ok).2.2

include real ad dc th zw top out in
theorem gh_pc_less (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β) :
    GhPointclass Z w R θ (fun x => M.mem (δ₀ (α x)) (δ₀ (β x))) := by
  obtainₛ H,_rel,read := ⟪i,j ∈ w | i ∈ j⟫ using J
  exact gh_pc_digit_relation Z real ad dc th zw top out read na nb

include real ad dc th zw top out in
theorem gh_pc_successor (na : GhRealName (M := M) w α) (nb : GhRealName (M := M) w β) :
    GhPointclass Z w R θ (fun x => M.SuccessorOf (δ₀ (α x)) (δ₀ (β x))) := by
  obtainₛ H,_rel,read := ⟪i,j ∈ w | Formula.satisfies_isSuccessor_iff(i,j)⟫ using J
  exact gh_pc_digit_relation Z real ad dc th zw top out read na nb

include real ad dc th np zw top in
theorem gh_pc_start (na : GhRealName (M := M) w α) (ng : GhRealName (M := M) w γ) :
    GhPointclass Z w R θ (fun x => GhUnpack Z w N (α x) z (γ x)) := by
  obtain ⟨G,_,a⟩ := na.1
  obtain ⟨U,_,c⟩ := ng.1
  obtainₛ A,law := ⟪x ∈ R | ∃ v q, rd_entry0_sat_l(x,v,G) ∧ rd_entry0_sat_l(x,q,U) ∧
    GhUnpack(w,N,v,z,q)⟫ using J
  refine gh_pc_closed Z real ad dc th top (A := A) ?_ ?_
  · intro x xf
    refine (law x).trans ⟨?_,fun h => ⟨(real.2 x).mpr (fn0_function_l K xf),α x,γ x,
      (a x xf _).mpr rfl,(c x xf _).mpr rfl,h⟩⟩
    rintro ⟨_,v,q,xv,xq,h⟩
    obtain rfl := (a x xf v).mp xv
    obtain rfl := (c x xf q).mp xq
    exact h
  · intro x xf lim i iw j jw
    obtain ⟨t,tw,p⟩ := np_total_l J np zw iw
    obtain ⟨m,mw,src⟩ := gh_named_digit Z real na xf tw
    obtain ⟨e,ew,res⟩ := gh_named_digit Z real ng xf iw
    obtain ⟨k,kw,mk,ek⟩ := gh_max_nat Z (real.1.isOrdinal K) mw ew
    obtain ⟨y,yf,near,read⟩ := lim k kw
    have row v : (∃ t', M.mem t' w ∧ Np_d J N z i t' ∧ Rd_entry_d t' j v) ↔ Rd_entry_d t j v := by
      refine ⟨?_,fun a => ⟨t,tw,p,a⟩⟩
      rintro ⟨_,_,q,a⟩
      exact (np_unique_l J np q p) ▸ a
    exact (res y yf (gh_near_down ek near) j).trans ((read i iw j jw).trans
      ((row _).trans ((src y yf (gh_near_down mk near) j).symm.trans (row _).symm)))

#print axioms gh_pc_digit_relation
#print axioms gh_pc_less
#print axioms gh_pc_successor
#print axioms gh_pc_start
end UltimateL.Intro.RankMarker
