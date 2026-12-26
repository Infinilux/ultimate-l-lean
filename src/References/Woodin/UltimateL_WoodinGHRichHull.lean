import UltimateL_WoodinGHRichTruth

/-! Lift an arbitrary HC challenge, the decoded real and a small
ordinal into the fixed part of one collapse. The moving ordinal keeps
its trace on the entire transitive support. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w T q c x a : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

include hw dc cl in
set_option maxHeartbeats 1900000 in
theorem gh_rich_hull (tt : M.TransitiveSet T)
    (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (xh : Kh_counted_d w x) (ch : Kh_counted_d w c) (ah : Kh_counted_d w a)
    (oq : M.IsOrdinal q) (point : GhMovePoint (M:=M) φ T q x) :
    ∃ A B j r, GhHullMap Z w T A B j ∧ M.mem a A ∧ M.mem c A ∧ M.mem w A ∧
      M.mem x A ∧ M.TransitiveSet A ∧ M.mem r B ∧ Rd_entry_d r q j ∧
      M.IsOrdinal r ∧ M.MemberSubset r q ∧ (∀ z, M.mem z A → (M.mem z r ↔ M.mem z q)) ∧
      GhMovePoint (M:=M) φ B r x := by
  obtain ⟨P,ph,pack⟩ := gh_hc_family Z hw (fun i : Fin 4 => [a,c,w,x].get i)
    (Fin.cases ah (Fin.cases ch (Fin.cases (gh_counted_omega_reals Z hw).1
      (Fin.cases xh (fun i => i.elim0)))))
  obtain ⟨A,ta,sa,pa,_⟩ := gh_hull_support Z hw ph ph
  have at' := inside A (gh_counted_subset Z hw ta sa (fun _ => id))
  have xa : M.mem x A := ta P pa x (pack 3)
  obtain ⟨B,j,r,h,rb,rq,ord,le,_,trace⟩ :=
    gh_move_hull Z hw dc tt ta (tt A at') sa oq point.choose
  exact ⟨A,B,j,r,h,ta P pa _ (pack 0),ta P pa _ (pack 1),ta P pa _ (pack 2),
    xa,ta,rb,rq,ord,le,trace,gh_move_read Z hw φ cl h xa rb rq point⟩

def GhRichParam (fixed : Bool) (w q c : M.Domain) : Prop :=
  if fixed then q = c else ∀ z, Kh_counted_d w z → M.IsOrdinal z → M.mem z q

include hw dc cl in
theorem gh_rich_lift (fixed : Bool) (tt : M.TransitiveSet T)
    (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (xh : Kh_counted_d w x) (ch : Kh_counted_d w c) (oq : M.IsOrdinal q)
    (param : GhRichParam (M:=M) fixed w q c) (point : GhMovePoint (M:=M) φ T q x) :
    GhRich (M:=M) φ fixed w x c := by
  intro a ah
  obtain ⟨A,B,j,r,h,aa,ca,wa,_,ta,_,_,ord,le,trace,ok⟩ :=
    gh_rich_hull Z hw dc φ cl tt inside xh ch ah oq point
  refine ⟨B,gh_counted_subset Z hw h.1 h.2.1 (fun _ => id),h.1,
    h.2.2.1 a aa,h.2.2.1 w wa,r,ord,?_,ok⟩
  cases fixed
  · change ∀ z, Kh_counted_d w z → M.IsOrdinal z → M.mem z q at param
    exact fun z za oz => (trace z (ta a aa z za)).mpr (param z (gh_hc_trans a ah z za) oz)
  change q = c at param
  subst c
  exact Z.1.eq_of_same_members r q fun z => ⟨le z,fun zq => (trace z (ta q ca z zq)).mpr zq⟩

#print axioms gh_rich_hull
#print axioms gh_rich_lift
end UltimateL.Intro.RankMarker
