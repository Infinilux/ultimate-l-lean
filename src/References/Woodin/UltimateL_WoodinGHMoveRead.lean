import UltimateL_WoodinGHMoveHull

/-! A moving ordinal parameter and a fixed real. Arbitrary closed formulas
are read in the same transitive collapse using the preimage of the ordinal. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {D E H R U V L G P Q Y' o p q t f g h i j k l s u v x y z F' μ : M.Domain}

variable {A Z' c d n m N W r α θ : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)
variable {δ β γ Ω Z₀ d' l' u' v' : M.Domain}

def GhMovePoint (φ : Formula 1 2) (X q x : M.Domain) : Prop :=
  ∃ qx : M.mem q X, ∃ xx : M.mem x X,
    let N := rt_model_l X ⟨⟨x,xx⟩⟩
    let a : N.Domain := ⟨x,xx⟩
    let b : N.Domain := ⟨q,qx⟩
    Formula.satisfies (⟨Fin.cases a (fun _ => b),fun _ => b⟩ : Env N 2) φ

variable (φ : Formula 1 2) (cl : φ.FreeClosed)

include hw cl in
theorem gh_move_read (h : GhHullMap Z w X A B j)
    (xa : M.mem x A) (rb : M.mem r B) (rq : Rd_entry_d r q j)
    (point : GhMovePoint (M:=M) φ X q x) : GhMovePoint (M:=M) φ B r x := by
  obtain ⟨qx,xx,hit⟩ := point
  have xb := h.2.2.1 x xa
  let nb : Nonempty {y // M.mem y B} := ⟨⟨x,xb⟩⟩
  let nx : Nonempty {y // M.mem y X} := ⟨⟨x,xx⟩⟩
  let η : Env (rt_model_l B nb) 2 := ⟨Fin.cases ⟨x,xb⟩ (fun _ => ⟨r,rb⟩),fun _ => ⟨r,rb⟩⟩
  let ρ : Env (rt_model_l X nx) 2 := ⟨Fin.cases ⟨x,xx⟩ (fun _ => ⟨q,qx⟩),fun _ => ⟨q,qx⟩⟩
  exact ⟨rb,xb,(gh_hull_agree Z hw h nb nx φ cl η ρ
    (Fin.cases (h.2.2.2.1 x xa) (fun _ => rq))).mpr hit⟩

include hw dc cl in
set_option maxHeartbeats 2000000 in
theorem gh_move_point (tx : M.TransitiveSet X) (wx : M.mem w X)
    (xh : Kh_counted_d w x) (oq : M.IsOrdinal q) (point : GhMovePoint (M:=M) φ X q x)
    (od : M.IsOrdinal δ) (sd : M.CardinalLessOrEqual J δ w) (dq : M.MemberSubset δ q) :
    ∃ A B j r, GhHullMap Z w X A B j ∧ M.mem w A ∧ M.mem x A ∧
      M.mem r B ∧ Rd_entry_d r q j ∧ M.IsOrdinal r ∧ M.MemberSubset r q ∧
      M.CardinalLessOrEqual J r w ∧ M.MemberSubset δ r ∧ GhMovePoint (M:=M) φ B r x := by
  have qx := point.choose
  have xx := point.choose_spec.choose
  have dx : M.MemberSubset δ X := fun y h => tx q qx y (dq y h)
  obtain ⟨A,ta,ax,sa,xa,da⟩ := gh_move_support Z hw tx xx xh od sd dx
  obtain ⟨C,tc,cx,sc,wc,_⟩ := gh_move_support Z hw tx wx (gh_counted_omega_reals Z hw).1 od sd dx
  obtainₛ D,join := ⟪A ∪ C⟫
  have td : M.TransitiveSet D := fun y yd z zy => (join z).mpr
    (((join y).mp yd).imp (fun h => ta y h z zy) (fun h => tc y h z zy))
  have sub : M.MemberSubset D X := fun y yd => ((join y).mp yd).elim (ax y) (cx y)
  obtain ⟨B,j,r,h,rb,rq,ord,le,small,agree⟩ := gh_move_hull Z hw dc tx td sub
    (ZF.countable_union_two_l J Z hw sa sc join) oq qx
  have xd := (join x).mpr (.inl xa)
  exact ⟨D,B,j,r,h,(join w).mpr (.inr wc),xd,rb,rq,ord,le,small,
    fun y yd => (agree y ((join y).mpr (.inl (da y yd)))).mpr (dq y yd),
    gh_move_read Z hw φ cl h xd rb rq point⟩

#print axioms gh_move_read
#print axioms gh_move_point
end UltimateL.Intro.RankMarker
