import UltimateL_WoodinGHMartinStrategyFeedback
import UltimateL_WoodinGHMartinBallotTower
import UltimateL_WoodinGHMartinSecondResponse

/-! The two disjoint digit lanes. The right lane is strictly delayed
in the inner amalgamation, so the second play can be fed back into
the first without an additional choice of a run. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I e B δ Q H T G P Y σ E O N L U X V W A D F n m a b c s t u v x y z f g h r k i j : M.Domain}

set_predicate GhMSWeave / ghMSWeave_m (w L D x v y) in M :=
  ⟪∀ i ∈ w, ∀ d, rd_entry0_sat_l(i,d,y) ↔ GhMSLaneRead(L,D,x,v,i,d)⟫

structure GhMSLanes (w L D : M.Domain) : Prop where
  left : M.IsSetInjectionFromTo J L w w
  right : M.IsSetInjectionFromTo J D w w
  disjoint : ∀ k l i, Rd_entry_d k i L → ¬ Rd_entry_d l i D
  cover : ∀ i, M.mem i w → ∃ k, Rd_entry_d k i L ∨ Rd_entry_d k i D
  first : ∀ k i, Rd_entry_d k i L → M.MemberSubset k i
  second : ∀ k i, Rd_entry_d k i D → M.mem k i

theorem gh_martin_weave (real : Baire_d J w R) (lanes : GhMSLanes Z w L D)
    (xr : M.mem x R) (vr : M.mem v R) :
    ∃ y, M.mem y R ∧ GhMSWeave (M:=M) w L D x v y := by
  obtainₛ (point) y,yf,yr := ⟪i ∈ w ↦ d ∈ w | GhMSLaneRead(L,D,x,v,i,d)⟫ using J
  case value =>
    intro i iw
    obtain ⟨k,ki|ki⟩ := lanes.cover i iw
    · obtain ⟨d,dw,kd⟩ := ((real.2 x).mp xr).2.2 k (lanes.left.1.input_mem_of_pairMember ki)
      refine ⟨d,dw,.inl ⟨k,ki,kd⟩,?_⟩
      rintro b (⟨k',ki',kb⟩|⟨k',ki',_⟩)
      · obtain rfl := lanes.left.2 _ _ _ ki ki'
        exact ((real.2 x).mp xr).1.2 _ _ _ kd kb
      · exact (lanes.disjoint _ _ _ ki ki').elim
    · obtain ⟨d,dw,kd⟩ := ((real.2 v).mp vr).2.2 k (lanes.right.1.input_mem_of_pairMember ki)
      refine ⟨d,dw,.inr ⟨k,ki,kd⟩,?_⟩
      rintro b (⟨k',ki',_⟩|⟨k',ki',kb⟩)
      · exact (lanes.disjoint _ _ _ ki' ki).elim
      · obtain rfl := lanes.right.2 _ _ _ ki ki'
        exact ((real.2 v).mp vr).1.2 _ _ _ kd kb
  exact ⟨y,(real.2 y).mpr yf,fun i iw d => (yr i d).trans (and_iff_right iw)⟩

theorem gh_martin_weave_unique (real : Baire_d J w R) (yr : M.mem y R) (zr : M.mem z R)
    (one : GhMSWeave (M:=M) w L D x v y) (two : GhMSWeave (M:=M) w L D x v z) : y = z := by
  have fy := (real.2 y).mp yr
  have fz := (real.2 z).mp zr
  apply Fn0_d.ext_l Z.1 (fn0_of_function_l K fy) (fn0_of_function_l K fz)
  intro i iw
  obtain ⟨d,_,id'⟩ := fy.2.2 i iw
  exact ⟨d,id',(two i iw d).mpr ((one i iw d).mp id')⟩

theorem gh_martin_weave_step {p q x' v' y' : M.Domain}
    (hw : M.IsOmega w) (lanes : GhMSLanes Z w L D)
    (pw : M.mem p w) (qw : M.mem q w) (qp : M.SuccessorOf q p)
    (a : GhMSWeave (M:=M) w L D x v y) (b : GhMSWeave (M:=M) w L D x' v' y')
    (near : Initial (M:=M) q x x') (old : Initial (M:=M) p v v') :
    Initial (M:=M) q y y' := by
  intro i iq d id'
  have iw := hw.transitive K q qw i iq
  apply (b i iw d).mpr
  rcases (a i iw d).mp id' with ⟨k,ki,kd⟩|⟨k,ki,kd⟩
  · refine .inl ⟨k,ki,near k ?_ d kd⟩
    have kw := lanes.left.1.input_mem_of_pairMember ki
    rcases (hw.isOrdinal K).compare_eq_l Z.1 kw iw with eq|lt|gt
    · exact eq.symm ▸ iq
    · exact ((hw.isOrdinal K).mem qw).transitive i iq k lt
    · exact (KP.mem_irrefl_d K i (lanes.first k i ki i gt)).elim
  · refine .inr ⟨k,ki,old k ?_ d kd⟩
    have lt := lanes.second _ _ ki
    rcases (qp i).mp iq with ip|eq
    · exact ((hw.isOrdinal K).mem pw).transitive i ip k lt
    · exact (eq k).mp lt

def GhMSReplyMap (w R f : M.Domain) : Prop :=
  Fn0_d R R f ∧ ∀ n x x' y y', M.mem n w → Rd_entry_d x y f → Rd_entry_d x' y' f →
    Initial (M:=M) n x x' → Initial (M:=M) n y y'

#print axioms gh_martin_weave
#print axioms gh_martin_weave_unique
#print axioms gh_martin_weave_step
end UltimateL.Intro.RankMarker
