import UltimateL_WoodinGHMoveConflict

/-! The two incompatible answers live on genuinely countable
transitive carriers, with one carrier elementary in the given structure.
No size constraint is imposed on the original ordinal. -/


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


variable {I : M.Domain} (φ : Formula 1 2) (cl : φ.FreeClosed)
    (gap : GhIndexedGap Z w R θ I x f g)

include cl gap in
set_option maxHeartbeats 1600000 in
theorem gh_move_split (tx : M.TransitiveSet X) (wx : M.mem w X)
    (oq : M.IsOrdinal q) (point : GhMovePoint (M:=M) φ X q x)
    (od : M.IsOrdinal δ) (sd : M.CardinalLessOrEqual J δ w) (dq : M.MemberSubset δ q) :
    ∃ A B j r C y p, GhHullMap Z w X A B j ∧ M.mem w A ∧ M.mem x A ∧
      M.mem r B ∧ Rd_entry_d r q j ∧ M.IsOrdinal r ∧ M.MemberSubset r q ∧
      M.CardinalLessOrEqual J r w ∧ M.MemberSubset δ r ∧ GhMovePoint (M:=M) φ B r x ∧
      M.TransitiveSet C ∧ M.CardinalLessOrEqual J C w ∧ M.mem w C ∧
      M.mem y R ∧ GhMovePoint (M:=M) φ C r y ∧ y ≠ x ∧ M.mem p y ∧ ¬ M.mem p x := by
  have xh := (gh_counted_omega_reals Z gap.real.1).2 x
    (fn0_of_function_l K ((gap.real.2 x).mp gap.xr))
  obtain ⟨A,B,j,r,h,wa,xa,rb,rq,ord,le,sr,dr,hit⟩ :=
    gh_move_point Z gap.real.1 gap.dc φ cl tx wx xh oq point od sd dq
  obtain ⟨D,y,p,td,wd,yr,read,py,px⟩ := gh_move_conflict Z φ cl gap ord sr h.1 (h.2.2.1 w wa) hit
  obtain ⟨H,C,k,m,wh,_,_,_,out⟩ := gh_move_shrink Z gap.real.1 gap.dc φ cl
    gap.real ord sr td wd yr read
  exact ⟨A,B,j,r,C,y,p,h,wa,xa,rb,rq,ord,le,sr,dr,hit,m.1,m.2.1,m.2.2.1 w wh,yr,out,
    fun eq => px (eq ▸ py),py,px⟩

#print axioms gh_move_split
end UltimateL.Intro.RankMarker
