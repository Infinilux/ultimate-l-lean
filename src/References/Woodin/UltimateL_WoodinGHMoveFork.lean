import UltimateL_WoodinGHMoveSplit
import UltimateL_WoodinGHMoveUnique

/-! A fixed ordinal code (possibly uncountable) can be collapsed
while preserving a specified closed test. Any indexed gap then forces
incompatible rank domains at one and the same countable height. -/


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

def GhMoveFork (T w R q x δ : M.Domain) : Prop :=
  ∃ A B j r C y p α X D Y E, GhHullMap Z w T A B j ∧ M.mem w A ∧ M.mem x A ∧
    M.mem r B ∧ Rd_entry_d r q j ∧ M.IsOrdinal r ∧ M.MemberSubset r q ∧
    M.CardinalLessOrEqual J r w ∧ M.MemberSubset δ r ∧
    M.TransitiveSet C ∧ M.CardinalLessOrEqual J C w ∧
    Rd_closed_d B ∧ Rd_closed_d C ∧ M.mem y R ∧ y ≠ x ∧ M.mem p y ∧ ¬ M.mem p x ∧
    GhMovePoint (M:=M) φ B r x ∧ GhMovePoint (M:=M) φ C r y ∧
    GhCutFrame Z B w r x α X D ∧ GhCutFrame Z C w r y α Y E ∧ X ≠ Y

theorem gh_move_pair_read :
    GhMovePoint (M:=M) (.conj decode φ) T q x ↔
      GhFixedHit (M:=M) T q x ∧ GhMovePoint (M:=M) φ T q x := by
  constructor
  · rintro ⟨qt,xt,ok⟩
    obtain ⟨a,b⟩ := (Formula.satisfies_conj_iff ..).mp ok
    exact ⟨⟨qt,xt,a⟩,qt,xt,b⟩
  rintro ⟨⟨qt,xt,a⟩,_,_,b⟩
  exact ⟨qt,xt,(Formula.satisfies_conj_iff ..).mpr ⟨a,b⟩⟩

include cl gap in
set_option maxHeartbeats 3000000 in
theorem gh_move_fork (tt : M.TransitiveSet T) (rt : Rd_closed_d T) (wt : M.mem w T)
    (fixed : GhFixedHit (M:=M) T q x) (test : GhMovePoint (M:=M) φ T q x)
    (od : M.IsOrdinal δ) (sd : M.CardinalLessOrEqual J δ w) (dq : M.MemberSubset δ q) :
    GhMoveFork Z φ T w R q x δ := by
  have oq : M.IsOrdinal q := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,k,_⟩ :=
      (gh_cut_frames Z tt rt gap.real.1 wt).mp fixed
    exact (oc_pair_types_l J Z (gh_pair_cert_ambient Z k)).2.2
  let ψ : Formula 1 2 := .conj decode φ
  have pair := (gh_move_pair_read φ).mpr ⟨fixed,test⟩
  obtain ⟨A,B,j,r,C,y,p,h,wa,xa,rb,rq,ord,le,sr,dr,left,tc,sc,wc,yr,right,ne,py,px⟩ :=
    gh_move_split Z (.conj ghMoveRud ψ) ⟨gh_move_rud_closed,decode_closed,cl⟩ gap tt wt oq
      ((gh_move_with_rud Z ψ tt).mpr ⟨rt,pair⟩) od sd dq
  obtain ⟨br,hb⟩ := (gh_move_with_rud Z ψ h.1).mp left
  obtain ⟨cr,hc⟩ := (gh_move_with_rud Z ψ tc).mp right
  obtain ⟨lb,bφ⟩ := (gh_move_pair_read φ).mp hb
  obtain ⟨lc,cφ⟩ := (gh_move_pair_read φ).mp hc
  obtain ⟨α,X,D,one⟩ := (gh_cut_frames Z h.1 br gap.real.1 (h.2.2.1 w wa)).mp lb
  obtain ⟨β,Y,E,two⟩ := (gh_cut_frames Z tc cr gap.real.1 wc).mp lc
  obtain rfl := gh_move_height Z one two
  refine ⟨A,B,j,r,C,y,p,α,X,D,Y,E,h,wa,xa,rb,rq,ord,le,sr,dr,tc,sc,br,cr,yr,ne,py,px,bφ,cφ,
    one,two,?_⟩
  rintro rfl
  exact ne (gh_move_unique Z gap.real.1 h.1 br tc cr one two)

#print axioms gh_move_pair_read
#print axioms gh_move_fork
end UltimateL.Intro.RankMarker
