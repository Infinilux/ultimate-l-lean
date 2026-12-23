import UltimateL_WoodinGHMovingTest

/-! Keep the uncollapse of the new code to the original ordinal long
enough to extend the very same second reply. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

include hw dc in
set_option maxHeartbeats 3000000 in
theorem gh_moving_extend (param : GhRichParam (M:=M) false w q w)
    (tt : M.TransitiveSet T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (old : GhHullMap Z w T A B j) (ta : M.TransitiveSet A)
    (aa : M.mem a A) (wa : M.mem w A) (xa : M.mem x A)
    (rb : M.mem r B) (ord : M.IsOrdinal r) (rq : Rd_entry_d r q j) :
    GhMovingMore Z w x a B r := by
  intro b bh
  have hb := gh_counted_subset Z hw old.1 old.2.1 (show M.MemberSubset B B from fun _ => id)
  obtain ⟨U,tu,su,bu,ub⟩ := gh_hull_support Z hw hb bh
  have ut := inside U (gh_counted_subset Z hw tu su (fun _ => id))
  obtain ⟨C,k,f,fresh,elem,comm⟩ := gh_echo_growth Z hw dc tt tu ⟨B,bu⟩ (tt U ut) su old
  obtain ⟨d,R,e,S,mb,mc,h⟩ := elem
  have elem' : GhEchoElem Z w B C f := ⟨d,R,e,S,mb,mc,h⟩
  have fix z (za : M.mem z A) := gh_echo_fix Z old fresh elem' comm za
    (tu B bu z (old.2.2.1 z za))
  have bc := fresh.2.2.1 B bu
  obtain ⟨s,sc,rs⟩ := h.1.1.2.2 r rb
  have os := h.ordinal_l Z hw old.1 fresh.1 mb mc rs ord
  obtain ⟨v,P,t,Q,cc,mt,g⟩ := fresh.2.2.2.2
  obtain ⟨z,_,sz⟩ := g.1.1.2.2 s sc
  have ij := gh_echo_elem_inj Z (show GhEchoElem Z w B T j from old.2.2.2.2)
  obtain rfl := ij.1.1.2 r q z rq (comm r s z rs sz)
  have wu := tu B bu w (old.2.2.1 w wa)
  have xu := tu B bu x (old.2.2.1 x xa)
  refine ⟨C,s,f,gh_counted_subset Z hw fresh.1 fresh.2.1 (fun _ => id),
    gh_echo_graph Z hw fresh.1 fresh.2.1 (fresh.1 B bc) h.1.1,
    ⟨fresh.1,bc,fresh.2.2.1 b ub,os,?_,elem',rs,fix x xa,fix w wa,fix a aa,
      fun z za => fix z (ta a aa z za)⟩,
    fun _ dh => gh_echo_extend Z hw dc false param tt inside fresh tu ub wu wu xu sc os sz dh⟩
  change ∀ z, Kh_counted_d w z → M.IsOrdinal z → M.mem z q at param
  have below z (zu : M.mem z U) (oz : M.IsOrdinal z) : M.mem z s :=
    (g.member_l J Z hw cc mt (fresh.2.2.2.1 z zu) sz).mpr
      (param z (gh_counted_subset Z hw tu su (tu z zu)) oz)
  exact ⟨below r (tu B bu r rb) ord,fun z zb => below z (tu b ub z zb)⟩

def GhMovingAt (w x r a B : M.Domain) : Prop :=
  Kh_counted_d w B ∧ GhEchoRoot (M:=M) ghMoveRud true w w w w a w ∧
    GhEchoRoot (M:=M) φ false w x r a B r ∧ GhMovingMore Z w x a B r

include hw dc cl in
set_option maxHeartbeats 2700000 in
theorem gh_moving_source (oq : M.IsOrdinal q) (param : GhRichParam (M:=M) false w q w)
    (tt : M.TransitiveSet T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (xh : Kh_counted_d w x) (point : GhMovePoint (M:=M) (ghRichOriginal φ) T q x)
    (dh : Kh_counted_d w d) :
    ∃ a B j r, M.mem d a ∧ GhHullMap Z w T a B j ∧ Rd_entry_d r q j ∧ Rd_entry_d x x j ∧
      GhMovingAt Z (ghRichOriginal φ) w x r a B := by
  have closed : (ghRichOriginal φ).FreeClosed := ⟨gh_move_rud_closed,decode_closed,cl⟩
  have wh := (gh_counted_omega_reals Z hw).1
  obtain ⟨a,_,ah,⟨ta,da,wa,_,_,hit⟩,_⟩ :=
    gh_echo_trial Z hw dc _ closed false tt inside xh wh oq param point d dh
  have ra := ((gh_move_with_rud Z (.conj decode φ) ta).mp hit).1
  have base : GhEchoRoot (M:=M) ghMoveRud true w w w w a w :=
    ⟨ta,wa,wa,hw.isOrdinal K,rfl,wa,wa,(gh_move_rud_read Z ta _ _).mpr ra⟩
  obtain ⟨A,B,j,r,h,aa,_,wu,xa,tu,rb,rq,ord,_,trace,ok⟩ :=
    gh_rich_hull Z hw dc _ closed tt inside xh wh ah oq point
  have ab := h.2.2.1 a aa
  have map : GhHullMap Z w T a B j :=
    ⟨h.1,h.2.1,h.1 _ ab,fun z za => h.2.2.2.1 z (tu a aa z za),h.2.2.2.2⟩
  refine ⟨a,B,j,r,da,map,rq,h.2.2.2.1 _ xa,gh_counted_subset Z hw h.1 h.2.1 (fun _ => id),
    base,⟨h.1,ab,h.2.2.1 w wu,ord,?_,ok⟩,
    gh_moving_extend Z hw dc param tt inside h tu aa wu xa rb ord rq⟩
  change ∀ z, Kh_counted_d w z → M.IsOrdinal z → M.mem z q at param
  exact fun z za oz => (trace z (tu a aa z za)).mpr (param z (gh_hc_trans a ah z za) oz)

#print axioms gh_moving_extend
#print axioms gh_moving_source
end UltimateL.Intro.RankMarker
