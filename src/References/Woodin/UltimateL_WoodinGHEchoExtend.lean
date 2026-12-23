import UltimateL_WoodinGHEchoArrow

/-! The second challenge may be chosen after seeing the entire
first collapse. A large ordinal must move strictly on the second map. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

include hw dc in
set_option maxHeartbeats 2800000 in
theorem gh_echo_extend (fixed : Bool) (param : GhRichParam (M:=M) fixed w q c)
    (tt : M.TransitiveSet T) (inside : ∀ z, Kh_counted_d w z → M.mem z T)
    (old : GhHullMap Z w T A B j) (ta : M.TransitiveSet A)
    (aa : M.mem a A) (ca : M.mem c A) (wa : M.mem w A) (xa : M.mem x A)
    (rb : M.mem r B) (ord : M.IsOrdinal r) (rq : Rd_entry_d r q j) (bh : Kh_counted_d w b) :
    ∃ C s f, Kh_counted_d w C ∧ Kh_counted_d w f ∧
      GhEchoArrow Z fixed w x a B r b C s f := by
  have hb := gh_counted_subset Z hw old.1 old.2.1 (show M.MemberSubset B B from fun _ => id)
  obtain ⟨U,tu,su,bu,ub⟩ := gh_hull_support Z hw hb bh
  have ut := inside U (gh_counted_subset Z hw tu su (fun _ => id))
  obtain ⟨C,k,f,fresh,elem,comm⟩ :=
    gh_echo_growth Z hw dc tt tu ⟨B,bu⟩ (tt U ut) su old
  obtain ⟨d,R,e,S,mb,mc,h⟩ := elem
  have elem' : GhEchoElem Z w B C f := ⟨d,R,e,S,mb,mc,h⟩
  have fix z (za : M.mem z A) := gh_echo_fix Z old fresh elem' comm za
    (tu B bu z (old.2.2.1 z za))
  have bc := fresh.2.2.1 B bu
  obtain ⟨s,sc,rs⟩ := h.1.1.2.2 r rb
  have os := h.ordinal_l Z hw old.1 fresh.1 mb mc rs ord
  refine ⟨C,s,f,gh_counted_subset Z hw fresh.1 fresh.2.1 (fun _ => id),
    gh_echo_graph Z hw fresh.1 fresh.2.1 (fresh.1 B bc) h.1.1,
    fresh.1,bc,fresh.2.2.1 b ub,os,?_,elem',rs,fix x xa,fix w wa,fix a aa,
    fun z za => fix z (ta a aa z za)⟩
  obtain ⟨v,P,t,Q,cc,mt,g⟩ := fresh.2.2.2.2
  obtain ⟨z,_,sz⟩ := g.1.1.2.2 s sc
  have ij := gh_echo_elem_inj Z (show GhEchoElem Z w B T j from old.2.2.2.2)
  obtain rfl := ij.1.1.2 r q z rq (comm r s z rs sz)
  cases fixed
  · change ∀ z, Kh_counted_d w z → M.IsOrdinal z → M.mem z q at param
    have below z (zu : M.mem z U) (oz : M.IsOrdinal z) : M.mem z s :=
      (g.member_l J Z hw cc mt (fresh.2.2.2.1 z zu) sz).mpr
        (param z (gh_counted_subset Z hw tu su (tu z zu)) oz)
    exact ⟨below r (tu B bu r rb) ord,fun z zb => below z (tu b ub z zb)⟩
  change q = c at param
  subst c
  have eq := ij.2 r q q rq (old.2.2.2.1 q ca)
  subst r
  exact g.1.2 s q q sz (fresh.2.2.2.1 q (tu B bu q rb))

#print axioms gh_echo_extend
end UltimateL.Intro.RankMarker
