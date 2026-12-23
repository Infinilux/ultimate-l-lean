import UltimateL_WoodinGHMovingPackedTest

/-! Choose the original arrow first, then a rival. The two actual graphs
start at the same r and end at the same s, on the same prescribed countable
ordinal challenge d. Both the initial and the final paired digit tests
therefore have identical syntax and identical arguments. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ I x f g r d a B : M.Domain}

set_option maxHeartbeats 7300000 in
theorem gh_moving_synchronized_digit (φ : Formula 1 2) (cl : φ.FreeClosed)
    (gap : GhIndexedGap Z w R θ I x f g) (wide : GhThinWide Z w R x)
    (first : GhMovingAt Z (ghRichOriginal φ) w x r a B) (od : M.IsOrdinal d)
    (dh : Kh_counted_d w d) :
    ∃ C s h, Kh_counted_d w C ∧ Kh_counted_d w h ∧ M.mem r s ∧ M.mem d C ∧
      GhEchoArrow Z false w x a B r d C s h ∧ GhEchoMore Z false w x d C s ∧
      ∀ L, M.CardinalLessOrEqual J L w →
        ∃ y a' B' C' h' n v p, M.mem y R ∧ ¬M.mem y L ∧ ¬Od_d y ∧ y ≠ x ∧
          GhMovingAt Z (ghRichOriginal φ) w y r a' B' ∧
          Kh_counted_d w C' ∧ Kh_counted_d w h' ∧ M.mem d C' ∧
          GhEchoArrow Z false w y a' B' r d C' s h' ∧ GhEchoMore Z false w y d C' s ∧
          M.mem n w ∧ M.mem v w ∧ KPair_d M p n v ∧ M.mem p x ∧ ¬ M.mem p y ∧
          Rd_entry_d p p h ∧ Rd_entry_d p p h' ∧
          GhMovePoint (M:=M) ghMovingDigit B r p ∧ ¬GhMovePoint (M:=M) ghMovingDigit B' r p ∧
          GhMovePoint (M:=M) ghMovingDigit C s p ∧ ¬GhMovePoint (M:=M) ghMovingDigit C' s p := by
  obtain ⟨C,s,h,ch,hh,ar,more⟩ := first.2.2.2 d dh
  have shift : M.mem r s ∧ _ := ar.2.2.2.2.1
  refine ⟨C,s,h,ch,hh,shift.1,ar.2.2.1,ar,more,?_⟩
  obtain ⟨H,space⟩ := gh_hc_exists Z gap.dc gap.real
  have ft := first.2.2.1
  have rh := gh_hc_trans B first.1 r ft.2.2.2.2.2.1
  have sh := gh_hc_trans C ch s
    ((gh_echo_elem_inj Z ar.2.2.2.2.2.1).1.output_mem_of_pairMember ar.2.2.2.2.2.2.1)
  obtain ⟨z,oz,zh,one⟩ := gh_hc_ordinal_pair Z gap.real gap.dc space ft.2.2.2.1 od rh dh
  obtain ⟨index,oi,ih,two⟩ := gh_hc_ordinal_pair Z gap.real gap.dc space oz ar.2.2.2.1 zh sh
  have cl' : (ghRichOriginal φ).FreeClosed := ⟨gh_move_rud_closed,decode_closed,cl⟩
  obtain ⟨e,empty⟩ := KP.exists_empty K
  let ψ := Kh_form_m.of_formula_l (ghMovingPackedTest (ghRichOriginal φ)) (gh_moving_packed_closed _ cl')
  have read y (yr : M.mem y R) := gh_moving_packed_read Z (e:=e) gap.real gap.dc space _ cl' one two yr
  have good : GhMovingPinned Z (ghRichOriginal φ) w x r d s := ⟨a,B,C,h,first,ch,hh,ar,more⟩
  intro L small
  obtain ⟨y,yr,out,non,ok⟩ := gh_path_wide Z gap.real gap.ad gap.dc empty ψ wide gap.xr oi ih
    ((read x gap.xr).mpr good) small
  obtain ⟨a',B',C',h',second,ch',hh',ar',more'⟩ := (read y yr).mp ok
  have ne : y ≠ x := fun eq => non (eq.symm ▸ gap.od)
  obtain ⟨n,v,p,nw,vw,pair,px,py,_,_,left,right,xkeep,ykeep⟩ :=
    gh_moving_two_source_digit Z gap.real gap.xr yr φ cl first second ne
  obtain ⟨pp,yes⟩ := xkeep d C s h ar
  obtain ⟨qq,no⟩ := ykeep d C' s h' ar'
  exact ⟨y,a',B',C',h',n,v,p,yr,out,non,ne,second,ch',hh',ar'.2.2.1,ar',more',
    nw,vw,pair,px,py,pp,qq,left,right,yes,no⟩

#print axioms gh_moving_synchronized_digit
end UltimateL.Intro.RankMarker
