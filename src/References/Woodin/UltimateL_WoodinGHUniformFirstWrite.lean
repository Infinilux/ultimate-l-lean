import UltimateL_WoodinGHHoldRivalFixedReply
import UltimateL_WoodinGHTruthPivotDeparture

/-! The original uniform bound need only cover the child, not its parent.
At the actual first departing write, a later rival cannot supply the literal
transported value from its original domain. No new rank or map is chosen. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w H B C Y T q x y α X Ab V E U D W P e m F k g R S Sx : M.Domain}
variable {r u v b s a c p l t h r₀ A cy Hy cx Hx : M.Domain}

private theorem child_range (hw : M.IsOmega w) (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (yh : Kh_counted_d w Y) (tc : M.TransitiveSet C) (cY : M.mem C Y)
    (wc : M.mem w C) (ac : M.mem a C) (pw : M.mem p w)
    (rival : GhCutFrame Z Y w q y α U D) (src : GhHoldTable Z Y w U D m F cy S Hy)
    (cut : GhHoldRivalUniform Z H w C Y q y U D S W P Sx m F r₀ A)
    (low : M.mem l r₀) (ad : M.mem a D) (rd : Rd_entry_d s c F) (op : Sop_d J 3 c p l)
    (no : ¬ Ssat_d J U S D F m s a) {t' h' : M.Domain} (put : Senv_update_d J a p t' h')
    (hp : M.mem h' P) (yes : Ssat_d J W Sx P F m l h') :
    ∀ z, M.mem z U → ¬ GhHoldRivalOffer Z H w C Y q y A z t' := by
  intro z zu off
  obtain ⟨N,nh,L,lh,tn,yn,an,oq,elem,hq,hy,fw,cc,fix,zt⟩ := off
  have step : GhEchoArrow Z true w y C Y q A N q L :=
    ⟨tn,yn,an,oq,rfl,elem,hq,hy,fw,cc,fix⟩
  have map : GhHullMap Z w N C Y L := ⟨ty,gh_thin_small Z hw yh,ty C cY,fix,elem⟩
  obtain ⟨wy,uy,ds,pr,_,ev⟩ := gh_hold_contents Z src
  have hit := (gh_cut_frames Z ty ry hw wy).mpr ⟨α,U,D,rival⟩
  let fml : Formula 1 2 := .conj ghMoveRud decode
  have cl : fml.FreeClosed := ⟨gh_move_rud_closed,decode_closed⟩
  have ok := (gh_move_with_rud Z decode ty).mpr ⟨ry,hit⟩
  have rn := ((gh_move_with_rud Z decode tn).mp (gh_echo_image Z hw _ cl true yh ty cY step ok)).1
  have stable := gh_move_stable Z ty ry wy uy ds
  obtain ⟨h₀,up,_⟩ := senv_update_exists_l J Z (stable a ad).1 pw zu
  have hd := (stable a ad).2 p pw z zu h₀ up
  obtain ⟨h₁,_,hh⟩ := (gh_echo_elem_inj Z elem).1.2.2 h₀ (ty D ds.1 h₀ hd)
  have lift := (gh_hold_update Z hw map ry tn rn (fix a ac) (fix p (tc w wc p pw)) zt hh).mp up
  obtain rfl := senv_update_unique_l J Z.1 lift put
  have offer : GhHoldRivalOffer Z H w C Y q y A h₀ h₁ :=
    ⟨N,nh,L,lh,tn,yn,an,oq,elem,hq,hy,fw,cc,fix,hh⟩
  exact no ((ssat_exists_l J Z pr ev rd op ad).mpr ⟨z,h₀,zu,up,(cut l low h₀ hd h₁ hp offer).mpr yes⟩)

set_option maxHeartbeats 7200000 in
theorem gh_uniform_first_write_escape (hw : M.IsOmega w)
    (orig : GhHullMap Z w T B C e) (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (rc : Rd_closed_d C)
    (yh : Kh_counted_d w Y) (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (cY : M.mem C Y) (ct : M.MemberSubset C T)
    (base : GhCutFrame Z B w q x α X Ab) (first : GhCutFrame Z C w q x α V E)
    (rival : GhCutFrame Z Y w q y α U D) (top : GhCutFrame Z T w q x α W P)
    (src : GhHoldTable Z Y w U D m F cy S Hy) (dst : GhHoldTable Z T w W P m F cx Sx Hx)
    (atV : GhTruthAt Z w q x α V U E D m F k g R S r u v b)
    (dep : GhTruthDepartureAt Z w V R E U S D F m k g B X Ab r u s a c p l t h)
    (cut : GhHoldRivalUniform Z H w C Y q y U D S W P Sx m F r₀ A)
    {z₁ z₂ : M.Domain} (off : GhHoldRivalOffer Z H w C Y q y A z₁ z₂) (low : M.mem l r₀) :
    GhRowSplit Z V R E U S D F m s a ∧
    GhRowSplit Z V R E U S D F m l h ∧ ¬ Ssat_d J W Sx P F m l h ∧
    ∃ t' h', Rd_entry_d t t' e ∧ Rd_entry_d h h' e ∧ M.mem t' W ∧
      Senv_update_d J a p t' h' ∧ M.mem h' P ∧ Ssat_d J W Sx P F m l h' ∧
      (∀ z, M.mem z U → ¬ GhHoldRivalOffer Z H w C Y q y A z t') ∧ ¬ M.mem t' C := by
  classical
  obtain ⟨sm,_,_,aA,tv,_,_,_,rd,op,pw,_,up,_,pre,edge,_⟩ := dep
  obtain ⟨tape,⟨_,_,_,_,smR,_,_,_⟩,_⟩ := atV
  obtain ⟨d,Sv,G,oldTab⟩ := gh_hold_table Z hw orig.1 rc first tape
  obtain ⟨_,vc,es,pr,smR',evR⟩ := gh_hold_contents Z oldTab
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 smR smR'
  obtain ⟨_,_,_,_,_,evS⟩ := gh_hold_contents Z src
  obtain ⟨_,_,_,_,_,evW⟩ := gh_hold_contents Z dst
  have vw := gh_hold_levels Z hw orig rc tt rt base first top
  have wb := (gh_hold_domain Z base).1
  have rows := gh_hold_transfer Z hw orig rc tt rt tb rb wb oldTab dst vw
  obtain ⟨vu,ed,_,_⟩ := gh_hold_nested Z orig.1 rc ty (ty C cY) first rival
  obtain ⟨vw',ep,_,_⟩ := gh_hold_nested Z orig.1 rc tt ct first top
  have ae := edge.2.1
  have lm := edge.2.2.1
  have he := edge.2.2.2.2.1
  have ac := orig.1 E es.1 a ae
  have fixA := orig.2.2.2.1 a (tb Ab (gh_hold_domain Z base).2.2.2.2.1 a aA)
  have same := (rows s sm a ae a fixA).2
  have ad := ed a ae
  have ap := ep a ae
  have hd := ed h he
  have hp := ep h he
  have lit := cut l low h hd h hp (gh_rival_offer_fixed_row Z (orig.1 E es.1 h he) off)
  have old := ssat_exists_l J Z pr evR rd op ae
  have mid := ssat_exists_l J Z pr evS rd op ad
  have glob := ssat_exists_l J Z pr evW rd op ap
  have signs := pre.2.2.2.2.2.1
  have ends := (gh_truth_follow Z pre edge).2.2.2.2.2.1
  have neg : ¬ Ssat_d J U S D F m l h := by
    intro hit
    have vyes := same.mpr (glob.mpr ⟨t,h,vw' t tv,up,lit.mp hit⟩)
    have uyes := mid.mpr ⟨t,h,vu t tv,up,hit⟩
    exact signs.elim (fun no => no.2 uyes) (fun no => no.2 vyes)
  have pos := (ends.resolve_right (fun z => neg z.1)).1
  have ps := old.mpr ⟨t,h,tv,up,pos⟩
  have ns := (signs.resolve_right (fun n => n.2 ps)).2
  obtain ⟨_,_,_,_,mc,mt,emb⟩ := orig.2.2.2.2
  obtain ⟨t',_,et⟩ := emb.1.1.2.2 t (orig.1 V vc t tv)
  obtain ⟨h',_,eh⟩ := emb.1.1.2.2 h (orig.1 E es.1 h he)
  have tw := (emb.member_l J Z hw mc mt et vw).mp tv
  have put := (gh_hold_update Z hw orig rc tt rt fixA (orig.2.2.2.1 p (tb w wb p pw)) et eh).mp up
  obtain ⟨h'p,sameChild⟩ := rows l lm h he h' eh
  have range := child_range Z hw ty ry yh orig.1 cY (gh_hold_domain Z first).1 ac pw rival src cut
    low ad rd op ns put h'p (sameChild.mp pos)
  refine ⟨⟨ps,ns⟩,⟨pos,neg⟩,fun v => neg (lit.mpr v),t',h',et,eh,tw,put,h'p,sameChild.mp pos,range,?_⟩
  intro tc
  obtain ⟨_,_,wt,rw,_⟩ := gh_hold_domain Z top
  have tv' := gh_rich_rank_up Z tt orig.1 wt vc rw (gh_hold_domain Z first).2.2.2.1 tw tc
  exact range t' (vu t' tv') (gh_rival_offer_fixed_row Z tc off)

#print axioms gh_uniform_first_write_escape
end UltimateL.Intro.RankMarker
