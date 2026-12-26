import UltimateL_WoodinGHFixedWriteResponse
import UltimateL_WoodinGHTruthEcho
import UltimateL_WoodinGHHoldPivotCopies

/-! A countable x-copy can itself be the next fixed-code rival challenge.
The later y-model then contains the entire x-copy. Thus the transported
write fits the new rival cut, without claiming its ambient image is HC.
The step below is strictly below the first departing parent, not below
the previously chosen terminal instruction. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w B C T q x α X A V E U D W P r u v b e m F k g R S : M.Domain}
variable {Y y s a c p l t h : M.Domain}

set_option maxHeartbeats 7000000 in
theorem gh_fixed_write_nested {N K₁ L U' D' : M.Domain} (hw : M.IsOmega w)
    (orig : GhHullMap Z w N B C e) (tn : M.TransitiveSet N) (rn : Rd_closed_d N)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (rc : Rd_closed_d C)
    (base : GhCutFrame Z B w q x α X A) (first : GhCutFrame Z C w q x α V E)
    (current : GhCutFrame Z N w q x α W P) (yn : M.mem Y N)
    (yh : Kh_counted_d w Y) (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (cy : M.mem C Y) (second : GhCutFrame Z Y w q y α U D)
    (arrow : GhEchoArrow Z true w y C Y q N K₁ q L) (rk : Rd_closed_d K₁)
    (next : GhCutFrame Z K₁ w q y α U' D')
    (atV : GhTruthAt Z w q x α V U E D m F k g R S r u v b)
    (dep : GhTruthDepartureAt Z w V R E U S D F m k g B X A r u s a c p l t h) :
    ∃ YN YK t' h', (∃ cx Hx, GhHoldTable Z N w W P m F cx YN Hx) ∧
      (∃ cy' Hy, GhHoldTable Z K₁ w U' D' m F cy' YK Hy) ∧ Rd_entry_d a a e ∧ Rd_entry_d t t' e ∧ Rd_entry_d h h' e ∧
      Senv_update_d J a p t' h' ∧ M.mem t' W ∧ M.mem t' U' ∧ M.mem h' P ∧ M.mem h' D' ∧
      GhTruthRows Z E U S D U' YK D' F m ∧ M.mem l s ∧
      GhDepartureCross Z w U' YK D' W YN P m F l a p t h t' h' := by
  classical
  obtain ⟨sm,_,_,aa,tv,_,_,_,rd,op,pw,ls,upd,_,before,edge,_⟩ := dep
  obtain ⟨tape,⟨_,_,_,_,smR,sn,_,_⟩,_⟩ := atV
  obtain ⟨c₀,R',G,src⟩ := gh_hold_table Z hw orig.1 rc first tape
  obtain ⟨c₁,YN,H,xTab⟩ := gh_hold_table Z hw tn rn current tape
  obtain ⟨c₂,S',H',c₃,YK,H₃,yTab,kTab,_,_,_,sameY⟩ :=
    gh_truth_echo_rows Z hw orig.1 rc yh ty ry cy arrow rk first second next tape
  obtain ⟨_,vc,es,pr,smR',evR⟩ := gh_hold_contents Z src
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 smR smR'
  obtain ⟨_,_,_,_,sn',_⟩ := gh_hold_contents Z yTab
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 sn sn'
  obtain ⟨_,_,_,_,_,evN⟩ := gh_hold_contents Z xTab
  obtain ⟨_,_,_,_,_,evK⟩ := gh_hold_contents Z kTab
  have cn := fun z zc => tn Y yn z (ty C cy z zc)
  obtain ⟨vw,ep,_,_⟩ := gh_hold_nested Z orig.1 rc tn cn first current
  obtain ⟨wu,pd,_,_⟩ := gh_hold_nested Z tn rn arrow.1 (arrow.1 N arrow.2.2.1) current next
  have wb := (gh_hold_domain Z base).1
  have fixed := orig.2.2.2.1 a (tb A (gh_hold_domain Z base).2.2.2.2.1 a aa)
  have img := gh_hold_levels Z hw orig rc tn rn base first current
  have rows := gh_hold_transfer Z hw orig rc tn rn tb rb wb src xTab img
  have ae := edge.2.1
  have lm := edge.2.2.1
  have he := edge.2.2.2.2.1
  obtain ⟨_,_,_,_,mc,mt,emb⟩ := orig.2.2.2.2
  obtain ⟨t',_,et⟩ := emb.1.1.2.2 t (orig.1 V vc t tv)
  obtain ⟨h',_,eh⟩ := emb.1.1.2.2 h (orig.1 E es.1 h he)
  have tw := vw t tv
  have t'w := (emb.member_l J Z hw mc mt et img).mp tv
  have put := (gh_hold_update Z hw orig rc tn rn fixed (orig.2.2.2.1 p (tb w wb p pw)) et eh).mp upd
  obtain ⟨ap,parent⟩ := rows s sm a ae a fixed
  obtain ⟨h'p,child⟩ := rows l lm h he h' eh
  have hp := ep h he
  refine ⟨YN,YK,t',h',⟨c₁,H,xTab⟩,⟨c₃,H₃,kTab⟩,fixed,et,eh,put,t'w,wu t' t'w,h'p,pd h' h'p,sameY,ls,?_⟩
  have old := ssat_exists_l J Z pr evR rd op ae
  have new := ssat_exists_l J Z pr evN rd op ap
  have rival := ssat_exists_l J Z pr evK rd op (pd a ap)
  have signs := before.2.2.2.2.2.1
  have ends := (gh_truth_follow Z before edge).2.2.2.2.2.1
  by_cases yes : Ssat_d J V R E F m l h
  · have sg := signs.resolve_right (fun rev => rev.2 (old.mpr ⟨t,h,tv,upd,yes⟩))
    have fail := fun acc => sg.2 ((sameY s sm a ae).mpr (rival.mpr ⟨t',h',wu t' t'w,put,acc⟩))
    exact ⟨t',h',.inr ⟨rfl,rfl⟩,pw,wu t' t'w,t'w,put,pd h' h'p,h'p,.inr ⟨child.mp yes,fail⟩⟩
  have hit := (ends.resolve_left (fun sg => yes sg.1)).1
  have ky := (sameY l lm h he).mp hit
  have sg := signs.resolve_left (fun sg => sg.2 ((sameY s sm a ae).mpr
    (rival.mpr ⟨t,h,wu t tw,upd,ky⟩)))
  have fail := fun acc => sg.2 (parent.mpr (new.mpr ⟨t,h,tw,upd,acc⟩))
  exact ⟨t,h,.inl ⟨rfl,rfl⟩,pw,wu t tw,tw,upd,pd h hp,hp,.inl ⟨ky,fail⟩⟩

set_option maxHeartbeats 6800000 in
theorem gh_fixed_echo_challenge (φ : Formula 1 2) (hw : M.IsOmega w)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (rc : Rd_closed_d C)
    (base : GhCutFrame Z B w q x α X A) (first : GhCutFrame Z C w q x α V E)
    (yh : Kh_counted_d w Y) (ty : M.TransitiveSet Y) (ry : Rd_closed_d Y)
    (cy : M.mem C Y) (second : GhCutFrame Z Y w q y α U D)
    (copies : GhHoldPivotCopies Z φ w B C T Y q x α V E U D r u v b e)
    (more : ∀ N, Kh_counted_d w N → ∃ K₁ s' L, Kh_counted_d w K₁ ∧ Kh_counted_d w L ∧
      GhEchoArrow Z true w y C Y q N K₁ s' L ∧ Rd_closed_d K₁ ∧
      GhFixedHit (M:=M) K₁ s' y ∧ GhMovePoint (M:=M) φ K₁ s' y)
    (atV : GhTruthAt Z w q x α V U E D m F k g R S r u v b)
    (dep : GhTruthDepartureAt Z w V R E U S D F m k g B X A r u s a c p l t h)
    {challenge : M.Domain} (small : Kh_counted_d w challenge) :
    ∃ N K₁ f back L W' P' U' D' YN YK t' h' topT,
      M.mem challenge N ∧ M.mem Y N ∧ M.mem N K₁ ∧ Kh_counted_d w N ∧ Kh_counted_d w K₁ ∧
      GhHullMap Z w N B C f ∧ GhHullMap Z w T Y N back ∧ GhEchoArrow Z true w y C Y q N K₁ q L ∧
      Rd_entry_d t t' f ∧ Rd_entry_d t' topT back ∧ Rd_entry_d t topT e ∧
      Kh_counted_d w t' ∧ M.mem t' W' ∧ M.mem t' U' ∧ Rd_entry_d h h' f ∧
      Rd_closed_d N ∧ Rd_closed_d K₁ ∧ GhCutFrame Z N w q x α W' P' ∧ GhCutFrame Z K₁ w q y α U' D' ∧
      (∃ cx Hx, GhHoldTable Z N w W' P' m F cx YN Hx) ∧
      (∃ cy' Hy, GhHoldTable Z K₁ w U' D' m F cy' YK Hy) ∧
      GhTruthRows Z E U S D U' YK D' F m ∧ M.mem l s ∧
      GhDepartureCross Z w U' YK D' W' YN P' m F l a p t h t' h' := by
  obtain ⟨N,f,back,W',P',nh,an,yn,src,up,comm,rn,frame,_,_⟩ := copies challenge small
  obtain ⟨K₁,s',L,kh,_,arrow,rk,hit,_⟩ := more N nh
  have eq : s' = q := arrow.2.2.2.2.1
  subst s'
  have wk := arrow.1 N arrow.2.2.1 w (gh_hold_domain Z frame).1
  obtain ⟨β,U',D',next⟩ := (gh_cut_frames Z arrow.1 rk hw wk).mp hit
  obtain rfl := gh_move_height Z frame next
  obtain ⟨YN,YK,t',h',xt,yt,_,et,eh,_,t'w,t'u,_,_,rows,ls,cross⟩ :=
    gh_fixed_write_nested Z hw src up.1 rn tb rb rc base first frame yn yh ty ry cy second arrow rk next atV dep
  have tn := up.1 W' (gh_hold_domain Z frame).2.2.1 t' t'w
  obtain ⟨topT,_,im⟩ := (gh_echo_elem_inj Z (show GhEchoElem Z w N T back from up.2.2.2.2)).1.2.2 t' tn
  exact ⟨N,K₁,f,back,L,W',P',U',D',YN,YK,t',h',topT,an,yn,arrow.2.2.1,nh,kh,src,up,arrow,et,im,
    comm t t' topT et im,gh_hc_trans N nh t' tn,t'w,t'u,eh,rn,rk,frame,next,xt,yt,rows,ls,cross⟩

#print axioms gh_fixed_write_nested
#print axioms gh_fixed_echo_challenge
end UltimateL.Intro.RankMarker
