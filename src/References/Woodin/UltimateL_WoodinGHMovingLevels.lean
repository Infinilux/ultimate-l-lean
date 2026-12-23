import UltimateL_WoodinGHMovingKey

/-! Compare the actual target computation with the transported
decomposition. Only the finite program needs to be fixed. -/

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

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}

include hw in
set_option maxHeartbeats 2200000 in
theorem gh_moving_match (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (wc : M.mem w C) (vc : M.mem V C) (ac : M.mem a C) (sc : M.mem s C)
    (key : GhMovingKey Z C w q α V a s) (fr : GhCutFrame Z C w q y β W E)
    (tape : GhExitTape Z w q x β U m F k g) :
    α = β ∧ V = W ∧ Sformula_d J w a m F k ∧
      ∃ e n h, (∀ i, ¬ M.mem i e) ∧ M.mem n w ∧ M.IsSetFunctionFromTo J s n U ∧
        Senv_fill_d J w e n s h ∧ Senv_update_d J h e x g := by
  obtain ⟨z,p,t,pt,pq,rank,num,seq⟩ := key
  let b : Nonempty {i // M.mem i C} := ⟨⟨w,wc⟩⟩
  have code := gh_rud_sc_num_up Z tc b rc ⟨w,wc⟩ ⟨a,ac⟩ ⟨z,pt.2.1⟩
    ((gh_syntax_tape_read Z tc b rc _ _ _).mpr num)
  have pars := gh_rud_oc_seq_up Z tc b rc ⟨w,wc⟩ ⟨s,sc⟩ ⟨p,pq.2.1⟩
    ((gh_seq_tape_read Z tc b rc _ _ _).mpr seq)
  obtain ⟨z',p',t',e,a',s',n,h,pt',pq',num',seq',zero,nw,par,fill,up,pr⟩ := tape
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z (gh_pair_cert_ambient Z pq) pq'
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z (gh_pair_cert_ambient Z pt) pt'
  obtain rfl := sc_num_injective_l J Z hw code num'
  obtain rfl := oc_seq_injective_l J Z hw pars seq'
  obtain ⟨_,_,wt,rw,_⟩ := gh_hold_domain Z fr
  exact ⟨rfl,Vr_d.unique_l Z tc vc wt rank rw,pr,e,n,h,zero,nw,par,fill,up⟩

variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

include hw map rc tt rt in
set_option maxHeartbeats 3600000 in
theorem gh_moving_levels {m' : M.Domain}
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (wb : M.mem w B)
    (qr : Rd_entry_d q r f)
    (first : GhCutFrame Z C w q y α V E) (second : GhCutFrame Z T w r y β W E')
    (src : GhExitTape Z w q x α U m F k g) (dst : GhExitTape Z w r x' β V' m' F' k' g') :
    Rd_entry_d α β f ∧ Rd_entry_d V W f ∧ m = m' ∧ F = F' ∧ k = k' ∧
    ∃ a s s', Rd_entry_d s s' f ∧ GhMovingKey Z C w q α V a s ∧ GhMovingKey Z T w r β W a s' := by
  have source := first
  obtain ⟨z,p,t,e,a,s,wc,_,vc,_,ac,sc,pt,pq,rank,_,_,num,seq,_⟩ := source
  have key : GhMovingKey Z C w q α V a s := ⟨z,p,t,pt,pq,rank,num,seq⟩
  have pr := (gh_moving_match Z hw map.1 rc wc vc ac sc key first src).2.2.1
  have ab := (gh_cut_program Z hw rb tb wb pr).1
  have fn := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1
  obtain ⟨δ,_,ad⟩ := fn.2.2 α pt.1
  obtain ⟨Y,yt,vy⟩ := fn.2.2 V vc
  obtain ⟨s',st,ss⟩ := fn.2.2 s sc
  have ww := map.2.2.2.1 w wb
  have aa := map.2.2.2.1 a ab
  have out := (gh_moving_key_image Z hw map rc tt rt ww qr ad vy aa ss).mp key
  obtain ⟨rfl,rfl,pr',_⟩ := gh_moving_match Z hw tt rt (fn.output_mem_of_pairMember ww)
    yt (fn.output_mem_of_pairMember aa) st out second dst
  obtain ⟨rfl,rfl,rfl⟩ := sformula_unique_l J Z.1 pr pr'
  exact ⟨ad,vy,rfl,rfl,rfl,a,s,s',ss,key,out⟩

include hw map rc tt rt in
theorem gh_moving_rows (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (wb : M.mem w B)
    (qr : Rd_entry_d q r f)
    (first : GhCutFrame Z C w q y α V E) (second : GhCutFrame Z T w r y β W E')
    (src : GhExitTape Z w q x α U m F k g) :
    ∃ g' c S H c' S' H', GhExitTape Z w r y β W m F k g' ∧
      GhHoldTable Z C w V E m F c S H ∧ GhHoldTable Z T w W E' m F c' S' H' ∧
      Rd_entry_d α β f ∧ Rd_entry_d V W f ∧ GhHoldTransfer Z f m F V S E W S' E' := by
  obtain ⟨z,p,t,e,a,s,_,_,_,_,pt,pq,num,seq,zero,_,_,loc,_⟩ := gh_move_trace Z tt rt second
  obtain ⟨_,_,n,h,g',m',F',k',_,_,_,_,_,_,_,_,_,_,_,_,_,_,nw,par,fill,up,pr,_⟩ := loc
  have dst : GhExitTape Z w r y β W m' F' k' g' :=
    ⟨z,p,t,e,a,s,n,h,pt,pq,num,seq,zero,nw,par,fill,up,pr⟩
  obtain ⟨ab,vw,rfl,rfl,rfl,_⟩ := gh_moving_levels Z hw map rc tt rt tb rb wb qr first second src dst
  obtain ⟨c,S,H,tab⟩ := gh_hold_table Z hw map.1 rc first src
  obtain ⟨c',S',H',tab'⟩ := gh_hold_table Z hw tt rt second dst
  exact ⟨g',c,S,H,c',S',H',dst,tab,tab',ab,vw,gh_hold_transfer Z hw map rc tt rt tb rb wb tab tab' vw⟩

#print axioms gh_moving_match
#print axioms gh_moving_levels
#print axioms gh_moving_rows
end UltimateL.Intro.RankMarker
