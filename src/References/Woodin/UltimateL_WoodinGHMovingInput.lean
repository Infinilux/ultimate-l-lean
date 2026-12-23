import UltimateL_WoodinGHMovingLevels

/-! Compute the actual entry at the specified real in either carrier.
The input is substituted into the decoder's own parameter assignment. -/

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

theorem gh_moving_member (fr : GhCutFrame Z C w q y α V E) : M.mem y V := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,loc,_⟩ := fr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,inV,_⟩ := loc
  exact inV

include hw in
set_option maxHeartbeats 3200000 in
theorem gh_moving_input (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (fr : GhCutFrame Z C w q y α V E) (xv : M.mem x V) :
    ∃ m F k g c S H, GhExitTape Z w q x α V m F k g ∧ GhHoldTable Z C w V E m F c S H ∧
      M.mem k m ∧ M.mem g E ∧ (Ssat_d J V S E F m k g ↔ x = y) := by
  obtain ⟨z,p,t,e,a,s,wc,_,vc,_,pt,pq,num,seq,zero,ev,space,loc,only⟩ := gh_move_trace Z tc rc fr
  obtain ⟨c,S,n,h,u,m,F,k,H,Y,cc,sc,nc,hc,_,mc,fc,kc,ht,yc,sm,_,nw,par,fill,up,pr,tab,ky,uy⟩ := loc
  obtain ⟨o,empty,ow⟩ := hw.1.1
  have eo := Z.1.eq_of_same_members e o (fun i => iff_of_false (zero i) (empty i))
  have ff := fill.function_l J par ev
  obtain ⟨g,upd,fn⟩ := senv_update_exists_l J Z ff (show M.mem e w from eo.symm ▸ ow) xv
  have xc := tc V vc x xv
  have gc := gh_short_update Z rc vc hc (tc V vc e ev) xc ff upd
  refine ⟨m,F,k,g,c,S,H,⟨z,p,t,e,a,s,n,h,pt,pq,num,seq,zero,nw,par,fill,upd,pr⟩,
    ⟨wc,vc,space,cc,sc,mc,fc,ht,pr.2.1,sm,tab⟩,pr.2.2,(space.2 g gc).mpr fn,?_⟩
  constructor
  · intro yes
    exact only x xc ⟨c,S,n,h,g,m,F,k,H,Y,cc,sc,nc,hc,gc,mc,fc,kc,ht,yc,sm,xv,nw,par,fill,upd,
      pr,tab,ky,(ssat_value_l J Z tab ky g).mp yes⟩
  intro eq
  subst x
  obtain rfl := senv_update_unique_l J Z.1 up upd
  exact ⟨H,Y,tab,ky,uy⟩

include hw in
theorem gh_moving_same_program {m' : M.Domain}
    (src : GhExitTape Z w q x α U m F k g) (dst : GhExitTape Z w q y β V m' F' k' g') :
    α = β ∧ m = m' ∧ F = F' ∧ k = k' := by
  obtain ⟨_,_,_,_,_,_,_,_,pt,pq,num,_,_,_,_,_,_,pr⟩ := src
  obtain ⟨_,_,_,_,_,_,_,_,pt',pq',num',_,_,_,_,_,_,pr'⟩ := dst
  obtain ⟨rfl,_⟩ := oc_pair_injective_l J Z pq pq'
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z pt pt'
  obtain rfl := sc_num_injective_l J Z hw num num'
  exact ⟨rfl,sformula_unique_l J Z.1 pr pr'⟩

#print axioms gh_moving_member
#print axioms gh_moving_input
#print axioms gh_moving_same_program
end UltimateL.Intro.RankMarker
