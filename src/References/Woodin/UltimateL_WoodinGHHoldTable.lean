import UltimateL_WoodinGHHoldProbe

/-! Recover the actual evaluator stored by a decoding frame. The tape
may originate in a different frame with the same ordinal parameter. -/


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

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

def GhHoldTable (C w V E m F c S H : M.Domain) : Prop :=
  M.mem w C ∧ M.mem V C ∧ GhRelativeAssignments Z C w V E ∧
    M.mem c C ∧ M.mem S C ∧ M.mem m C ∧ M.mem F C ∧ M.mem H C ∧
    Sfm_d J w m F ∧ Smem_d J c V S ∧ Seval_d J V S E F m H

include hw in
set_option maxHeartbeats 2400000 in
theorem gh_hold_table (tc : M.TransitiveSet C) (rd : Rd_closed_d C)
    (frame : GhCutFrame Z C w q y α V E) (tape : GhExitTape Z w q x α U m F k g) :
    ∃ c S H, GhHoldTable Z C w V E m F c S H := by
  obtain ⟨z,p,t,e,a,s,n,h,pt,pq,sc,_,_,_,_,_,_,program⟩ := tape
  obtain ⟨z',p',t',e',a',s',wc,_,vc,_,pt',pq',sc',_,_,_,space,localY,_⟩ :=
    gh_move_trace Z tc rd frame
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z pq pq'
  obtain rfl := (oc_pair_injective_l J Z pt pt').2
  obtain rfl := sc_num_injective_l J Z hw sc sc'
  obtain ⟨c,S,_,_,_,m',F',k',H,_,cc,sc₀,_,_,_,mc,fc,_,hc,_,sm,_,_,_,_,_,pr,tab,_⟩ := localY
  obtain ⟨rfl,rfl,rfl⟩ := sformula_unique_l J Z.1 program pr
  exact ⟨c,S,H,wc,vc,space,cc,sc₀,mc,fc,hc,pr.2.1,sm,tab⟩

theorem gh_hold_contents (data : GhHoldTable Z C w V E m F c S H) :
    M.mem w C ∧ M.mem V C ∧ GhRelativeAssignments Z C w V E ∧
      Sfm_d J w m F ∧ Smem_d J c V S ∧ Seval_d J V S E F m H :=
  ⟨data.1,data.2.1,data.2.2.1,data.2.2.2.2.2.2.2.2⟩

#print axioms gh_hold_table
#print axioms gh_hold_contents
end UltimateL.Intro.RankMarker
