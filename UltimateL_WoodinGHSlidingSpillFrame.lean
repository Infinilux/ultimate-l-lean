import UltimateL_WoodinGHSlidingSpillHistory
import UltimateL_WoodinGHSlidingSpillCodes
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ τ δ : M.Domain}


include Z in
set_option maxHeartbeats 2100000 in
/-- Copy the full relative-rank certificate without assuming the old
bounding set lies in the target. Rank values outside L play no role. -/
theorem gh_sliding_spill_vr
    (real : Baire_d J w R) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (jc : Ja_d S κ C) (cl : M.MemberSubset C L)
    (tu : M.TransitiveSet U) (ru : Rd_closed_d U) (lu : M.MemberSubset L U)
    (rl : Rd_closed_d L) (xl : M.mem X L)
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ)
    (rank : Vr_d U α X) : Vr_d L α X := by
  obtain ⟨D,F,du,fu,cert⟩ := rank
  have fl := gh_sliding_spill_history Z real wk reg ar seed jc cl tu ru lu rl xl sw st du fu cert
  have xu := lu X xl
  have fn := gh_cut_range tu xu du cert
  have old := (cert X xu).2.1
  have step {b V t} (h : Vc_step_d b D F V t) : Vc_step_d b X F V t := by
    refine h.trans ⟨?_,?_⟩
    · rintro ⟨i,ib,W,_,iw,tw⟩
      exact ⟨i,ib,W,(fn.bound_l iw).2,iw,tw⟩
    rintro ⟨i,ib,W,_,iw,tw⟩
    exact ⟨i,ib,W,(old.bound_l iw).2,iw,tw⟩
  refine ⟨X,F,xl,fl,fun t tl => ?_⟩
  obtain ⟨oa,_,next,last⟩ := cert t (lu t tl)
  exact ⟨oa,fn,fun i ia V _ iv => step (next i ia V (old.bound_l iv).2 iv),step last⟩

include Z in
set_option maxHeartbeats 2500000 in
/-- From the original rank space and assignment set in a limit target,
rebuild the original q and its whole decoder including uniqueness. Only
the small code cut κ has to be regular; the target is not assumed Ready. -/
theorem gh_sliding_spill_frame
    (real : Baire_d J w R) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (jc : Ja_d S κ C) (cl : M.MemberSubset C L)
    (tu : M.TransitiveSet U) (ru : Rd_closed_d U) (lu : M.MemberSubset L U)
    (li : M.IsLimitOrdinal i) (jl : Ja_d S i L)
    (frame : GhCutFrame Z U w q x α X D)
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ)
    (xl : M.mem X L) (dl : M.mem D L) :
    M.mem q κ ∧ GhCutFrame Z L w q x α X D ∧ GhFixedHit (M:=M) L q x := by
  obtain ⟨z,p,t,e,a,s,_,_,xu,_,_,_,h,k,rank,zero,ex,sc,os,assign,loc,uniq⟩ := frame
  have tr := seed.transitive
  have wl := cl w (ja_ordinal_subset_l P₀ tr jc.1 jc.2 w wk)
  have tl := ja_transitive_l S P₀ tr jl.2
  have rl := plain_jensen_limit_rud Z li jl
  have lowrank := gh_sliding_spill_vr Z real wk reg ar seed jc cl tu ru lu rl xl sw st rank
  have ak := gh_spill_successor_mem Z reg.isLimitOrdinal
    (gh_spill_successor_mem Z reg.isLimitOrdinal wk sw) st
  obtain ⟨c,Y,n,u,v,m,F,l,H,B,_,_,_,fy,_,_,_,_,_,_,sy,xx,nw,par,fill,up,prog,ev,kd,gd⟩ := loc
  have fe := (assign.2 u fy).mpr (fill.function_l J par ex)
  have space y (yd : M.mem y D) := (assign.2 y (tu D assign.1 y yd)).mp yd
  obtain ⟨al,sl,el,xl',cc,yl,nl,ul,vl,ml,fl,ll,hl,bl⟩ :=
    gh_cut_local Z real.1 li tr jl wl xl dl space ex sy xx nw par fe prog ev kd gd
  have local' : GhFixedLocal Z L w X e a s x D :=
    ⟨c,Y,n,u,v,m,F,l,H,B,cc,yl,nl,ul,vl,ml,fl,ll,hl,bl,sy,xx,nw,par,fill,up,prog,ev,kd,gd⟩
  obtain ⟨qk,h',k',sc',os'⟩ := gh_sliding_spill_codes Z real.1 wk reg tr jc cl ak h k sc os
    (gh_sliding_spill_small Z tu xu rank par os reg.isCardinal.1 ak)
  have fr : GhCutFrame Z L w q x α X D :=
    ⟨z,p,t,e,a,s,wl,xl',xl,el,al,sl,h',k',lowrank,zero,ex,sc',os',
      gh_assignments_restrict Z lu dl assign,local',fun y yL hit =>
        uniq y (lu y yL) (gh_fixed_local_mono Z lu hit)⟩
  exact ⟨qk,fr,(gh_cut_frames Z tl rl real.1 wl).mpr ⟨α,X,D,fr⟩⟩

#print axioms gh_sliding_spill_vr
#print axioms gh_sliding_spill_frame
end UltimateL.Intro.RankMarker
