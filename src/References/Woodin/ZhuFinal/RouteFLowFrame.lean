import RouteFLowTransfer


namespace UltimateL.RouteA
open UltimateL.Intro
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.RankMarker UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


local_alias "P₀" => ZF.models_kpi_l Z


private theorem tape_step_lift {T Y F H c : M.Domain} (ty : M.MemberSubset T Y)
    (h : GhStepTape Z T F H c) : GhStepTape Z Y F H c := by
  rcases h with ⟨b,a,r,p⟩|miss
  · exact .inl ⟨b,a,r,gh_pair_cert_up Z ty p⟩
  exact .inr miss

private theorem tape_seq_lift {T Y w F c : M.Domain} (ty : M.MemberSubset T Y)
    (h : GhSeqTape Z T w F c) : GhSeqTape Z Y w F c := by
  obtain ⟨n,b,H,ht,nw,ff,hh,st,top,pair⟩ := h
  refine ⟨n,b,H,ty _ ht,nw,ff,hh,?_,tape_step_lift Z ty top,gh_pair_cert_up Z ty pair⟩
  intro i inn y iy
  obtain ⟨L,res,test⟩ := st i inn y iy
  exact ⟨L,res,tape_step_lift Z ty test⟩

private theorem tape_syntax_lift {T Y w a z : M.Domain} (ty : M.MemberSubset T Y)
    (h : GhSyntaxTape Z T w a z) : GhSyntaxTape Z Y w a z := by
  obtain ⟨n,F,k,G,c,nt,ft,gt,form,rows,nodes,seq,pair⟩ := h
  refine ⟨n,F,k,G,c,ty _ nt,ty _ ft,ty _ gt,form,rows,?_,tape_seq_lift Z ty seq,gh_pair_cert_up Z ty pair⟩
  intro r y elt
  obtain ⟨d,row,k',p,i,j,t,dp,pij,hij,hkt⟩ := nodes r y elt
  exact ⟨d,row,k',p,i,j,t,dp,pij,gh_pair_cert_up Z ty hij,gh_pair_cert_up Z ty hkt⟩

set_option maxHeartbeats 2000000 in
theorem low_frame_lift {w R S b U α X E A q x Y : M.Domain}
    (real : Baire_d J w R) (seed : Seed (M:=M) A R S)
    (lim : M.IsLimitOrdinal b) (lev : Ja_d (M:=M) S b U) (wb : M.mem w b)
    (frame : GhCutFrame Z U w q x α X E) (suc : M.SuccessorOf α w)
    (uy : M.MemberSubset U Y) (rankY : Vr_d Y α X) :
    GhCutFrame Z Y w q x α X E := by
  obtain ⟨z,p,t,e,a,s,wu,xx,xu,eu,au,su,pair,pair',rank,zero,ex,sc,os,space,loc,uniq⟩ := frame
  obtain ⟨V,rv⟩ := ZF.v_exists_l J Z (real.1.isOrdinal K)
  obtain ⟨_,_,sp⟩ := low_actual_spaces Z real seed lim lev wb xu rank suc space rv
  refine ⟨z,p,t,e,a,s,uy _ wu,uy _ xx,uy _ xu,uy _ eu,uy _ au,uy _ su,gh_pair_cert_up Z uy pair,
    gh_pair_cert_up Z uy pair',rankY,zero,ex,tape_syntax_lift Z uy sc,tape_seq_lift Z uy os,
    ⟨uy _ space.1,fun f _ => sp f⟩,gh_fixed_local_mono Z uy loc,?_⟩
  intro y _ h
  obtain ⟨c,L,n,f,g,m,F,k,H,D,_,_,_,_,_,_,_,_,_,_,st,yx,nw,par,fill,up,prog,ev,kd,gd⟩ := h
  have fe := (sp f).mpr (fill.function_l J par ex)
  obtain ⟨_,_,_,yu,cu,lu,nu,fu,gu,mu,Fu,ku,hu,du⟩ :=
    gh_cut_local Z real.1 lim seed.transitive lev wu xu space.1 (fun v ve=>(sp v).mp ve) ex st yx nw par fe prog ev kd gd
  exact uniq y yu ⟨c,L,n,f,g,m,F,k,H,D,cu,lu,nu,fu,gu,mu,Fu,ku,hu,du,st,yx,nw,par,fill,up,prog,ev,kd,gd⟩

#print axioms low_frame_lift
end UltimateL.RouteA
