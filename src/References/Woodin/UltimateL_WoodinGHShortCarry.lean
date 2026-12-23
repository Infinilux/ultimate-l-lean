import UltimateL_WoodinGHShortFrame

/-! One early support for the positive table suffices. The exclusion of
other stable-space witnesses persists by inclusion. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

variable {D m k c u y l : M.Domain}

theorem gh_short_carry_local {w X e a s x : M.Domain} (lim : M.IsLimitOrdinal κ)
    (ju : Ja_d (M:=M) S κ U) (h : GhShortLocal Z U w X e a s x) :
    GhCarries (M:=M) S κ (fun T => M.MemberSubset T U → GhShortLocal Z T w X e a s x) := by
  obtain ⟨⟨E,eu,cl,c,R,n,f,g,m,F,k,H,Y,ct,rt,nt,ft,gt,mt,Ft,kt,Ht,Yt,rest⟩,uniq⟩ := h
  obtain ⟨b,bk,L,jl,keep⟩ := gh_carry_finite Z lim ju [E,c,R,n,f,g,m,F,k,H,Y] (by
    simp only [List.forall_mem_cons]
    exact ⟨eu,ct,rt,nt,ft,gt,mt,Ft,kt,Ht,Yt,by simp⟩)
  refine ⟨b,bk,L,jl,fun T lt tu => ?_⟩
  have objs := keep T lt
  simp only [List.forall_mem_cons] at objs
  obtain ⟨et,c',r',n',f',g',m',F',k',H',Y',_⟩ := objs
  exact ⟨⟨E,et,cl,
    ⟨c,R,n,f,g,m,F,k,H,Y,c',r',n',f',g',m',F',k',H',Y',rest⟩⟩,
    fun y yt pos => uniq y (tu y yt) (gh_short_mono Z tu pos)⟩

set_option maxHeartbeats 1500000 in
theorem gh_short_carry_root {w q x : M.Domain} (lim : M.IsLimitOrdinal κ)
    (ju : Ja_d (M:=M) S κ U) (ow : M.IsOmega w) (h : GhShortTape Z U w q x) :
    GhCarries (M:=M) S κ (fun T => M.MemberSubset T U → GhShortTape Z T w q x) := by
  obtain ⟨α,z,p,t,X,e,a,s,wu,xu,Xu,eu,au,su,pair,pair',rank,he,ex,sc,os,loc⟩ := h
  have objs := gh_carry_finite Z lim ju [w,x,X,e,a,s] (by simp [wu,xu,Xu,eu,au,su])
  obtain ⟨b,bk,L,jl,keep⟩ := gh_carry_and Z lim.1 objs <|
    gh_carry_and Z lim.1 (gh_carry_pair Z lim ju pair) <|
    gh_carry_and Z lim.1 (gh_carry_pair Z lim ju pair') <|
    gh_carry_and Z lim.1 (gh_carry_rank Z lim ju rank) <|
    gh_carry_and Z lim.1 (gh_carry_syntax Z lim ju ow sc) <|
    gh_carry_and Z lim.1 (gh_carry_sequence Z lim ju ow os) (gh_short_carry_local Z lim ju loc)
  refine ⟨b,bk,L,jl,fun T lt tu => ?_⟩
  obtain ⟨mem,a1,a2,a3,a4,a5,a6⟩ := keep T lt
  simp only [List.forall_mem_cons] at mem
  obtain ⟨wt,xt,Xt,et,at',st,_⟩ := mem
  exact ⟨α,z,p,t,X,e,a,s,wt,xt,Xt,et,at',st,a1,a2,a3 tu,he,ex,a4,a5,a6 tu⟩

#print axioms gh_short_carry_local
#print axioms gh_short_carry_root
end UltimateL.Intro.RankMarker
