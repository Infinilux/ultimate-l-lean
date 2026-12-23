import UltimateL_WoodinGHReadyDecodeTape

/-! Simultaneous support for a positive reading of Woodin's original decoder.
Only the upper stage needs to be a Jensen limit. The intermediate carrier may be
any transitive rudimentarily closed set between the support and the upper stage.
This says nothing about persistence beyond that upper stage. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {T U S κ : M.Domain}


theorem gh_carry_local {w X e a s x : M.Domain} (lim : M.IsLimitOrdinal κ)
    (ju : Ja_d (M:=M) S κ U) (h : GhLocalTape Z U w X e a s x) :
    GhCarries (M:=M) S κ (fun T => M.MemberSubset T U → GhLocalTape Z T w X e a s x) := by
  obtain ⟨E,es,⟨c,R,n,f,g,m,F,k,H,Y,ct,rt,nt,ft,gt,mt,Ft,kt,Ht,Yt,rest⟩,uniq⟩ := h
  obtain ⟨b,bk,L,jl,keep⟩ := gh_carry_finite Z lim ju [E,c,R,n,f,g,m,F,k,H,Y] (by
    simp only [List.forall_mem_cons]
    exact ⟨es.1,ct,rt,nt,ft,gt,mt,Ft,kt,Ht,Yt,by simp⟩)
  refine ⟨b,bk,L,jl,fun T lt tu => ?_⟩
  have objs := keep T lt
  simp only [List.forall_mem_cons] at objs
  obtain ⟨et,c',r',n',f',g',m',F',k',H',Y',_⟩ := objs
  exact ⟨E,gh_assignments_restrict Z tu et es,
    ⟨c,R,n,f,g,m,F,k,H,Y,c',r',n',f',g',m',F',k',H',Y',rest⟩,
    fun y yt pos => uniq y (tu y yt) (gh_fixed_local_mono Z tu pos)⟩

include Z in
theorem gh_carry_rank {α X : M.Domain} (lim : M.IsLimitOrdinal κ)
    (ju : Ja_d (M:=M) S κ U) (h : Vr_d U α X) :
    GhCarries (M:=M) S κ (fun T => M.MemberSubset T U → Vr_d T α X) := by
  obtain ⟨B,F,bu,fu,cert⟩ := h
  obtain ⟨b,bk,L,jl,keep⟩ := gh_carry_finite Z lim ju [B,F] (by simp [bu,fu])
  exact ⟨b,bk,L,jl,fun T lt tu =>
    ⟨B,F,keep T lt B (by simp),keep T lt F (by simp),fun t ht => cert t (tu t ht)⟩⟩

set_option maxHeartbeats 1500000 in
theorem gh_carry_root {w q x : M.Domain} (lim : M.IsLimitOrdinal κ)
    (ju : Ja_d (M:=M) S κ U) (ow : M.IsOmega w) (h : GhRootTape Z U w q x) :
    GhCarries (M:=M) S κ (fun T => M.MemberSubset T U → GhRootTape Z T w q x) := by
  obtain ⟨α,z,p,t,X,e,a,s,wu,xu,Xu,eu,au,su,pair,pair',rank,he,ex,sc,os,loc⟩ := h
  have objs := gh_carry_finite Z lim ju [w,x,X,e,a,s] (by simp [wu,xu,Xu,eu,au,su])
  obtain ⟨b,bk,L,jl,keep⟩ := gh_carry_and Z lim.1 objs <|
    gh_carry_and Z lim.1 (gh_carry_pair Z lim ju pair) <|
    gh_carry_and Z lim.1 (gh_carry_pair Z lim ju pair') <|
    gh_carry_and Z lim.1 (gh_carry_rank Z lim ju rank) <|
    gh_carry_and Z lim.1 (gh_carry_syntax Z lim ju ow sc) <|
    gh_carry_and Z lim.1 (gh_carry_sequence Z lim ju ow os) (gh_carry_local Z lim ju loc)
  refine ⟨b,bk,L,jl,fun T lt tu => ?_⟩
  obtain ⟨mem,a1,a2,a3,a4,a5,a6⟩ := keep T lt
  simp only [List.forall_mem_cons] at mem
  obtain ⟨wt,xt,Xt,et,at',st,_⟩ := mem
  exact ⟨α,z,p,t,X,e,a,s,wt,xt,Xt,et,at',st,a1,a2,a3 tu,he,ex,a4,a5,a6 tu⟩

/- Fixed-code version. The same q works for every intermediate T, even
if T is not a Jensen level. No smallness or regularity of κ is needed. -/
include Z in
theorem gh_fixed_hit_support {w q x : M.Domain} (lim : M.IsLimitOrdinal κ)
    (trS : M.TransitiveSet S) (ju : Ja_d (M:=M) S κ U)
    (ow : M.IsOmega w) (wu : M.mem w U) (h : GhFixedHit (M:=M) U q x) :
    ∃ b, M.mem b κ ∧ ∃ L, Ja_d (M:=M) S b L ∧ M.mem w L ∧ M.mem q L ∧ M.mem x L ∧
      ∀ T, M.MemberSubset L T → M.MemberSubset T U → M.TransitiveSet T → Rd_closed_d T →
        GhFixedHit (M:=M) T q x := by
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) trS ju.2
  have rud := plain_jensen_limit_rud Z lim ju
  obtain ⟨b,bk,L,jl,keep⟩ := gh_carry_root Z lim ju ow ((gh_root_tape_read Z tr rud ow wu).mp h)
  have lu := ja_mono_l S (ZF.models_kpi_l Z) (lim.1.transitive b bk) jl.2 ju.2
  obtain ⟨_,_,_,_,_,_,_,_,wl,xl,_,_,_,_,_,cert,_⟩ := keep L (fun _ h => h) lu
  exact ⟨b,bk,L,jl,wl,cert.2.2.1,xl,fun T lt tu tt rt =>
    (gh_root_tape_read Z tt rt ow (lt w wl)).mpr (keep T lt tu)⟩

/- One early support and one fixed ordinal code for all sufficiently
high sublevels of a genuine limit root. No claim of upward absoluteness. -/
include Z in
theorem gh_native_root_support {w x : M.Domain} (lim : M.IsLimitOrdinal κ)
    (trS : M.TransitiveSet S) (ju : Ja_d (M:=M) S κ U)
    (ow : M.IsOmega w) (wu : M.mem w U) (h : GhNativeRootDecoder (M:=M) U x decode) :
    ∃ b, M.mem b κ ∧ ∃ L q, Ja_d (M:=M) S b L ∧ M.mem w L ∧ M.mem q L ∧ M.mem x L ∧
      ∀ T, M.MemberSubset L T → M.MemberSubset T U → M.TransitiveSet T → Rd_closed_d T →
        GhFixedHit (M:=M) T q x ∧ GhNativeRootDecoder (M:=M) T x decode := by
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) trS ju.2
  have rud := plain_jensen_limit_rud Z lim ju
  obtain ⟨q,pos⟩ := (gh_fixed_hit_exists Z tr rud ow wu).mp h
  obtain ⟨b,bk,L,jl,wl,ql,xl,keep⟩ := gh_fixed_hit_support Z lim trS ju ow wu pos
  refine ⟨b,bk,L,q,jl,wl,ql,xl,fun T lt tu tt rt => ?_⟩
  have qx := keep T lt tu tt rt
  exact ⟨qx,(gh_fixed_hit_exists Z tt rt ow (lt w wl)).mpr ⟨q,qx⟩⟩

#print axioms gh_carry_root
#print axioms gh_fixed_hit_support
#print axioms gh_native_root_support
end UltimateL.Intro.RankMarker
