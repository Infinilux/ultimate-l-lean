import UltimateL_WoodinGHBoundedLayerDomains

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}


include Z in
/-- The two externally read instruction components are genuine. -/
theorem gh_layer_instruction {z : M.Domain}
    (tu : M.TransitiveSet U) (rud : Rd_closed_d U)
    (wu : M.mem w U) (au : M.mem a U) (su : M.mem s U)
    (pair : GhPairCert J U α z t) (arg : GhPairCert J U t p q)
    (syntax' : GhSyntaxTape Z U w a z) (seq : GhSeqTape Z U w s p) :
    Sc_num_d J w a z ∧ Oc_seq_d J w s p := by
  let nt : Nonempty {y // M.mem y U} := ⟨⟨w,wu⟩⟩
  let W : (rt_model_l U nt).Domain := ⟨w,wu⟩
  let A' : (rt_model_l U nt).Domain := ⟨a,au⟩
  let S' : (rt_model_l U nt).Domain := ⟨s,su⟩
  let z' : (rt_model_l U nt).Domain := ⟨z,pair.2.1⟩
  let p' : (rt_model_l U nt).Domain := ⟨p,arg.2.1⟩
  exact ⟨gh_rud_sc_num_up Z tu nt rud W A' z'
      ((gh_syntax_tape_read Z tu nt rud W A' z').mpr syntax'),
    gh_rud_oc_seq_up Z tu nt rud W S' p' ((gh_seq_tape_read Z tu nt rud W S' p').mpr seq)⟩

include Z in
set_option maxHeartbeats 1500000 in
/-- An exact local satisfaction certificate can be moved once the
assignment *set*, not just the rank, has been identified. -/
theorem gh_layer_move_truth
    (hw : M.IsOmega w) (lim : M.IsLimitOrdinal β)
    (tr : M.TransitiveSet S) (up : Ja_d S β U) (wu : M.mem w U)
    (xu : M.mem X U) (rows : GhRelativeAssignments Z U w X D)
    (rows₁ : GhRelativeAssignments Z U₁ w X D)
    (ex : M.mem e X) (loc : GhFixedLocal Z U₁ w X e a s y D) :
    M.mem y U ∧ GhFixedLocal Z U w X e a s y D := by
  have tu := ja_transitive_l S P₀ tr up.2
  obtain ⟨c,Y,n,u,v,m,F,l,H,B,_,_,_,fy,_,_,_,_,_,_,sy,yx,nw,par,fill,update,prog,ev,kd,gd⟩ := loc
  have fe := (rows₁.2 u fy).mpr (fill.function_l J par ex)
  have space r (rd : M.mem r D) := (rows.2 r (tu D rows.1 r rd)).mp rd
  obtain ⟨_,_,_,yu,cc,yl,nl,ul,vl,ml,fl,ll,hl,bl⟩ :=
    gh_cut_local Z hw lim tr up wu xu rows.1 space ex sy yx nw par fe prog ev kd gd
  exact ⟨yu,c,Y,n,u,v,m,F,l,H,B,cc,yl,nl,ul,vl,ml,fl,ll,hl,bl,
    sy,yx,nw,par,fill,update,prog,ev,kd,gd⟩

include Z in
set_option maxHeartbeats 2400000 in
/-- Same q and same real sets force the same decoded object at ω+2.
The other frame need not a priori have the same rank. No inclusion
between the carriers, common generator, or shared truth tape is used. -/
theorem gh_layer_low_frames_agree {α₁ : M.Domain}
    (real : Baire_d J w R) (lim : M.IsLimitOrdinal β) (wb : M.mem w β)
    (tr : M.TransitiveSet S) (up : Ja_d S β U) (ru : M.mem R U)
    (lim₁ : M.IsLimitOrdinal β₁) (wb₁ : M.mem w β₁)
    (tr₁ : M.TransitiveSet S₁) (up₁ : Ja_d S₁ β₁ U₁) (ru₁ : M.mem R U₁)
    (agree : ∀ B, M.MemberSubset B R → (M.mem B U ↔ M.mem B U₁))
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ)
    (frame : GhCutFrame Z U w q x α X D) (frame₁ : GhCutFrame Z U₁ w q y α₁ X₁ D₁) :
    α₁ = α ∧ X₁ = X ∧ D₁ = D ∧ y = x := by
  have tu := ja_transitive_l S P₀ tr up.2
  have tu₁ := ja_transitive_l S₁ P₀ tr₁ up₁.2
  obtain ⟨z,p,t,e,a,s,wu,_,xu,_,au,su,h,k,rank,zero,ex,sc,os,rows,_,uniq⟩ := frame
  obtain ⟨z₁,p₁,t₁,e₁,a₁,s₁,wu₁,_,xu₁,_,au₁,su₁,h₁,k₁,rank₁,zero₁,_,sc₁,os₁,rows₁,loc₁,_⟩ := frame₁
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z (gh_pair_cert_ambient Z k) (gh_pair_cert_ambient Z k₁)
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z (gh_pair_cert_ambient Z h) (gh_pair_cert_ambient Z h₁)
  obtain ⟨rfl,rfl⟩ := gh_layer_low_domains Z real lim wb tr up ru lim₁ wb₁ tr₁ up₁ ru₁
    agree sw st xu rank rows xu₁ rank₁ rows₁
  obtain ⟨sa,ss⟩ := gh_layer_instruction Z tu (plain_jensen_limit_rud Z lim up) wu au su h k sc os
  obtain ⟨sa₁,ss₁⟩ := gh_layer_instruction Z tu₁ (plain_jensen_limit_rud Z lim₁ up₁) wu₁ au₁ su₁
    h₁ k₁ sc₁ os₁
  obtain rfl := sc_num_injective_l J Z real.1 sa sa₁
  obtain rfl := oc_seq_injective_l J Z real.1 ss ss₁
  obtain rfl := Z.1.eq_of_same_members e e₁ (fun i => iff_of_false (zero i) (zero₁ i))
  obtain ⟨yu,loc⟩ := gh_layer_move_truth Z real.1 lim tr up wu xu rows rows₁ ex loc₁
  exact ⟨rfl,rfl,rfl,uniq y yu loc⟩

include Z in
theorem gh_layer_low_hits_agree
    (real : Baire_d J w R) (lim : M.IsLimitOrdinal β) (wb : M.mem w β)
    (tr : M.TransitiveSet S) (up : Ja_d S β U) (ru : M.mem R U)
    (lim₁ : M.IsLimitOrdinal β₁) (wb₁ : M.mem w β₁)
    (tr₁ : M.TransitiveSet S₁) (up₁ : Ja_d S₁ β₁ U₁) (ru₁ : M.mem R U₁)
    (agree : ∀ B, M.MemberSubset B R → (M.mem B U ↔ M.mem B U₁))
    (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ)
    (frame : GhCutFrame Z U w q x α X D) (hit : GhFixedHit (M:=M) U₁ q y) :
    y = x := by
  have wu₁ := ja_ordinal_subset_l P₀ tr₁ lim₁.1 up₁.2 w wb₁
  obtain ⟨α₁,X₁,D₁,frame₁⟩ := (gh_cut_frames Z (ja_transitive_l S₁ P₀ tr₁ up₁.2)
    (plain_jensen_limit_rud Z lim₁ up₁) real.1 wu₁).mp hit
  exact (gh_layer_low_frames_agree Z real lim wb tr up ru lim₁ wb₁ tr₁ up₁ ru₁
    agree sw st frame frame₁).2.2.2

#print axioms gh_layer_instruction
#print axioms gh_layer_move_truth
#print axioms gh_layer_low_frames_agree
#print axioms gh_layer_low_hits_agree
end UltimateL.Intro.RankMarker
