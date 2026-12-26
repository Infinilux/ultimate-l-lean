import UltimateL_WoodinGHShortNativeUnique
import UltimateL_WoodinGHShortCarry

/-! Native reading of the new two-variable formula and its exact auxiliary
certificates over transitive rudimentary levels. -/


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

open Pmax

def GhShortHit (T q x : M.Domain) : Prop :=
  ∃ qt : M.mem q T, ∃ xt : M.mem x T,
    let Y := rt_model_l T ⟨⟨x,xt⟩⟩
    let v : Y.Domain := ⟨q,qt⟩
    let r : Y.Domain := ⟨x,xt⟩
    Formula.satisfies (⟨Fin.cases r (fun _ => v),fun _ => v⟩ : Env Y 2) ghShortDecode

include Z in
set_option maxHeartbeats 2500000 in
theorem gh_short_tape_read {w q x : M.Domain} (tr : M.TransitiveSet T) (rud : Rd_closed_d T)
    (ow : M.IsOmega w) (wt : M.mem w T) :
    GhShortHit (M:=M) T q x ↔ GhShortTape Z T w q x := by
  constructor
  · rintro ⟨qt,xt,yes⟩
    let n : Nonempty {y // M.mem y T} := ⟨⟨x,xt⟩⟩
    let Y := rt_model_l T n
    let v : Y.Domain := ⟨w,wt⟩
    let Q : Y.Domain := ⟨q,qt⟩
    let r : Y.Domain := ⟨x,xt⟩
    have ov := rt_omega_l tr n Z.1 v ow
    obtain ⟨α,z,p,t,pair,pair',u,X,e,a,s,ou,rank,he,ex,sc,os,loc⟩ :=
      (gh_short_decode_read Z tr n rud Q r).mp yes
    have eq := ou.eq_l (rt_model_ext_l Z.1 tr n) ov
    subst u
    exact ⟨α.val,z.val,p.val,t.val,X.val,e.val,a.val,s.val,wt,xt,X.property,e.property,a.property,s.property,
      (gh_pair_cert_read Z tr n rud α z t).mp pair,(gh_pair_cert_read Z tr n rud t p Q).mp pair',
      gh_native_v_to_rank Z tr n rud α X rank,fun i ie => he ⟨i,tr e.val e.property i ie⟩ ie,ex,
      (gh_syntax_tape_read Z tr n rud v a z).mp sc,(gh_seq_tape_read Z tr n rud v s p).mp os,
      (gh_short_unique_read Z tr n rud v X e a s r).mp loc⟩
  rintro ⟨α,z,p,t,X,e,a,s,_,xt,Xt,et,at',st,pair,pair',rank,he,ex,sc,os,loc⟩
  let n : Nonempty {y // M.mem y T} := ⟨⟨x,xt⟩⟩
  let Y := rt_model_l T n
  let v : Y.Domain := ⟨w,wt⟩
  let Q : Y.Domain := ⟨q,pair'.2.2.1⟩
  let r : Y.Domain := ⟨x,xt⟩
  let α' : Y.Domain := ⟨α,pair.1⟩
  let z' : Y.Domain := ⟨z,pair.2.1⟩
  let t' : Y.Domain := ⟨t,pair'.1⟩
  let p' : Y.Domain := ⟨p,pair'.2.1⟩
  let X' : Y.Domain := ⟨X,Xt⟩
  let e' : Y.Domain := ⟨e,et⟩
  let a' : Y.Domain := ⟨a,at'⟩
  let s' : Y.Domain := ⟨s,st⟩
  exact ⟨Q.property,xt,(gh_short_decode_read Z tr n rud Q r).mpr
    ⟨α',z',p',t',(gh_pair_cert_read Z tr n rud α' z' t').mpr pair,
      (gh_pair_cert_read Z tr n rud t' p' Q).mpr pair',v,X',e',a',s',rt_omega_l tr n Z.1 v ow,
      gh_rank_to_native_v Z tr n rud α' X' rank,fun i => he i.val,ex,
      (gh_syntax_tape_read Z tr n rud v a' z').mpr sc,(gh_seq_tape_read Z tr n rud v s' p').mpr os,
      (gh_short_unique_read Z tr n rud v X' e' a' s' r).mpr loc⟩⟩

#print axioms gh_short_tape_read
end UltimateL.Intro.RankMarker
