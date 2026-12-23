import UltimateL_WoodinGHTinyName

/-! Enumerate all hits at ω+1 on any fixed transitive rudimentarily closed carrier. -/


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
variable {o d x y z u v h f g j i k l m n p s r E H R A U V D L G P : M.Domain}
variable {α β c q t Q Y' x' v' : M.Domain}

variable (hw : M.IsOmega w) (tu : M.TransitiveSet U) (ru : Rd_closed_d U) (wu : M.mem w U)

include Z hw tu ru wu in
theorem gh_fixed_hit_unique (left : GhFixedHit (M:=M) U q x)
    (right : GhFixedHit (M:=M) U q y) : x = y := by
  obtain ⟨qu,xu,hx⟩ := left
  obtain ⟨_,yu,hy⟩ := right
  let n : Nonempty {z // M.mem z U} := ⟨⟨w,wu⟩⟩
  exact congrArg Subtype.val (gh_native_od_eval_unique Z tu n ru ⟨w,wu⟩ ⟨q,qu⟩ ⟨x,xu⟩ ⟨y,yu⟩ hw
    ((gh_native_decode_read Z tu n ru ⟨q,qu⟩ ⟨x,xu⟩).mp hx)
    ((gh_native_decode_read Z tu n ru ⟨q,qu⟩ ⟨y,yu⟩).mp hy))

include hw tu ru wu in
set_option maxHeartbeats 2200000 in
theorem gh_tiny_hit (hit : GhFixedHit (M:=M) U q x) (height : GhHfHeight Z w q) :
    ∃ k, M.mem k w ∧ GhTinyName Z w k q := by
  obtain ⟨α,X,E,frame⟩ := (gh_cut_frames Z tu ru hw wu).mp hit
  have suc := (gh_hf_height Z frame).mp height
  obtain ⟨z,p,t,e,a,s,_,_,xu,_,au,su,h,g,rank,_,_,sc,os,_,loc,_⟩ := frame
  let n : Nonempty {z // M.mem z U} := ⟨⟨w,wu⟩⟩
  have num := gh_rud_sc_num_up Z tu n ru ⟨w,wu⟩ ⟨a,au⟩ ⟨z,h.2.1⟩
    ((gh_syntax_tape_read Z tu n ru ⟨w,wu⟩ ⟨a,au⟩ ⟨z,h.2.1⟩).mpr sc)
  have seq := gh_rud_oc_seq_up Z tu n ru ⟨w,wu⟩ ⟨s,su⟩ ⟨p,g.2.1⟩
    ((gh_seq_tape_read Z tu n ru ⟨w,wu⟩ ⟨s,su⟩ ⟨p,g.2.1⟩).mpr os)
  obtain ⟨m,_,_,_,mw,ord,_⟩ := os
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,par,_⟩ := loc
  refine gh_tiny_name Z hw suc (gh_pair_cert_ambient Z h) (gh_pair_cert_ambient Z g)
    (sc_num_natural_l J Z hw num) seq mw ?_
  have bound (i v) (iv : Rd_entry_d i v s) : M.mem v α :=
    rank.ordinal_height_l Z tu xu (ord.2 i ((ord.1.2.2 i).mpr ⟨v,iv⟩) v iv)
      (par.output_mem_of_pairMember iv)
  apply fn0_function_l K
  refine ⟨?_,?_,fun i _ j _ k _ ij ik => ord.1.2.1.2 i j k ij ik⟩
  · intro u us
    obtain ⟨i,v,pair⟩ := ord.1.2.1.1 u us
    have iv : Rd_entry_d i v s := ⟨u,pair,us⟩
    exact ⟨i,(ord.1.2.2 i).mpr ⟨v,iv⟩,v,bound i v iv,pair⟩
  intro i im
  obtain ⟨v,iv⟩ := (ord.1.2.2 i).mp im
  exact ⟨v,bound i v iv,iv⟩

#print axioms gh_fixed_hit_unique
#print axioms gh_tiny_hit
end UltimateL.Intro.RankMarker
