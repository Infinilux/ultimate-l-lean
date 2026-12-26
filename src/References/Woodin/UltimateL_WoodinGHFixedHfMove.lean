import UltimateL_WoodinGHFixedHfFull
import UltimateL_WoodinGHSelectedLimit

/-!
Replacement of the original generator by an arbitrary set of reals at
height ω+1. The source and target Jensen levels need not be comparable.
The original syntax, evaluation rank, parameter sequence, real and code
are all retained.
-/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Levy
open UltimateL.Intro.RankMarker

open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Measure FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z

variable {w R κ A S U Y α X B D F V i T C E q x b : M.Domain}

set_option maxHeartbeats 2800000 in
theorem gh_hf_frame_any_cut (real : Baire_d J w R)
    (orig : Seed (M:=M) A R S) (ty : M.TransitiveSet Y)
    (sy : M.mem S Y) (ready : GhReadyAt (M:=M) S Y sy)
    (frame : GhCutFrame Z Y w q x α X E) (suc : M.SuccessorOf α w)
    (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (br : M.MemberSubset B R) (seed : Seed (M:=M) B R T) (ju : Ja_d (M:=M) T κ U) :
    M.mem q κ ∧ GhCutFrame Z U w q x α X E ∧ GhFixedHit (M:=M) U q x := by
  obtain ⟨b,lb,lev,_,_⟩ := gh_ready_limit Z ty sy ready
  have wb := gh_native_ready_above_omega Z real orig lev ty sy ready
  have ry := plain_jensen_limit_rud Z lb lev
  have rY : M.mem R Y := by
    obtain ⟨p,pair,tc⟩ := orig
    exact ty S sy R (tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl)))
  obtain ⟨L,both⟩ := seed_exists Z Y U
  obtain ⟨W,jw⟩ := ja_value_exists_l L P₀ w
  have tw := ja_transitive_l L P₀ both.transitive jw
  have ww : Ja_d (M:=M) L w W := ⟨real.1.isOrdinal K,jw⟩
  have rw := plain_jensen_limit_rud Z (real.1.isLimitOrdinal K) ww
  have lw := gh_club_seed_inside Z (real.1.isLimitOrdinal K) ww
  have yw : M.MemberSubset Y W := by
    obtain ⟨p,pair,tc⟩ := both
    exact tw Y (tw L lw Y (tc.1 p tc.2.1 Y ((pair Y).mpr (.inl rfl))))
  have uw : M.MemberSubset U W := by
    obtain ⟨p,pair,tc⟩ := both
    exact tw U (tw L lw U (tc.1 p tc.2.1 U ((pair U).mpr (.inr rfl))))
  obtain ⟨z,p,t,e,a,s,wy,_,xy,_,_,sY,h,k,rank,zero,ex,sc,os,assign,loc,uniq⟩ := frame
  have high := gh_hf_full_rank Z real lb orig.transitive lev wb rY xy rank suc ty tw yw
  have all := gh_hf_all_assignments Z real lb orig.transitive lev wb rY xy rank suc ty assign
  have bigSpace : GhRelativeAssignments Z W w X E := ⟨yw E assign.1,fun f _ => all f⟩
  have xu := gh_hf_rank Z real wk reg br seed ju tw uw (yw X xy) high
    (fun i ia => ((suc i).mp ia).imp_right (Z.1.eq_of_same_members i w))
  have eu := gh_pack_successor Z real wk reg seed ju tw rw uw high suc
    (real.1.isLimitOrdinal K) (fun _ => id) bigSpace xu
  obtain ⟨tu,ru,_,_,height⟩ := gh_cut_ready Z real wk reg br seed ju
  have tr := seed.transitive
  have wu := ja_ordinal_subset_l P₀ tr ju.1 ju.2 w wk
  obtain ⟨ak,r⟩ := gh_cut_rank_down Z real wk reg br seed ju tw uw high xu
  obtain ⟨au,su,eu',xu',low,n,par⟩ := gh_cut_local_down Z real wk reg seed ju ty xu eu ex assign loc
  obtain ⟨zk,syntax'⟩ := gh_cut_syntax Z real.1 wk reg tr ju sc
  have small (i v) (iv : Rd_entry_d i v s) : M.mem v κ := by
    obtain ⟨m,_,_,_,_,ord,_⟩ := os
    exact (height v).mpr ⟨tu X xu v (par.output_mem_of_pairMember iv),
      ord.2 i ((ord.1.2.2 i).mpr ⟨v,iv⟩) v iv⟩
  obtain ⟨pk,seq⟩ := gh_cut_sequence Z real.1 wk reg tr ju small os
  obtain ⟨tk,h'⟩ := gh_cut_pair Z real.1 wk reg tr ju ak zk (gh_pair_cert_ambient Z h)
  obtain ⟨qk,k'⟩ := gh_cut_pair Z real.1 wk reg tr ju tk pk (gh_pair_cert_ambient Z k)
  have uSpace : GhRelativeAssignments Z U w X E := ⟨eu,fun f _ => all f⟩
  have unique (y) (_ : M.mem y U) (other : GhFixedLocal Z U w X e a s y E) : y=x := by
    have yes := gh_move_local Z real.1 ty ry wy xy sY zero ex
      (gh_move_stable Z ty ry wy xy assign) (gh_move_stable Z tu ru wu xu uSpace) loc other
      (fun v _ => (all v).mpr)
    apply uniq y _ yes
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,yx,_⟩ := yes
    exact ty X xy y yx
  have newFrame : GhCutFrame Z U w q x α X E :=
    ⟨z,p,t,e,a,s,wu,xu',xu,eu',au,su,h',k',r,zero,ex,syntax',seq,uSpace,low,unique⟩
  exact ⟨qk,newFrame,(gh_cut_frames Z tu ru real.1 wu).mpr ⟨α,X,E,newFrame⟩⟩

#print axioms gh_hf_frame_any_cut
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
