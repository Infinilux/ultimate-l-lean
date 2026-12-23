import YesMetaZFC.SetTheory.CumulativeRelativeClosure
import UltimateL_WoodinGHCutPower
import UltimateL_WoodinGHCutRecover

/-! If a high relative rank X belongs to the regular endpoint, its full
history is computed there. Neither the history nor its old bounding set
is assumed to be an element of the smaller model. -/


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

theorem gh_cut_range {D : M.Domain}
    (ty : M.TransitiveSet Y) (xy : M.mem X Y) (dy : M.mem D Y)
    (cert : ∀ t, M.mem t Y → Vc_d a X D F t) :
    Fn0_d a X F := by
  have fn := (cert X xy).2.1
  refine fn.retarget_l (fun i V iv => ?_)
  obtain ⟨ia,vd⟩ := fn.bound_l iv
  exact ((cert V (ty D dy V vd)).2.2.2).mpr ⟨i,ia,V,vd,iv,fun _ => id⟩

include Z in
theorem gh_cut_rank_step {D i V G : M.Domain}
    (ty : M.TransitiveSet Y) (xy : M.mem X Y) (tx : M.TransitiveSet X)
    (ax : M.MemberSubset a X) (fn : Fn0_d a X F)
    (cert : ∀ t, M.mem t Y → Vc_d a X D F t)
    (ia : M.mem i a) (iv : Rd_entry_d i V F) (res : M.IsRestrictionOf J G F i) :
    ghCutPowerOp.schema.denote (ja_env_l X) G V := by
  obtain ⟨oa,old,_⟩ := cert X xy
  apply (gh_cut_power_read Z).mpr
  refine ⟨tx V (fn.bound_l iv).2,fun t xt => ?_⟩
  refine Iff.trans ((cert t (ty X xy t xt)).2.2.1 i ia V (old.bound_l iv).2 iv) ?_
  constructor
  · rintro ⟨j,ji,W,_,jw,sub⟩
    exact ⟨j,ax j (oa.transitive i ia j ji),W,(fn.bound_l jw).2,(res.2 j W).mpr ⟨ji,jw⟩,sub⟩
  rintro ⟨j,_,W,_,jw,sub⟩
  obtain ⟨ji,h⟩ := (res.2 j W).mp jw
  exact ⟨j,ji,W,(old.bound_l h).2,h,sub⟩

include real wk reg ar seed ju in
set_option maxHeartbeats 1800000 in
theorem gh_cut_rank_history {D : M.Domain}
    (ty : M.TransitiveSet Y) (xy : M.mem X Y) (dy : M.mem D Y) (fy : M.mem F Y)
    (cert : ∀ t, M.mem t Y → Vc_d a X D F t) (xu : M.mem X U) :
    M.mem a κ ∧ M.mem F U ∧ Fn0_d a X F := by
  have rank : Vr_d Y a X := ⟨D,F,dy,fy,cert⟩
  have ax := rank.ordinal_subset_l Z ty xy
  have ak := gh_cut_ordinal_bounded Z real wk reg ar seed ju xu (cert X xy).1 ax
  have fn := gh_cut_range ty xy dy cert
  have spread := gh_cut_spreads Z real.1 wk reg seed.transitive ghCutPowerOp
    (fun tc rc bc tb _ xb fb => gh_cut_power_cert Z tc rc bc tb xb fb)
  refine ⟨ak,gh_cut_history_mem Z real.1 wk reg seed.transitive ju ghCutPowerOp
    (gh_cut_power_unique Z) spread xu ak fn ?_,fn⟩
  intro i ia V iv G cut
  exact gh_cut_rank_step Z ty xy (rank.transitive_l ty xy) ax fn cert ia iv cut

include real wk reg ar seed ju in
theorem gh_cut_rank_down (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)
    (rank : Vr_d Y a X) (xu : M.mem X U) : M.mem a κ ∧ Vr_d U a X := by
  obtain ⟨D,F,dy,fy,cert⟩ := rank
  obtain ⟨ak,fu,fn⟩ := gh_cut_rank_history Z real wk reg ar seed ju ty (uy X xu) dy fy cert xu
  have old := (cert X (uy X xu)).2.1
  have step {b V t} (h : Vc_step_d b D F V t) : Vc_step_d b X F V t := by
    refine h.trans ⟨?_,?_⟩
    · rintro ⟨i,ib,W,_,iw,tw⟩
      exact ⟨i,ib,W,(fn.bound_l iw).2,iw,tw⟩
    rintro ⟨i,ib,W,_,iw,tw⟩
    exact ⟨i,ib,W,(old.bound_l iw).2,iw,tw⟩
  refine ⟨ak,X,F,xu,fu,fun t tu => ?_⟩
  obtain ⟨oa,_,next,last⟩ := cert t (uy t tu)
  exact ⟨oa,fn,fun i ia V _ iv => step (next i ia V (old.bound_l iv).2 iv),step last⟩

#print axioms gh_cut_range
#print axioms gh_cut_rank_step
#print axioms gh_cut_rank_history
#print axioms gh_cut_rank_down
end UltimateL.Intro.RankMarker
