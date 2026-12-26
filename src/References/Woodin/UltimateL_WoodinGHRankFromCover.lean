import UltimateL_WoodinGHCutTransfer

/-! Recover a relative rank from a cover of its elements. The covering
set may contain unrelated objects. Neither the rank nor the rank
history is assumed to be available at the cut. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {w R κ A S U Y α X B D F V i T C E q x : M.Domain}
    (real : Baire_d J w R) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (ju : Ja_d (M:=M) S κ U) (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)

include Z in
theorem gh_rank_cover_step
    (xy : M.mem X Y) (tx : M.TransitiveSet X) (ax : M.MemberSubset α X)
    (xb : M.MemberSubset X B) (by' : M.MemberSubset B Y) (fn : Fn0_d α X F)
    (cert : ∀ t, M.mem t Y → Vc_d α X D F t)
    (ia : M.mem i α) (iv : Rd_entry_d i V F) (res : M.IsRestrictionOf J T F i) :
    ghCutPowerOp.schema.denote (ja_env_l B) T V := by
  obtain ⟨oa,old,_⟩ := cert X xy
  have vx := (fn.bound_l iv).2
  apply (gh_cut_power_read Z).mpr
  refine ⟨fun z zv => xb z (tx V vx z zv),fun t tb => ?_⟩
  refine Iff.trans ((cert t (by' t tb)).2.2.1 i ia V (old.bound_l iv).2 iv) ?_
  constructor
  · rintro ⟨j,ji,W,_,jw,sub⟩
    exact ⟨j,xb j (ax j (oa.transitive i ia j ji)),W,xb W (fn.bound_l jw).2,
      (res.2 j W).mpr ⟨ji,jw⟩,sub⟩
  rintro ⟨j,_,W,_,jw,sub⟩
  obtain ⟨ji,h⟩ := (res.2 j W).mp jw
  exact ⟨j,ji,W,(old.bound_l h).2,h,sub⟩

include real wk reg ar seed ju ty uy in
set_option maxHeartbeats 1800000 in
theorem gh_rank_from_cover (xy : M.mem X Y) (rank : Vr_d Y α X)
    (bu : M.mem B U) (xb : M.MemberSubset X B) : M.mem α κ ∧ M.mem X U := by
  have ax := rank.ordinal_subset_l Z ty xy
  have tx := rank.transitive_l ty xy
  obtain ⟨D,F,dy,_,cert⟩ := rank
  have ak := gh_cut_ordinal_bounded Z real wk reg ar seed ju bu (cert X xy).1
    (fun j ja => xb j (ax j ja))
  have fn := gh_cut_range ty xy dy cert
  have by' : M.MemberSubset B Y := ty B (uy B bu)
  have spread := gh_cut_spreads Z real.1 wk reg seed.transitive ghCutPowerOp
    (fun tc rc bc tb _ xb fb => gh_cut_power_cert Z tc rc bc tb xb fb)
  have fu := gh_cut_history_mem Z real.1 wk reg seed.transitive ju ghCutPowerOp
    (gh_cut_power_unique Z) spread bu ak fn
    (fun _ ia _ iv _ res => gh_rank_cover_step Z xy tx ax xb by' fn cert ia iv res)
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ ghCutPowerTest_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ gh_cut_power_test_delta .. }
  let ρ : Env M 2 := ⟨fun i => [B,F].get i,fun _ => B⟩
  obtain ⟨W,wu,law⟩ := plain_jensen_limit_separation Z reg.isLimitOrdinal seed.transitive ju bu ψ ρ
    (Fin.cases bu (Fin.cases fu (fun i => i.elim0)))
  have eq : W = X := by
    apply Z.1.eq_of_same_members
    intro t
    have read : M.mem t W ↔ M.mem t B ∧ GhCutPowerTest (M:=M) B F t := by
      rw [law]
      simp only [ψ,schema_eval,ghCutPowerTest_sat_l Z.1]
      rfl
    rw [read]
    constructor
    · rintro ⟨tb,j,_,V,_,jv,sub⟩
      obtain ⟨ja,vd⟩ := (cert X xy).2.1.bound_l jv
      exact ((cert t (by' t tb)).2.2.2).mpr ⟨j,ja,V,vd,jv,sub⟩
    intro h
    obtain ⟨j,ja,V,_,jv,sub⟩ := ((cert t (by' t (xb t h))).2.2.2).mp h
    exact ⟨xb t h,j,xb j (ax j ja),V,xb V (fn.bound_l jv).2,jv,sub⟩
  exact ⟨ak,eq ▸ wu⟩

include real wk reg ar seed ju ty uy in
theorem gh_rank_at_cut_iff_covered (xy : M.mem X Y) (rank : Vr_d Y α X) :
    M.mem X U ↔ ∃ b T, M.mem b κ ∧ Ja_d (M:=M) S b T ∧ M.MemberSubset X T := by
  constructor
  · intro xu
    obtain ⟨b,bk,T,jt,xt⟩ := (ja_limit_l S P₀ reg.isLimitOrdinal ju.2 X).mp xu
    exact ⟨b,T,bk,⟨reg.isCardinal.1.mem bk,jt⟩,ja_transitive_l S P₀ seed.transitive jt X xt⟩
  rintro ⟨b,T,bk,jt,xt⟩
  exact (gh_rank_from_cover Z real wk reg ar seed ju ty uy xy rank
    (ja_mem_l S P₀ bk jt.2 ju.2) xt).2

include real wk reg ar seed ju ty uy in
theorem gh_low_frame_of_covered_hit (hit : GhFixedHit (M:=M) Y q x) (ry : Rd_closed_d Y)
    (cover : ∀ α X E, GhCutFrame Z Y w q x α X E →
      ∃ B, M.mem B U ∧ M.MemberSubset X B) :
    ∃ α X E, GhCutFrame Z Y w q x α X E ∧ M.mem α κ ∧ M.mem X U := by
  have wy := uy w (ja_ordinal_subset_l P₀ seed.transitive ju.1 ju.2 w wk)
  obtain ⟨α,X,E,h⟩ := (gh_cut_frames Z ty ry real.1 wy).mp hit
  obtain ⟨B,bu,xb⟩ := cover α X E h
  refine ⟨α,X,E,h,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,xy,_,_,_,_,_,rank,_⟩ := h
  exact gh_rank_from_cover Z real wk reg ar seed ju ty uy xy rank bu xb

#print axioms gh_rank_cover_step
#print axioms gh_rank_from_cover
#print axioms gh_rank_at_cut_iff_covered
#print axioms gh_low_frame_of_covered_hit
end UltimateL.Intro.RankMarker
