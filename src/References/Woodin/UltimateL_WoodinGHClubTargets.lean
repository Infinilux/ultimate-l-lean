import UltimateL_WoodinGHClubLayerRank

/-! Take closure points of one ordinal function in ZF. Its values dominate
both the rank bound and the witnesses for all earlier levels on all current seeds. -/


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


set_predicate GhClubTarget / ghClubTarget_m (S i z) in M using Z, J :=
  ⟪(∃ d ∈ z, GhClubShelf(S,i,d)) ∧
    ∃ e ∈ z, ∃ B, Relative.ja_value_sat_l(S,i,B) ∧
      ∀ a ∈ i, GhClubFit[(rc_value_s ja_op_s)] (S,B,a,e)⟫

include real wk reg ar seed in
theorem gh_club_target (ak : M.mem a κ) :
    ∃ z, M.mem z κ ∧ GhClubTarget Z S a z := by
  obtain ⟨B,jb⟩ := ja_value_exists_l S P₀ a
  obtain ⟨d,dk,rank⟩ := gh_club_low Z real wk reg ar seed ak
  obtain ⟨e,ek,D,jd,_,_,_,_,old⟩ := gh_club_uniform Z (rc_value_s ja_op_s)
    real.1 wk reg seed.transitive ak ak jb (fun i ia =>
      gh_club_ja_certificates Z real.1 wk reg seed.transitive (reg.isCardinal.1.transitive a ak i ia) ak jb)
  obtain ⟨z,zk,dz,ez,_⟩ := gh_club_larger Z real.1 wk reg seed.transitive dk ek
  exact ⟨z,zk,⟨d,dz,rank⟩,e,ez,B,jb,fun i ia => ⟨D,jd,fun T tb => old T tb i ia⟩⟩

include real wk reg ar seed in
theorem gh_club_targets :
    ∃ H, Oc_club_d κ H ∧ ∀ b, M.mem b H → M.IsLimitOrdinal b ∧
      ∀ i, M.mem i b → ∃ z, M.mem z b ∧ GhClubTarget Z S i z := by
  have ok := reg.isCardinal.1
  obtainₛ G,_rel,graph := ⟪i,j ∈ κ | GhClubTarget(S,i,j)⟫ using J
  have total i (ik : M.mem i κ) : ∃ j, M.mem j κ ∧ Rd_entry_d i j G := by
    obtain ⟨j,jk,hj⟩ := gh_club_target Z real wk reg ar seed ik
    exact ⟨j,jk,(graph i j).mpr ⟨ik,jk,hj⟩⟩
  obtain ⟨f,fn,pick⟩ := gh_play_choice Z ok ⟨w,wk⟩ κ total
  obtain ⟨H,club,law⟩ := oc_fn_club_l J Z real.1 wk reg fn
  refine ⟨H,club,fun b bh => ?_⟩
  obtain ⟨bk,lim,cl⟩ := (law b).mp bh
  refine ⟨lim,fun i ib => ?_⟩
  have ik := ok.transitive b bk i ib
  obtain ⟨z,_,iz⟩ := fn.2.1 i ik
  exact ⟨z,cl i z ib iz,((graph i z).mp (pick i ik z iz)).2.2⟩

#print axioms gh_club_target
#print axioms gh_club_targets
end UltimateL.Intro.RankMarker
