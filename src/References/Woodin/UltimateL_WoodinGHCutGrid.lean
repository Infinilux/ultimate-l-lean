import UltimateL_WoodinGHCutCollapse

/-! Bound the range of a partial function on a short ordinal square by
applying regularity twice. Only ordinal choices occur. -/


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

variable {D R H i j p c t : M.Domain} (reg : M.IsRegularCardinal J κ)
    (tk : M.mem t κ) (fn : M.IsSetFunction J F)

set_predicate GhGridCap / ghGridCap_m (κ F i j z) in M :=
  ⟪∀ p, kpair0_sat_l(p,i,j) → ∀ v ∈ κ, rd_entry0_sat_l(p,v,F) → v ∈ z⟫

include reg fn in
theorem gh_cut_grid_value (i j : M.Domain) : ∃ z, M.mem z κ ∧ GhGridCap (M:=M) κ F i j z := by
  obtain ⟨p,hp⟩ := J.total i j
  by_cases ex : ∃ v, M.mem v κ ∧ Rd_entry_d p v F
  · obtain ⟨v,vk,pv⟩ := ex
    obtain ⟨z,zk,vz⟩ := reg.isLimitOrdinal.2.2 v vk
    refine ⟨z,zk,fun q hq u _ qu => ?_⟩
    rw [← kpair_unique_l M Z.1 hp hq] at qu
    exact fn.2 p v u pv qu ▸ vz
  obtain ⟨z,zk⟩ := reg.isLimitOrdinal.2.1
  refine ⟨z,zk,fun q hq u uk qu => ?_⟩
  exact (ex ⟨u,uk,kpair_unique_l M Z.1 hq hp ▸ qu⟩).elim

include reg tk fn in
theorem gh_cut_grid_row (i : M.Domain) :
    ∃ z, M.mem z κ ∧ ∀ j, M.mem j t → GhGridCap (M:=M) κ F i j z := by
  obtainₛ G,_rel,graph := ⟪j,z ∈ κ | GhGridCap(κ,F,i,j,z)⟫ using J
  have total (j) (jt : M.mem j t) : ∃ z, M.mem z κ ∧ Rd_entry_d j z G := by
    obtain ⟨z,zk,cap⟩ := gh_cut_grid_value Z reg fn i j
    exact ⟨z,zk,(graph j z).mpr ⟨reg.isCardinal.1.transitive t tk j jt,zk,cap⟩⟩
  obtain ⟨z,zk,bound⟩ := gh_club_short_choice Z reg tk total
  refine ⟨z,zk,fun j jt p hp v vk pv => ?_⟩
  obtain ⟨q,qz,jq⟩ := bound j jt
  exact (reg.isCardinal.1.mem zk).transitive q qz v (((graph j q).mp jq).2.2 p hp v vk pv)

include reg tk fn in
theorem gh_cut_grid_bounded :
    ∃ z, M.mem z κ ∧ ∀ i, M.mem i t → ∀ j, M.mem j t → GhGridCap (M:=M) κ F i j z := by
  obtainₛ G,_rel,graph := ⟪i,z ∈ κ | ∀ j ∈ t, GhGridCap(κ,F,i,j,z)⟫ using J
  have total (i) (it : M.mem i t) : ∃ z, M.mem z κ ∧ Rd_entry_d i z G := by
    obtain ⟨z,zk,cap⟩ := gh_cut_grid_row Z reg tk fn i
    exact ⟨z,zk,(graph i z).mpr ⟨reg.isCardinal.1.transitive t tk i it,zk,cap⟩⟩
  obtain ⟨z,zk,bound⟩ := gh_club_short_choice Z reg tk total
  refine ⟨z,zk,fun i it j jt p hp v vk pv => ?_⟩
  obtain ⟨q,qz,iq⟩ := bound i it
  exact (reg.isCardinal.1.mem zk).transitive q qz v (((graph i q).mp iq).2.2 j jt p hp v vk pv)

include reg tk in
theorem gh_cut_grid_range (prod : M.IsCartesianProduct J X t t)
    (collapse : M.IsWellOrderCollapseFunction J F R X D)
    (ran : M.IsRangeOf J c F) (oc : M.IsOrdinal c) : M.mem c κ := by
  obtain ⟨z,zk,bound⟩ := gh_cut_grid_bounded Z reg tk collapse.1
  have no (zc : M.mem z c) : False := by
    obtain ⟨p,pz⟩ := (ran z).mp zc
    have px := collapse.2.2.1.1 p ((collapse.2.1 p).mpr ⟨z,pz⟩)
    obtain ⟨i,it,j,jt,hp⟩ := (prod p).mp px
    exact KP.mem_irrefl_d K z (bound i it j jt p hp z zk pz)
  rcases KP.ordinal_trichotomy_l K oc reg.isCardinal.1 with rfl|lt|gt
  · exact (no zk).elim
  · exact lt
  exact (no (oc.transitive _ gt z zk)).elim

#print axioms gh_cut_grid_value
#print axioms gh_cut_grid_row
#print axioms gh_cut_grid_bounded
#print axioms gh_cut_grid_range
end UltimateL.Intro.RankMarker
