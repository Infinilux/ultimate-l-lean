import UltimateL_WoodinGHClubRanks

/-! Bound the rank of each genuine stage strictly below the cut by internal
induction. At successors use the minimality of rudimentary closure. -/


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

include real wk reg ar seed in
theorem gh_club_rank_step (ak : M.mem a κ) (old : ∀ i, M.mem i a → GhClubLow Z S κ i) :
    GhClubLow Z S κ a := by
  have ok := reg.isCardinal.1
  obtainₛ G,_rel,graph := ⟪i,j ∈ κ | GhClubShelf(S,i,j)⟫ using J
  have total i (ia : M.mem i a) : ∃ j, M.mem j κ ∧ Rd_entry_d i j G := by
    obtain ⟨j,jk,hj⟩ := old i ia
    exact ⟨j,jk,(graph i j).mpr ⟨ok.transitive a ak i ia,jk,hj⟩⟩
  obtain ⟨z,zk,bound⟩ := gh_club_short_choice Z reg ak total
  obtain ⟨d,dk,wd,zd,_,_,_,_,_⟩ := gh_club_larger Z real.1 wk reg seed.transitive wk zk
  obtain ⟨e,_,lim,de,ek,_⟩ := ZF.oa_omega_bound_l Z J real.1 reg.isLimitOrdinal reg wk dk
  obtain ⟨V,rank⟩ := ZF.v_exists_l J Z lim.1
  have sV := gh_club_seed_rank Z real ar seed lim (lim.1.transitive _ de _ wd) rank
  obtain ⟨Y,jy⟩ := ja_value_exists_l S P₀ a
  have yv : M.MemberSubset Y V := by
    intro t ty
    rcases (ja_equation_l S P₀ jy t).mp ty with ts | ⟨i,ia,X,jx,W,step,tw⟩
    · exact sV t ts
    obtain ⟨j,jz,ij⟩ := bound i ia
    obtain ⟨_,_,U,L,ju,rankL,ul⟩ := (graph i j).mp ij
    have je := lim.1.transitive z (lim.1.transitive d de z zd) j jz
    have lv := ZF.v_mem_l J Z rankL rank je
    obtain rfl := ja_value_unique_l S P₀ ju jx
    exact gh_club_step_rank Z lim rank (v_transitive_l J rank L lv _ ul) step t tw
  obtain ⟨l,lk,el⟩ := reg.isLimitOrdinal.2.2 e ek
  obtain ⟨W,rankW⟩ := ZF.v_exists_l J Z (ok.mem lk)
  exact ⟨l,lk,Y,W,jy,rankW,v_subset_mem_l J rankW (ZF.v_mem_l J Z rank rankW el) yv⟩

include real wk reg ar seed in
theorem gh_club_low (ak : M.mem a κ) : GhClubLow Z S κ a := by
  obtainₛ X,cut := ⟪i ∈ κ | ¬ GhClubLow(S,κ,i)⟫ using J
  apply Classical.byContradiction
  intro no
  obtain ⟨i,ix,first⟩ := KP.mem_minimal_exists_d K ⟨a,(cut a).mpr ⟨ak,no⟩⟩
  obtain ⟨ik,miss⟩ := (cut i).mp ix
  apply miss
  apply gh_club_rank_step Z real wk reg ar seed ik
  intro j ji
  exact Classical.byContradiction fun h =>
    first j ((cut j).mpr ⟨reg.isCardinal.1.transitive i ik j ji,h⟩) ji

#print axioms gh_club_rank_step
#print axioms gh_club_low
end UltimateL.Intro.RankMarker
