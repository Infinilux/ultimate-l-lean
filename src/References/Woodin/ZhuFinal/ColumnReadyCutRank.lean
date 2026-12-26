import ColumnReadyWadgeGraph
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1700000

theorem vp_wadge_cut_rank_in_ready {w R A S U β G Q γ rank ζ : M.Domain}
    (real : Baire_d I w R) (seed : Seed (M:=M) A R S)
    (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt S U su) (gU : M.mem G U)
    (rw : RankedWadge w R Q γ rank) (zβ : M.mem ζ β)
    (zγ : M.MemberSubset ζ γ)
    (cut : ∀ B,M.mem B G↔M.mem B Q∧∃i,M.mem i ζ∧Rd_entry_d B i rank) :
    ∃h,M.mem h U∧ M.IsSetFunctionFromTo I h G ζ∧ M.IsSetSurjectiveOnto I h G ζ∧
      ∀B i,Rd_entry_d B i h↔M.mem B G∧Rd_entry_d B i rank := by
  obtain ⟨C,cU,compare⟩ := vp_wadge_rel_in_ready Z real seed lim lev su ready gU
  obtain ⟨pow,og,rf,ro,cmp⟩ := rw
  let rfn := fn0_function_l K rf
  obtainₛ (point) h,hf,read := ⟪B∈G↦i∈ζ|rd_entry0_sat_l(B,i,rank)⟫ using I
  case value =>
    intro B bG
    obtain ⟨_,i,iz,bi⟩ := (cut B).mp bG
    exact ⟨i,iz,bi,fun j h=>rfn.1.2 _ _ _ bi h⟩
  have onto : M.IsSetSurjectiveOnto I h G ζ := by
    intro i iz
    obtain ⟨B,bQ,bi⟩ := ro i (zγ i iz)
    have bG := (cut B).mpr ⟨bQ,i,iz,bi⟩
    exact ⟨B,bG,(read B i).mpr ⟨bG,bi⟩⟩
  have comp X Y i j (xi : Rd_entry_d X i h) (yj : Rd_entry_d Y j h) :
      Rd_entry_d X Y C ↔ M.mem i j := by
    obtain ⟨xG,xi'⟩ := (read X i).mp xi
    obtain ⟨yG,yj'⟩ := (read Y j).mp yj
    exact (compare X Y xG yG).trans (cmp X ((cut X).mp xG).1 Y ((cut Y).mp yG).1
      i (rfn.output_mem_of_pairMember xi') j (rfn.output_mem_of_pairMember yj') xi' yj')
  exact ⟨h,vp_norm_map_in_ready Z seed.transitive lim lev su ready gU cU zβ hf onto comp,hf,onto,read⟩

#print axioms vp_wadge_cut_rank_in_ready
end UltimateL.RouteCol
