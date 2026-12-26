import ColumnReadySurjEquinumerous
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2200000

/-- The exact first Wadge omission of an actual Ready cut is a
cardinal in the AMBIENT AD universe, not just internally initial.
All ordinal relations of smaller size are captured by bounded
coding; their ambient order types are recovered below β. -/
theorem vp_omitted_cut_cardinal {w R f g A S U β G Q γ rank ζ : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (idx : Kc_index_d I w f g)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt S U su) (gU : M.mem G U)
    (rw : RankedWadge w R Q γ rank) (zβ : M.mem ζ β) (zlim : M.IsLimitOrdinal ζ)
    (zγ : M.MemberSubset ζ γ)
    (cut : ∀ B,M.mem B G↔M.mem B Q∧∃i,M.mem i ζ∧Rd_entry_d B i rank)
    (all : ∀D,M.mem D U→M.MemberSubset D R→M.mem D G) : M.IsCardinal I ζ := by
  refine ⟨zlim.1,?_⟩
  intro κ kζ eq
  obtain ⟨B,bq,bκ⟩ := rw.2.2.2.1 κ (zγ κ kζ)
  have bU := (ja_transitive_l S K₁ seed.transitive lev.2) G gU B ((cut B).mpr ⟨bq,κ,kζ,bκ⟩)
  obtain ⟨T,finite⟩ := ZF.fseq_space_exists_l I Z real.1 w
  obtain ⟨a,F,suc,fU,ff,fo⟩ := vp_ready_signed_rank_surj Z real finite seed lim lev su ready bU rw bκ
    (lim.1.transitive ζ zβ κ kζ)
  have aζ := gh_native_jensen_index_below Z zlim kζ suc
  have aβ := lim.1.transitive ζ zβ a aζ
  have ksub : M.MemberSubset κ a := fun i ik=>(suc i).mpr (.inl ik)
  have asub : M.MemberSubset a ζ := zlim.1.transitive.memberSubset aζ
  obtain ⟨l,li⟩ := ZF.exists_inclusionInjection Z I ksub
  obtain ⟨j,ji⟩ := eq.symm Z I
  obtain ⟨h,hi⟩ := ZF.exists_compositionInjection Z I ji.1 li
  have eq' := ZF.equinumerous_of_cardinalLessOrEqual Z I
    (ZF.exists_inclusionInjection Z I asub) ⟨h,hi⟩
  obtain ⟨H,hU,hf,ho⟩ := vp_ready_surj_by_equinumerous Z real ad seed lim lev su ready aβ zβ fU ff fo eq'
  exact vp_omitted_cut_no_surj Z real idx ar seed lim lev su ready gU rw zβ zlim zγ cut all hU hf ho

#print axioms vp_omitted_cut_cardinal
end UltimateL.RouteCol

