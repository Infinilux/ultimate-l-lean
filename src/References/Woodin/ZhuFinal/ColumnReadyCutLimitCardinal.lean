import ColumnReadySurjHartogsBound
import ColumnReadyCutCardinal
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2200000

/-- Stronger exact cutoff: the actual first omitted Wadge rank is
a LIMIT CARDINAL of the ambient AD universe. Every smaller
Hartogs successor is strictly below it. The uniform Ready
coding/ordinal-map argument does not turn an external cofinal
sequence into an internal one; countable-cofinality limit cardinals
remain a genuine possibility. -/
theorem vp_omitted_cut_limit_cardinal {w R f g A S U β G Q γ rank ζ : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (idx : Kc_index_d I w f g)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt S U su) (gU : M.mem G U)
    (rw : RankedWadge w R Q γ rank) (zβ : M.mem ζ β) (zlim : M.IsLimitOrdinal ζ)
    (wζ : M.mem w ζ) (zγ : M.MemberSubset ζ γ)
    (cut : ∀ B,M.mem B G↔M.mem B Q∧∃i,M.mem i ζ∧Rd_entry_d B i rank)
    (all : ∀D,M.mem D U→M.MemberSubset D R→M.mem D G) : M.IsLimitCardinal I ζ := by
  refine ⟨vp_omitted_cut_cardinal Z real ad idx ar seed lim lev su ready gU rw zβ zlim zγ cut all,?_⟩
  intro κ kζ
  obtain ⟨h,hart⟩ := ZF.exists_hartogsNumber Z I κ
  have kh := (hart.2 κ (zlim.1.mem kζ)).mpr (ZF.exists_inclusionInjection Z I (fun _ h=>h))
  refine ⟨h,?_,hart.isCardinal Z I,kh⟩
  apply Classical.byContradiction
  intro no
  have zh : M.MemberSubset ζ h := by
    rcases KP.ordinal_trichotomy_l K zlim.1 hart.1 with eq|zh|hz
    · exact fun _ h=>eq ▸ h
    · exact hart.1.transitive.memberSubset zh
    · exact (no hz).elim
  obtain ⟨B,bq,bκ⟩ := rw.2.2.2.1 κ (zγ κ kζ)
  have bU := (ja_transitive_l S K₁ seed.transitive lev.2) G gU B ((cut B).mpr ⟨bq,κ,kζ,bκ⟩)
  obtain ⟨T,finite⟩ := ZF.fseq_space_exists_l I Z real.1 w
  obtain ⟨a,F,suc,fU,ff,fo⟩ := vp_ready_signed_rank_surj Z real finite seed lim lev su ready bU rw bκ
    (lim.1.transitive ζ zβ κ kζ)
  have aζ := gh_native_jensen_index_below Z zlim kζ suc
  have aβ := lim.1.transitive ζ zβ a aζ
  obtain ⟨l,li⟩ := ZF.exists_inclusionInjection Z I (show M.MemberSubset κ a from fun i ik=>(suc i).mpr (.inl ik))
  have inj α (az : M.mem α ζ) : M.CardinalLessOrEqual I α a := by
    obtain ⟨j,ji⟩ := (hart.2 α (zlim.1.mem az)).mp (zh α az)
    exact ZF.exists_compositionInjection Z I ji li
  obtain ⟨H,hU,hf,ho⟩ := vp_ready_surj_by_hartogs_bound Z real ad seed lim lev su ready aβ zβ zlim wζ fU ff fo inj
  exact vp_omitted_cut_no_surj Z real idx ar seed lim lev su ready gU rw zβ zlim zγ cut all hU hf ho

#print axioms vp_omitted_cut_limit_cardinal
end UltimateL.RouteCol

