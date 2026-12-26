import ColumnReadySmallConstructible
import ColumnReadySmallTransitive
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open YesMetaZFC.Model.Forcing.Internal
variable {M W : Structure.{0}} (Z : M.Models ZF) (WC : W.Models ZFC)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "ZW" => ZFC.models_zf_l WC
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2400000

theorem vp_cardinal_down {l : W.Domain} (e : FullMap W M)
    (lc : M.IsCardinal I (e.map l)) : W.IsCardinal J l := by
  refine ⟨(KP.kp_ord_image_l KW K e.map e.inj e.full).mpr lc.1,?_⟩
  intro a al eq
  obtain ⟨f,ff⟩ := eq
  obtain ⟨g,gg⟩ := ZF.exists_inverseBijection ZW J ff
  have fi := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ff.1
  have gi := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full gg.1
  exact lc.2 (e.map a) (e.mem.mpr al)
    (ZF.equinumerous_of_cardinalLessOrEqual Z I ⟨e.map f,fi⟩ ⟨e.map g,gi⟩)

/-- An actual ambient κ-small object in a full ZFC inner model is
internally λ-small, where λ is any larger true ambient cardinal.
No transfer of ambient enumerations to the inner model is presumed. -/
theorem vp_small_cardinal_inflation {κ : M.Domain} {l C : W.Domain}
    (e : FullMap W M) (lc : M.IsCardinal I (e.map l))
    (kl : M.mem κ (e.map l)) (sz : M.CardinalLessOrEqual I (e.map C) κ) :
    W.CardinalLessOrEqual J C l := by
  obtain ⟨a,ac,eq⟩ := ZFC.cardinal_rep_l J WC C
  obtain ⟨f,ff⟩ := eq
  have im := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ff.1
  obtain ⟨g,gg⟩ := sz
  have small := ZF.exists_compositionInjection Z I im gg
  have oa := (KP.kp_ord_image_l KW K e.map e.inj e.full).mp ac.1
  have no : ¬M.CardinalLessOrEqual I (e.map l) κ := fun le=>lc.2 κ kl
    (ZF.equinumerous_of_cardinalLessOrEqual Z I
      (ZF.exists_inclusionInjection Z I (lc.1.transitive.memberSubset kl)) le)
  have al : M.mem (e.map a) (e.map l) := by
    rcases KP.ordinal_trichotomy_l K oa lc.1 with eq|al|la
    · exact (no (eq ▸ small)).elim
    · exact al
    · obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection Z I (oa.transitive.memberSubset la)
      obtain ⟨j,jj⟩ := small
      exact (no (ZF.exists_compositionInjection Z I ii jj)).elim
  have intl := e.mem.mp al
  have lo := (KP.kp_ord_image_l KW K e.map e.inj e.full).mpr lc.1
  obtain ⟨h,hh,_⟩ := ZF.exists_inverseBijection ZW J ff
  obtain ⟨j,jj⟩ := ZF.exists_inclusionInjection ZW J (lo.transitive.memberSubset intl)
  exact ZF.exists_compositionInjection ZW J hh jj

#print axioms vp_cardinal_down
#print axioms vp_small_cardinal_inflation
end UltimateL.RouteCol

