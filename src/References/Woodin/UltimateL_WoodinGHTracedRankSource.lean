import UltimateL_WoodinGHTraceDC
import UltimateL_WoodinGHOrdinalGameDetermined
import UltimateL_WoodinGHLocalADPlus

/-! The ordinal-game source of Item 3. This discharges the precise
pre-existing traced rank proposition, without a residual DC,
partition, game determinacy or rank hypothesis. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax
open UltimateL.Sealing LargeCardinal Internal UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge

theorem gh_traced_rank_source : GhTracedRankSource := by
  intro M C count pc w R Γ T real top trace big Z WD P v θ nr th
  have ad := (ad_axiom_sat_l (ZF.modelsKP WD)).mp (Wadge.trace_ad C count pc real top trace big)
  exact gh_ordinal_rank_test_of_dc WD nr ad (gh_trace_dc C real top trace big v nr.1) th

/-- Only the independent scale source remains in the traced AD+ bridge. -/
theorem gh_traced_local_ad_plus_of_scales (scales : GhTracedScaleSource) :
    GhTraced fun Z R => GhLocalADPlus Z R :=
  gh_traced_local_ad_plus scales gh_traced_rank_source

#print axioms gh_traced_rank_source
#print axioms gh_traced_local_ad_plus_of_scales
end UltimateL.Intro.RankMarker
