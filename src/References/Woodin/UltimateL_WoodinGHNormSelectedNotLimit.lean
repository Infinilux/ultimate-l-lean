import UltimateL_WoodinGHNormSelectedDescent
import UltimateL_WoodinGHNormEarlierStageRead

/-! The selected raw key is not a limit, in the original ZF+DC model.
There is no input concerning positivity of the graph, its nonemptiness,
an approximating hull, availability of an earlier code, or any scale. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead

include Z in
set_option maxHeartbeats 1500000 in
theorem gh_norm_selected_stage_not_limit {b : Basis M} {R x f g H B P S β D t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β D t) :
    ¬ M.IsLimitOrdinal β := by
  intro lim
  obtain ⟨T,L,G,_,_,_,fr,base,tags,_⟩ := gh_norm_selected_actual_chart Z sel
  obtain ⟨r,E,rr,er,yes,least,read⟩ :=
    gh_norm_raw_passing_stage_row Z bs.reals idx xr fr.1 base tags sel.legal_core.1
  obtain ⟨z,ze⟩ := gh_norm_fixed_goal_inhabited Z bs.reals dc idx xr er yes
  obtain ⟨p,pr,tc⟩ := sel.genuine.seed
  have rs := tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))
  have rd := ja_seed_l S (ZF.models_kpi_l Z) sel.genuine.level.2 R rs
  obtain ⟨_,_,wd,_⟩ := gh_rud_closed_real_core Z bs.reals (plain_jensen_limit_rud Z lim sel.genuine.level) rd
  obtain ⟨α,U,_,ab,stage,_,_,_,_,_,lower⟩ := gh_norm_same_tag_earlier_stage Z lim
    sel.genuine.seed.transitive sel.genuine.level bs.reals.1 wd sel.genuine.tagInLevel rs
    ⟨r,z,rr,er z ze,(read z (er z ze)).mp ze⟩
  exact gh_norm_selected_no_earlier_row Z bs dc idx xr sel ab stage rr er yes least
    (fun z' zr => (read z' zr).trans (lower r z' rr zr).symm)

#print axioms gh_norm_selected_stage_not_limit
end UltimateL.Intro.RankMarker
