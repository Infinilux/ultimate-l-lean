import UltimateL_WoodinGHNormNativePowerset
import UltimateL_WoodinGHNormSelectedSuccessor

/-! The selected stage of an actual admitted packet, with no extra size
or positive-cell input, contains a set collecting every one of its real sets. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead
set_option maxHeartbeats 1800000

theorem gh_norm_selected_native_powerset {b : Basis M} {R x f g H B P S β U t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t) :
    ∃ Q, M.mem Q U ∧ ∀ A, M.mem A Q ↔ M.mem A U ∧ M.MemberSubset A R := by
  obtain ⟨α,oa,succ⟩ := gh_norm_selected_stage_successor Z bs dc idx xr sel
  obtain ⟨V,v⟩ := ja_value_exists_l S P₀ α
  have lev := sel.genuine.level
  have rud := (jh_step_spec_l P₀ (ja_successor_l S P₀ oa succ v lev.2)).1
  have seed := sel.genuine.seed
  have ru : M.mem R U := by
    obtain ⟨p,pr,tc⟩ := seed
    exact ja_seed_l S P₀ lev.2 R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl)))
  have tr := ja_transitive_l S P₀ seed.transitive lev.2
  obtain ⟨T,L,G,_,_,_,fr,base,tags,_⟩ := gh_norm_selected_actual_chart Z sel
  obtain ⟨r,E,rr,er,goal,_,read⟩ := gh_norm_raw_passing_stage_row Z bs.reals idx xr fr.1 base tags sel.legal_core.1
  obtain ⟨z,ze⟩ := gh_norm_fixed_goal_inhabited Z bs.reals dc idx xr er goal
  exact gh_norm_positive_native_powerset Z bs.reals tr rud ru sel.genuine.tagInLevel rr (er z ze) ((read z (er z ze)).mp ze)

#print axioms gh_norm_selected_native_powerset
end UltimateL.Intro.RankMarker
