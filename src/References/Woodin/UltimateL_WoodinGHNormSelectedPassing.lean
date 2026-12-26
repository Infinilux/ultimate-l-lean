import UltimateL_WoodinGHNormSelectedPowerset
import UltimateL_WoodinGHNormRudWadge
import UltimateL_WoodinGHSlidingMinimum

/-! The actual successful row belongs to its *selected* successor. Its
real part strictly contains the real part of the original exclusion cut.
Neither the two seeds nor the two Jensen stages are identified. -/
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
set_option maxHeartbeats 2500000

theorem gh_norm_selected_passing_in_stage {b : Basis M} {R x f g H B P S β U t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t) :
    M.TransitiveSet U ∧ Rd_closed_d U ∧ M.mem R U ∧
    ∃ E, M.mem E U ∧ M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R := by
  obtain ⟨α,oa,succ⟩ := gh_norm_selected_stage_successor Z bs dc idx xr sel
  obtain ⟨V,v⟩ := ja_value_exists_l S P₀ α
  have lev := sel.genuine.level
  have rud := (jh_step_spec_l P₀ (ja_successor_l S P₀ oa succ v lev.2)).1
  have seed := sel.genuine.seed
  have ru : M.mem R U := by
    obtain ⟨p,pr,tc⟩ := seed
    exact ja_seed_l S P₀ lev.2 R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl)))
  have tr := ja_transitive_l S P₀ seed.transitive lev.2
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z bs.reals rud ru
  obtain ⟨T,L,G,_,_,_,fr,base,tags,_⟩ := gh_norm_selected_actual_chart Z sel
  obtain ⟨r,E,rr,er,goal,_,read⟩ := gh_norm_raw_passing_stage_row Z bs.reals idx xr fr.1 base tags sel.legal_core.1
  obtain ⟨z,ze⟩ := gh_norm_fixed_goal_inhabited Z bs.reals dc idx xr er goal
  obtain ⟨F,hit,fn,Y,edge,_⟩ := (gh_norm_stage_cell_fixed Z tr rud wu sel.genuine.tagInLevel
    (tr R ru r rr) (tr R ru z (er z ze))).mp ((read z (er z ze)).mp ze)
  have look := gh_norm_stage_same_tag Z tr rud bs.reals.1 wu hit fn
  have yu := (rd_entry_transitive_l tr hit.2.1 edge).2
  obtain ⟨C,cu,cm⟩ := rud.exists_l K .diff ru yu ru
  obtain ⟨D,du,dm⟩ := rud.exists_l K .diff ru cu ru
  have eq : E=D := by
    apply Z.1.eq_of_same_members
    intro y
    by_cases yr : M.mem y R
    · have readY : M.mem y E ↔ M.mem y Y := by
        refine (read y yr).trans ((look r y (tr R ru r rr) (tr R ru y yr)).trans ⟨?_,fun yY=>⟨Y,edge,yY⟩⟩)
        rintro ⟨Y',en,hy⟩
        exact fn.2 _ _ _ en edge ▸ hy
      have neg : M.mem y C ↔ ¬ M.mem y Y := (cm y).trans (and_iff_right yr)
      exact readY.trans ((dm y).trans ((and_iff_right yr).trans ((not_congr neg).trans Classical.not_not))).symm
    · exact iff_of_false (fun ye=>yr (er y ye)) (fun yd=>yr ((dm y).mp yd).1)
  exact ⟨tr,rud,ru,E,eq ▸ du,er,goal⟩

theorem gh_norm_selected_extends_old_reals {b : Basis M} {R x f g H B P S β U t E A S₀ U₀ β₀ ζ : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β U t)
    (old : GhSlidingMinimum Z b.w R b.T x f g E A S₀ U₀ β₀ ζ) :
    (M.mem E U ∧ ¬ M.mem E U₀) ∧ ∀ Y, M.MemberSubset Y R → M.mem Y U₀ → M.mem Y U := by
  obtain ⟨tr,rud,ru,D,du,dr,pass⟩ := gh_norm_selected_passing_in_stage Z bs dc idx xr sel
  obtain ⟨er,_,least,_,_,_,_,_,_,_,out,_,_,_,P',a,W,rk,ez,cut⟩ := old
  have inside := gh_norm_rud_signed_downward Z bs.reals idx bs.finite tr rud ru du er dr (least D dr pass)
  refine ⟨⟨inside,out⟩,?_⟩
  intro Y yr yo
  have yp := (rk.1 Y).mpr yr
  obtain ⟨ρ,ra,ye⟩ := rk.2.2.1.2.1 Y yp
  have h := rk.2.2.1.bound_l ez
  have red := ((rk.2.2.2.2 Y yp E h.1 ρ ra ζ h.2 ye ez).mpr ((cut Y ρ ye).mp yo)).1
  exact gh_norm_rud_continuous_preimage Z bs.reals idx tr rud ru inside yr er red

#print axioms gh_norm_selected_passing_in_stage
#print axioms gh_norm_selected_extends_old_reals
end UltimateL.Intro.RankMarker
