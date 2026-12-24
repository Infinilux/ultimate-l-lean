import UltimateL_WoodinGHNormAcceptability

/-! In this true seeded successor, internal real powerset existence is
exactly the absence of new sets of reals. This characterizes the point
at which proper microstep descent can be repeated; it does not assert
that an arbitrary earlier collapsed successor meets that condition. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
set_option maxHeartbeats 1200000

include Z in
theorem gh_norm_successor_power_iff_no_new {w R f g S α V U FS : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (ss : M.TransitiveSet S)
    (stage : Ja_d S α V) (step : Jh_step_d V U) (nz : ∃ j,M.mem j α) (rs : M.mem R S)
    (su : M.mem S U) (αu : M.mem α U) (fsu : M.mem FS U) (fs : GhNormPartialNames (M:=M) R S FS) :
    (∃ P, M.mem P U ∧ ∀ Y,M.mem Y P ↔ M.mem Y U ∧ M.MemberSubset Y R) ↔
      (∀ Y,M.MemberSubset Y R → (M.mem Y U ↔ M.mem Y V)) := by
  constructor
  · rintro ⟨P,pu,power⟩
    exact gh_norm_successor_no_new_real_sets Z real idx ss stage step nz rs su αu fsu fs pu power
  · intro same
    have tv := ja_transitive_l S P₀ ss stage.2
    obtain ⟨_,sub,vu⟩ := jh_step_spec_l P₀ step
    have ru := sub R (ja_seed_l S P₀ stage.2 R rs)
    let φ : Delta0UnarySchema 1 := {
      code := closedₛ Formula.subset .newest (.bound 1)
      delta0 := by rw [Definitional.ClosedFormula.erase_of_open];exact .atom .. }
    let ρ : Env M 1 := ⟨fun _=>R,fun _=>R⟩
    obtain ⟨P,pu,law⟩ := gh_norm_successor_separation Z tv step vu φ ρ (fun _=>ru)
    refine ⟨P,pu,fun Y=>?_⟩
    have read : M.mem Y P ↔ M.mem Y V ∧ M.MemberSubset Y R := by
      rw [law];simp only [φ,schema_read,Formula.satisfies_subset_iff];rfl
    exact read.trans ⟨fun ⟨yv,yr⟩=>⟨(same Y yr).mpr yv,yr⟩,
      fun ⟨yu,yr⟩=>⟨(same Y yr).mp yu,yr⟩⟩

theorem gh_norm_named_predecessor_power_complete_iff {V U R P : M.Domain}
    (pre : ∀ Y, M.mem Y P ↔ M.mem Y V ∧ M.MemberSubset Y R) :
    (∀ Y,M.mem Y P ↔ M.mem Y U ∧ M.MemberSubset Y R) ↔
      ∀ Y,M.MemberSubset Y R → (M.mem Y U ↔ M.mem Y V) := by
  constructor
  · intro power Y yr
    exact ⟨fun yu=>((pre Y).mp ((power Y).mpr ⟨yu,yr⟩)).1,
      fun yv=>((power Y).mp ((pre Y).mpr ⟨yv,yr⟩)).1⟩
  · intro same Y
    exact (pre Y).trans ⟨fun ⟨yv,yr⟩=>⟨(same Y yr).mpr yv,yr⟩,
      fun ⟨yu,yr⟩=>⟨(same Y yr).mp yu,yr⟩⟩

#print axioms gh_norm_successor_power_iff_no_new
#print axioms gh_norm_named_predecessor_power_complete_iff
end UltimateL.Intro.RankMarker
