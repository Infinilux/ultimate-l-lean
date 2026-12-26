import UltimateL_WoodinGHNormProperMicroDescent
import UltimateL_WoodinGHNormMicroPairSupport
import UltimateL_WoodinGHNormFamilyStageBound

/-! A genuine acceptability consequence, not merely a prepared descent:
if this seeded successor contains its set of *all* its real subsets,
it adds no real sets at all over the preceding Jensen level. In
particular the chosen canonical family's original real set itself is
already in the true predecessor. This is not an OD reading there. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1500000

include Z in
theorem gh_norm_successor_no_new_real_sets {w R f g S α V U FS P : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (ss : M.TransitiveSet S)
    (stage : Ja_d S α V) (step : Jh_step_d V U) (nz : ∃ j,M.mem j α) (rs : M.mem R S)
    (su : M.mem S U) (αu : M.mem α U) (fsu : M.mem FS U) (fs : GhNormPartialNames (M:=M) R S FS)
    (pu : M.mem P U) (power : ∀ Y,M.mem Y P ↔ M.mem Y U ∧ M.MemberSubset Y R) :
    ∀ Y,M.MemberSubset Y R → (M.mem Y U ↔ M.mem Y V) := by
  have tv := ja_transitive_l S K₁ ss stage.2
  obtain ⟨B,W,Q,tower⟩ := gh_norm_jensen_micro_tower Z real.1 tv step
  intro Y yr
  refine ⟨?_,(jh_step_spec_l K₁ step).2.1 Y⟩
  intro yu
  obtain ⟨i,X,ix,both⟩ := gh_norm_micro_at_finite Z real.1 tower [P,Y] (by simp [pu,yu])
  obtain ⟨A,H,G,C,F,γ,V',U',X',m⟩ := gh_norm_native_micro_descent Z real idx ss stage step nz rs su αu fsu fs
    pu power tower ix (both P (by simp)) [Y] (by simp [yu]) []
  have yy := m.collapse.subsets Y (m.fragment.keep Y (by simp)) (fun z zy=>ss R rs z (yr z zy))
  have yx := (m.collapse.copy.member Y X Y X' yy m.micro_image).mp (both Y (by simp))
  obtain ⟨_,_,_,tw,edge⟩ := m.micro
  have yu' := jh_step_transitive_l K₁ (ja_transitive_l S K₁ ss m.stage.2) m.successor X' (tw.inside i X' edge).1 Y yx
  exact (ja_equation_l S K₁ stage.2 Y).mpr (.inr ⟨γ,m.strictly_earlier,V',m.stage.2,U',m.successor,yu'⟩)


#print axioms gh_norm_successor_no_new_real_sets
end UltimateL.Intro.RankMarker
