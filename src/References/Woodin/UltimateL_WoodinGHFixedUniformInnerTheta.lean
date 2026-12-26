import UltimateL_WoodinGHFixedSmallerTheta
import UltimateL_WoodinGHOrdinalBound

/-!
One strict bound on all smaller same-real thetas.
-/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Levy
open UltimateL.Intro.RankMarker

open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Measure FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z

variable {w R κ A S U Y α X B D F V i T C E q x b : M.Domain}
variable {β η Y₁ W₀ I f g z : M.Domain}

variable (real : Baire_d J w R) (ad : AD_d J)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (lev : Ja_d (M:=M) S β U) (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)

include real ad ar seed lev ready in
/-- The ordinal is uniform in the choice of the inner model and depends only
on the original carrier and its internal set covering all its real sets. -/
theorem gh_fixed_uniform_inner_theta (xu : M.mem X U)
    (all : ∀ D, M.mem D U → M.MemberSubset D R → M.mem D X) :
    ∃ b, M.mem b β ∧ ∀ {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
      {v r j : N.Domain}, Baire_d (kp_pair_l (ZF.modelsKP W)) v r → e.map r = R →
      (∀ D, e.map D ≠ A) → Theta (kp_pair_l (ZF.modelsKP W)) r j → M.MemberSubset (e.map j) b := by
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  obtain ⟨b,bb,bd⟩ := gh_ordinal_bound Z real idx ar seed lev su ready xu all
  refine ⟨b,bb,?_⟩
  intro N W e v r j low same out th
  subst R
  have vw := KP.kp_omega_image_eq_l (ZF.modelsKP W) K e.map e.inj e.full low.1 real.1
  have up : Baire_d J (e.map v) (e.map r) := vw.symm ▸ real
  exact gh_fixed_smaller_theta Z W e up low ad ar out seed
    (ja_transitive_l S P₀ seed.transitive lev.2) su ready th (lev.1.mem bb) bd

#print axioms gh_fixed_uniform_inner_theta

end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
