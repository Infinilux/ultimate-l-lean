import UltimateL_WoodinGHWilsonConverse

/-! Uniform ranking criterion for the failure of countable pools.
The same κ works for all the trees over a fixed alphabet. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse

set_option maxHeartbeats 2100000 in
set_predicate GhWilsonCriterion / ghWilsonCriterion_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    ∀ P ∈ θ, ∀ Q, Formula.satisfies_isCartesianProduct_iff(Q,w,P) →
    ∃ κ ∈ θ, ∀ T x X, Fn0_d(w,w,x) → GhCountedPool(w,X) →
      ((¬ ∃ N, GhPoolTower(w,P,Q,T,X,x,N)) ↔ GhRanksForPool(w,P,Q,T,x,X,κ,θ))⟫

noncomputable def ghWilsonCriterionSentence : Sentence :=
  Sentence.ofFormula ghWilsonCriterion_m ghWilsonCriterion_m_freeClosed

set_option maxHeartbeats 1200000 in
theorem gh_wilson_criterion_derivation : Derives ZFAD ghWilsonCriterionSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have Z : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP Z)).mp (C.2 _ .ad)
  intro f
  apply (ghWilsonCriterion_sat_l Z (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real dc th P pt Q pair
  obtain ⟨H,space⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z real.1 Q
  obtain ⟨κ,kt,all⟩ := gh_common_ranks Z dc pair space real ad th pt
  exact ⟨κ,kt,fun T x X xf pool =>
    ⟨all T x X xf pool,gh_ranked_pool_bad Z real.1 dc pool⟩⟩

#print axioms gh_wilson_criterion_derivation
end UltimateL.Intro.RankMarker
