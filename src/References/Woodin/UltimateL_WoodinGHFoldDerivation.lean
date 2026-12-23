import UltimateL_WoodinGHFoldCounted

/-! Object-level ZF proof of closure under hereditarily countable objects.
The larger diagram lemma is expressed using the original injection witness. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {D E H R U V L G P Q Y' o p q t f g h i j k l s u v x y z F' μ : M.Domain}

set_option maxHeartbeats 2800000 in
set_predicate GhHCCut / ghHCCut_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w R κ A p S U, baire_sat_l(w,R) → w ∈ κ → Formula.satisfies_isRegularCardinal_iff(κ) →
    pair_sat_l(p,A,R) → tc_sat_l(p,S) → Relative.ja_value_sat_l(S,κ,U) →
    ∀ x T h, Kc_cover_d(w,T,h,x) → T ⊆ U⟫

noncomputable def ghHCCutSentence : Sentence :=
  Sentence.ofFormula ghHCCut_m ghHCCut_m_freeClosed

set_option maxHeartbeats 2400000 in
theorem gh_hc_cut_derivation : Derives ZF ghHCCutSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro N W f
  apply (ghHCCut_sat_l W (⟨Fin.elim0,f⟩ : Env N 0)).mpr
  intro w R κ A p S U real wk reg pair tc lev x T h cover
  have seed : Seed (M:=N) A R S := ⟨p,pair,tc⟩
  exact gh_fold_counted W real wk reg seed ⟨reg.isCardinal.1,lev⟩ cover

#print axioms gh_hc_cut_derivation
end UltimateL.Intro.RankMarker
