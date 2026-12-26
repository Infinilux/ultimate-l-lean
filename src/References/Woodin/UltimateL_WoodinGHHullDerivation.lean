import UltimateL_WoodinGHHullCollapse

/-! ZF derives the countable elementary collapse under internal DC. The
object conclusion is a map preserving all internal formula codes, with the
collapsed carrier in the regular cut. The map itself need not be in the cut. -/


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

variable {A Z' c d n m N W r α θ : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)

set_option maxHeartbeats 4000000 in
set_predicate GhHullInCut / ghHullInCut_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w R κ D p S U, baire_sat_l(w,R) → dc_sat_l(w) → w ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → pair_sat_l(p,D,R) → tc_sat_l(p,S) →
    Relative.ja_value_sat_l(S,κ,U) → ∀ X A, Formula.satisfies_isTransitive_iff(X) →
    Formula.satisfies_isTransitive_iff(A) → (∃ u, u ∈ A) → A ⊆ X →
    Formula.satisfies_cardinalLessOrEqual_iff(A,w) → ∃ B ∈ U, ∃ j, GhHullMap(w,X,A,B,j)⟫

noncomputable def ghHullInCutSentence : Sentence :=
  Sentence.ofFormula ghHullInCut_m ghHullInCut_m_freeClosed

set_option maxHeartbeats 2800000 in
theorem gh_hull_in_cut_derivation : Derives ZF ghHullInCutSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro M W f
  apply (ghHullInCut_sat_l W (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro w R κ D p S U real dc wk reg pair tc lev X A tx ta ne ax small
  have seed : Seed (M:=M) D R S := ⟨p,pair,tc⟩
  obtain ⟨B,j,bu,h⟩ := gh_hull_in_cut W real.1 dc real wk reg seed ⟨reg.isCardinal.1,lev⟩
    tx ta ne ax small
  exact ⟨B,bu,j,h⟩

#print axioms gh_hull_in_cut_derivation
end UltimateL.Intro.RankMarker
