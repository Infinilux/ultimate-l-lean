import UltimateL_WoodinGHCutAssignments
import UltimateL_WoodinGHCutDerivation

/-! An object-language consequence for uncountable-cofinality rank levels.
The assignment space of the original Y belongs to every genuine limit
Jensen stage containing X. -/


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

set_option maxHeartbeats 2900000 in
set_predicate GhCutSpace / ghCutSpace_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w α ν Y X E S b C, Formula.satisfies_isLimitOrdinal_iff(α) →
    Formula.satisfies_isCofinality_iff(ν,α) → w ∈ ν → w ∈ α →
    Formula.satisfies_isTransitive_iff(Y) → X ∈ Y → GhCutRankAt(Y,α,X) → E ∈ Y →
    (∀ f ∈ Y, f ∈ E ↔ Formula.satisfies_isFunctionFromTo_iff(f,w,X)) →
    Formula.satisfies_isLimitOrdinal_iff(b) → Formula.satisfies_isTransitive_iff(S) →
    Relative.ja_value_sat_l(S,b,C) → X ∈ C → E ∈ C⟫

noncomputable def ghCutSpaceSentence : Sentence :=
  Sentence.ofFormula ghCutSpace_m ghCutSpace_m_freeClosed

set_option maxHeartbeats 2000000 in
theorem gh_cut_space_derivation : Derives ZF ghCutSpaceSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro V W f
  apply (ghCutSpace_sat_l W (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w α ν Y X E S b C lim cf wn wa ty xy rank ey space lb tr lev xc
  obtain ⟨D,dy,F,fy,cert⟩ := rank
  exact gh_cut_assignments W cf wn wa lim ty xy ⟨D,F,dy,fy,cert⟩ ey space lb tr ⟨lb.1,lev⟩ xc

#print axioms gh_cut_space_derivation
end UltimateL.Intro.RankMarker
