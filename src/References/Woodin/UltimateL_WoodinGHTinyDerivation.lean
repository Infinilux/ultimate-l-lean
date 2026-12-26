import UltimateL_WoodinGHTinyBase

/-! In ZF, no regular uncountable cut bounds the original decoding height
of every OD real by ω+1. One diagonal works simultaneously over all real seeds. -/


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
variable {o d x y z u v h f g j i k l m n p s r E H R A U V D L G P : M.Domain}
variable {α β c q t Q Y' x' v' : M.Domain}

set_option maxHeartbeats 3800000 in
set_predicate GhTinyObstruction / ghTinyObstruction_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w R κ, baire_sat_l(w,R) → w ∈ κ → Formula.satisfies_isRegularCardinal_iff(κ) →
    ∃ x ∈ R, Od_d(x) ∧ ∀ A p T V, A ⊆ R → pair_sat_l(p,A,R) → tc_sat_l(p,T) →
      Relative.ja_value_sat_l(T,κ,V) → ∀ Y q, Formula.satisfies_isTransitive_iff(Y) →
        rd_closed_sat_l(Y) → V ⊆ Y → GhCutDecodes(Y,q,x) → ¬ GhHfHeight(w,q)⟫

noncomputable def ghTinyObstructionSentence : Sentence :=
  Sentence.ofFormula ghTinyObstruction_m ghTinyObstruction_m_freeClosed

set_option maxHeartbeats 2800000 in
theorem gh_tiny_obstruction_derivation : Derives ZF ghTinyObstructionSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro N W f
  apply (ghTinyObstruction_sat_l W (⟨Fin.elim0,f⟩ : Env N 0)).mpr
  intro w R κ real wk reg
  obtain ⟨x,xr,od,miss⟩ := gh_tiny_obstruction W real wk reg
  refine ⟨x,xr,od,?_⟩
  intro A p T V ar pair tc lev Y q ty ry vy dec
  exact miss A T V ar ⟨p,pair,tc⟩ ⟨reg.isCardinal.1,lev⟩ Y q ty ry vy
    ((gh_cut_decodes ty).mp dec)

#print axioms gh_tiny_obstruction_derivation
end UltimateL.Intro.RankMarker
