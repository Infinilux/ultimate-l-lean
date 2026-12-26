import UltimateL_WoodinGHPackAll
import UltimateL_WoodinGHCutDerivation

/-! In ZF every successor height above omega admits recovery of the
original full assignment space from the relative rank alone. -/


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

set_option maxHeartbeats 3700000 in
set_predicate GhPackSpace / ghPackSpace_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R κ A p S U, baire_sat_l(w,R) → w ∈ κ → Formula.satisfies_isRegularCardinal_iff(κ) →
    pair_sat_l(p,A,R) → tc_sat_l(p,S) → Relative.ja_value_sat_l(S,κ,U) →
    ∀ Y α β X E, Formula.satisfies_isTransitive_iff(Y) → rd_closed_sat_l(Y) → U ⊆ Y →
    Formula.satisfies_isSuccessor_iff(α,β) → w ∈ α → GhCutRankAt(Y,α,X) → E ∈ Y →
    (∀ f ∈ Y, f ∈ E ↔ Formula.satisfies_isFunctionFromTo_iff(f,w,X)) → X ∈ U → E ∈ U⟫

noncomputable def ghPackSpaceSentence : Sentence :=
  Sentence.ofFormula ghPackSpace_m ghPackSpace_m_freeClosed

set_option maxHeartbeats 2600000 in
theorem gh_pack_space_derivation : Derives ZF ghPackSpaceSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro V W f
  apply (ghPackSpace_sat_l W (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R κ A p S U real wk reg pair clos lev Y α β X E ty ry uy suc wa rank ey space xu
  have seed : Seed (M:=V) A R S := ⟨p,pair,clos⟩
  have ju : Ja_d (M:=V) S κ U := ⟨reg.isCardinal.1,lev⟩
  obtain ⟨D,dy,F,fy,cert⟩ := rank
  exact gh_pack_all_successors W real wk reg seed ju ty ry uy ⟨D,F,dy,fy,cert⟩ suc wa ⟨ey,space⟩ xu

#print axioms gh_pack_space_derivation
end UltimateL.Intro.RankMarker
