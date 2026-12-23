import UltimateL_WoodinGHParameterCarrier

/-! The parameter carrier theorem in the original ZF derivation kernel, with the two projections and exact membership on all representatives. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

set_predicate GhParameterIndex / ghParameterIndex_m (w f g) in M using Z, Z.1, K, J :=
  ⟪Fn0_d(w,w,f) ∧ Fn0_d(w,w,g) ∧
    ∀ k i j, rd_entry0_sat_l(k,i,f) ∧ rd_entry0_sat_l(k,j,g) ↔ i ∈ w ∧ j ∈ w ∧ oc_pair_sat_l(i,j,k)⟫

set_predicate GhParameterProjection / ghParameterProjection_m (w p B) in M using Z, Z.1, K, J :=
  ⟪∃ Q H T, Formula.satisfies_isCartesianProduct_iff(Q,w,p) ∧ fseq_space_sat_l(w,Q,H) ∧
    Tree_d(H,T) ∧ ∀ x, Fn0_d(w,w,x) → (tp_projection_sat_l(w,w,Q,H,T,x) ↔ x ∈ B)⟫

set_predicate GhParameterTrees / ghParameterTrees_m (w R B) in M using Z, Z.1, K, J :=
  ⟪B ⊆ R ∧ ∃ N a b, (∀ y, y ∈ N ↔ y ∈ R ∧ y ∉ B) ∧
    Formula.satisfies_isOrdinal_iff(a) ∧ GhParameterProjection(w,a,B) ∧
    Formula.satisfies_isOrdinal_iff(b) ∧ GhParameterProjection(w,b,N)⟫

set_option maxHeartbeats 4400000 in
set_predicate GhParameterCarrier / ghParameterCarrier_m (w R f g T) in M using Z, Z.1, K, J :=
  ⟪∃ P F B, wc_map_sat_l(R,P,T,F) ∧
    (∀ a b u v, rd_entry0_sat_l(a,u,F) → rd_entry0_sat_l(b,v,F) → (rd_entry0_sat_l(a,b,P) ↔ u ∈ v)) ∧
    (∀ a b, rd_entry0_sat_l(a,b,P) ↔ a ∈ R ∧ b ∈ R ∧ ∃ c, GhCodePair(w,f,g,a,b,c) ∧ c ∈ B) ∧
    GhParameterTrees(w,R,B)⟫

set_option maxHeartbeats 3500000 in
set_predicate GhParameterLaw / ghParameterLaw_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w R x f g, baire_sat_l(w,R) → x ∈ R → GhParameterIndex(w,f,g) →
    ∃ T, R ∈ T ∧ x ∈ T ∧ f ∈ T ∧ g ∈ T ∧ GhParameterCarrier(w,R,f,g,T)⟫

noncomputable def ghParameterSentence : Sentence :=
  Sentence.ofFormula ghParameterLaw_m ghParameterLaw_m_freeClosed

theorem gh_parameter_derivation : Derives ZF ghParameterSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro M Z env
  apply (ghParameterLaw_sat_l Z (⟨Fin.elim0,env⟩ : Env M 0)).mpr
  rintro w R x f g real xr ⟨ff,gf,pair⟩
  exact gh_parameter_carrier Z real (f:=f) (g:=g) ⟨ff,gf,pair⟩ xr

#print axioms gh_parameter_derivation
end UltimateL.Intro.RankMarker
