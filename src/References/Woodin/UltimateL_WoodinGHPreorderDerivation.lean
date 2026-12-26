import UltimateL_WoodinGHPresentedNorm
import UltimateL_WoodinGHWilsonTree

/-! The prewellordering criterion for measure codes and homogeneous presentations. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open InnerModel.Relative UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge
open UltimateL.Intro.WeakCollapse

set_option maxHeartbeats 3500000 in
set_predicate GhPreorderClosure / ghPreorderClosure_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    ∀ P ∈ θ, Formula.satisfies_isInfiniteCardinal_iff(w,P) → GhPresentedNorm(w,R,θ,P) →
      GhMatrix(w,R,θ,P) ∧ GhMeasureCover(w,R,P) ∧
      ∀ Q H T, Formula.satisfies_isCartesianProduct_iff(Q,w,P) →
        fseq_space_sat_l(w,Q,H) → Tree_d(H,T) →
        ∀ A, A ⊆ R → (∀ x, Fn0_d(w,w,x) → (tp_projection_sat_l(w,w,Q,H,T,x) ↔ x ∈ A)) →
          GhPresented(w,R,θ,A) ∧ GhRawHom(w,θ,A)⟫

noncomputable def ghPreorderClosureSentence : Sentence :=
  Sentence.ofFormula ghPreorderClosure_m ghPreorderClosure_m_freeClosed

set_option maxHeartbeats 2400000 in
theorem gh_preorder_derivation : Derives ZFAD ghPreorderClosureSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have Z : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP Z)).mp (C.2 _ .ad)
  intro f
  apply (ghPreorderClosure_sat_l Z (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real dc th P pt inf norm
  have matrix := gh_matrix_of_preorder Z real ad dc th inf norm
  have cover := gh_incidence_cover Z real ad dc th pt matrix
  refine ⟨matrix,cover,?_⟩
  intro Q H T pair space tree E er test
  have pos := gh_wilson_tree Z dc real ad th pt pair space cover er tree test
  exact ⟨pos,gh_denormalize Z real ad dc th pos⟩

#print axioms gh_preorder_derivation
end UltimateL.Intro.RankMarker
