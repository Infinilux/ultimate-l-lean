import UltimateL_WoodinGHFirstUnion

/-! The local coding theorem, with the entire wellordered-union alternative in the object language. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open InnerModel.Relative UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge
open UltimateL.Intro.WeakCollapse Pmax

set_option maxHeartbeats 4400000 in
set_predicate GhLocalCoding / ghLocalCoding_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → dc_sat_l(w) → Theta(R,θ) →
    (∀ κ, GhLocalNorm(w,R,θ,κ) → (∃ j ∈ κ, GhEqual(j,j)) →
      ∀ X, Formula.satisfies_cardinalLessOrEqual_iff(X,κ) → GhPlainChart(w,R,θ,X)) ∧
    ∀ Λ, Formula.satisfies_isOrdinal_iff(Λ) → ¬ GhUnionClosed(w,R,θ,Λ) →
      ∃ κ, κ ⊆ Λ ∧ ¬ GhUnionClosed(w,R,θ,κ) ∧ (∀ i ∈ κ, GhUnionClosed(w,R,θ,i)) ∧
        Formula.satisfies_isInfiniteCardinal_iff(w,κ) ∧ κ ∈ θ ∧ GhLocalNorm(w,R,θ,κ) ∧
          (∀ X, Formula.satisfies_cardinalLessOrEqual_iff(X,κ) → GhPlainChart(w,R,θ,X)) ∧
          ∀ P, Formula.satisfies_cardinalLessOrEqual_iff(P,κ) →
            ∀ D, fseq_space_sat_l(w,P,D) → GhPlainChart(w,R,θ,D)⟫

noncomputable def ghLocalCodingSentence : Sentence :=
  Sentence.ofFormula ghLocalCoding_m ghLocalCoding_m_freeClosed

set_option maxHeartbeats 2800000 in
theorem gh_local_coding_derivation : Derives ZFAD ghLocalCodingSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have Z : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP Z)).mp (C.2 _ .ad)
  intro f
  apply (ghLocalCoding_sat_l Z (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ real dc th
  constructor
  · rintro κ norm ⟨j,jk,_⟩ X size
    exact gh_local_norm_chart Z real ad dc th ⟨j,jk⟩ size norm
  intro Λ o fail
  obtain ⟨κ,ok,le,bad,small⟩ := gh_first_union Z o fail
  exact ⟨κ,le,bad,small,gh_exit_package Z real ad dc th ok small bad⟩

#print axioms gh_local_coding_derivation
end UltimateL.Intro.RankMarker
