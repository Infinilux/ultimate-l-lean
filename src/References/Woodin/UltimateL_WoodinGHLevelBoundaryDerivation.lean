import UltimateL_WoodinGHTreeLevelsDerivation
import UltimateL_WoodinGHBoundaryDerivation

/-! In each traced relative model, any failure of union closure has a first length and the least omitted signed degree has a representative with a concrete, increasing Martin vote. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative

set_option maxHeartbeats 4100000 in
set_predicate GhLevelBoundaryAt / ghLevelBoundaryAt_m (w R θ I κ) in M using Z, Z.1, J :=
  ⟪∃ U W, U ⊆ R ∧ ¬ GhPresented(w,R,θ,U) ∧
    (∀ E, E ⊆ R → (GhPresented(w,R,θ,E) ↔ ¬ GhRed_d(R,I,U,E))) ∧
    (∀ i ∈ κ, ∀ A, GhIndexCell(R,W,i,A) → GhPresented(w,R,θ,A)) ∧
    GhIndexUnion(R,W,κ,U) ∧ GhConcreteVote(w,R,θ,κ,W,U)⟫

set_option maxHeartbeats 3900000 in
set_predicate GhLevelBoundary / ghLevelBoundary_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ I, baire_sat_l(w,R) → Theta(R,θ) → fseq_space_sat_l(w,w,I) →
    ∀ Λ, Formula.satisfies_isOrdinal_iff(Λ) → ¬ GhUnionClosed(w,R,θ,Λ) →
      ∃ κ ∈ θ, κ ⊆ Λ ∧ (∀ i ∈ κ, GhUnionClosed(w,R,θ,i)) ∧ ¬ GhUnionClosed(w,R,θ,κ) ∧
        GhLevelBoundaryAt(w,R,θ,I,κ)⟫

noncomputable def ghLevelBoundarySentence : Sentence :=
  Sentence.ofFormula ghLevelBoundary_m ghLevelBoundary_m_freeClosed

set_option maxHeartbeats 3700000 in
theorem gh_level_boundary_derivation :
    Derives (withWoodins traceSentence) (ghUnderSeeds ghLevelBoundarySentence) := by
  apply gh_under_seeds_derivation
  intro V C cnt pc tr ω R A S real sub ub t B
  let L := relativeModel B S
  let Z := la_model_zf_l S B t.transitive
  let U := t.real B
  have j := la_inner_l B t.transitive
  have ad := gh_trace_ad V C cnt pc tr real sub ub t
  intro f
  apply (ghLevelBoundary_sat_l Z (⟨Fin.elim0,f⟩ : Env L 0)).mpr
  intro w R' θ I up th index Λ ol fail
  obtain ⟨w',h⟩ := Wadge.reflect_reals B Z j (r := U) real
  obtain rfl := up.1.eq_l Z.1 h.1
  have eq : R' = U := baire_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 up h
  subst R'
  have dc := gh_relative_dc C real sub t _ up.1
  have mn := gh_minimum_in_of_trace C cnt pc tr real sub ub t w
  obtain ⟨κ,ok,le,bad,small⟩ := gh_first_union Z ol fail
  obtain ⟨D,dr,absent,⟨W,each,law⟩,first⟩ :=
    gh_first_omission_by_levels Z up ad dc th bad index (mn I up index)
  exact ⟨κ,(gh_exit_package Z up ad dc th ok small bad).2.1,le,small,bad,D,W,
    dr,absent,first,each,law,gh_concrete_vote Z up ad dc th ok small bad each law⟩

#print axioms gh_level_boundary_derivation
end UltimateL.Intro.RankMarker
