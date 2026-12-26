import UltimateL_WoodinGHCommonBound

/-! A dichotomy in all the relative models of a trace counterexample.
Either every subset of the reals is presented, or there is a first
missing signed degree. In the second case a single β below Θ suffices
for every presentation up to replacement by an equivalent table. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open InnerModel.Relative UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge
open UltimateL.Intro.WeakCollapse

set_option maxHeartbeats 3600000 in
set_predicate GhBoundaryAt / ghBoundaryAt_m (w R θ I) in M using Z, Z.1, J :=
  ⟪(∀ Y, Y ⊆ R → GhPresented(w,R,θ,Y)) ∨
    ∃ U C, U ⊆ R ∧ ¬ GhPresented(w,R,θ,U) ∧ GhInitial(w,R,θ,C) ∧
      (∀ E, E ⊆ R → (E ∈ C ↔ ¬ GhRed_d(R,I,U,E))) ∧
      GhPoolCover(R,C) ∧ ∃ β ∈ θ, GhInitial(w,R,β,C)⟫

set_option maxHeartbeats 3600000 in
set_predicate GhBoundary / ghBoundary_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ I, baire_sat_l(w,R) → Theta(R,θ) → fseq_space_sat_l(w,w,I) → GhBoundaryAt(w,R,θ,I)⟫

noncomputable def ghBoundarySentence : Sentence :=
  Sentence.ofFormula ghBoundary_m ghBoundary_m_freeClosed

set_option maxHeartbeats 2600000 in
theorem gh_boundary_derivation :
    Derives (withWoodins traceSentence) (ghUnderSeeds ghBoundarySentence) := by
  apply gh_under_seeds_derivation
  intro V C cnt pc tr ω R A S real sub ub t B
  let L := relativeModel B S
  let Z := la_model_zf_l S B t.transitive
  let U := t.real B
  let a : L.Domain := ⟨A,t.contains_left B⟩
  have j := la_inner_l B t.transitive
  have ad := gh_trace_ad V C cnt pc tr real sub ub t
  obtain ⟨s,hs⟩ := seed_exists Z a U
  have all : ∀ x : L.Domain, La_d s x := by
    have eqs : s.val = S := (hs.image B Z j).unique B t
    have id : s = (⟨S,la_seed_l S (ZF.models_kpi_l B)⟩ : L.Domain) := Subtype.ext eqs
    rw [id]
    exact la_model_all_l B t.transitive
  have au : L.MemberSubset a U := fun x hx => sub x.val hx
  intro f
  apply (ghBoundary_sat_l Z (⟨Fin.elim0,f⟩ : Env L 0)).mpr
  intro w R' θ I up th index
  obtain ⟨w',h⟩ := Wadge.reflect_reals B Z j (r := U) real
  obtain rfl := up.1.eq_l Z.1 h.1
  have eq : R' = U := baire_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 up h
  subst R'
  have dc := gh_relative_dc C real sub t _ up.1
  have mn := gh_minimum_in_of_trace C cnt pc tr real sub ub t w
  by_cases missing : ∃ Y, L.MemberSubset Y U ∧ ¬ GhPresented Z w U θ Y
  · obtain ⟨Y,yr,no⟩ := missing
    obtain ⟨D,dr,absent,first⟩ := gh_first_omission Z up ad dc th index (mn I up index) yr no
    obtain ⟨P,initial⟩ := gh_initial Z w U θ
    have cover := gh_initial_cover Z up ad dc th index (mn I up index) initial yr no
    exact .inr ⟨D,P,dr,absent,initial,fun E er =>
      (initial E).trans ((and_iff_right er).trans (first E er)),cover,
      gh_support_bound Z up th au hs all initial cover⟩
  · exact .inl fun Y yr => Classical.byContradiction fun no => missing ⟨Y,yr,no⟩

#print axioms gh_boundary_derivation
end UltimateL.Intro.RankMarker
