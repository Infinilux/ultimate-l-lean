import UltimateL_WoodinGHPoolAlphabet
import UltimateL_WoodinGHProjectionDerivation
import UltimateL_WoodinGHTraceHeight

/-! Object-language uniform measure bounds in the relative models
that occur in the trace obstruction. Only the original table is given;
there is no definability condition on it. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open InnerModel.Relative UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge
open UltimateL.Intro.WeakCollapse
variable {ω R A S θ P I C F Y q V : M.Domain} (real : Baire_d J ω R)
    (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ x, La_d S x) (th : Theta J R θ)
    (index : Fseq_space_d J ω ω I)
    (minimum : ∀ T, Fseq_space_d J ω ω T → GhDegreeMinimum Z R T)

set_predicate GhPoolBound / ghPoolBound_m (w P D κ p) in M using Z, Z.1 :=
  ⟪∀ F, (∀ s U, rd_entry0_sat_l(s,U,F) → U ∈ D) → GhRowLaw(w,P,F) →
    ∀ s n U, n ∈ w → Fn0_d(n,w,s) → rd_entry0_sat_l(s,U,F) →
      ∃ X G δ q, Rq_words_d(n,P,X) ∧ rq_ordinal_spec_sat_l(X,κ,U,G,δ,q) ∧ δ ⊆ p⟫

set_option maxHeartbeats 2100000 in
set_predicate GhUniformPool / ghUniformPool_m () bound in M using Z, Z.1, J, K :=
  ⟪∀ w R θ, baire_sat_l(w,R) → Theta(R,θ) → Formula.satisfies_isRegularCardinal_iff(θ) ∧
    ∀ P ∈ θ, ∀ I C F, fseq_space_sat_l(w,w,I) → Fn0_d(I,C,F) → GhRowLaw(w,P,F) →
      ∃ D β H, Od_d(D) ∧ β ∈ θ ∧ Od_d(H) ∧ Formula.satisfies_isBijectionFromTo_iff(H,D,β) ∧
        (∀ s U, rd_entry0_sat_l(s,U,F) → U ∈ D) ∧
        (∀ U ∈ D, GhPoolMeasure(w,P,U) ∧ Od_d(U)) ∧
        ∀ κ ∈ θ, w ∈ κ → ∃ p ∈ θ, GhPoolBound(w,P,D,κ,p)⟫

noncomputable def ghUniformPoolSentence : Sentence :=
  Sentence.ofFormula ghUniformPool_m ghUniformPool_m_freeClosed

noncomputable def ghUnderSeeds (φ : Sentence) : Sentence :=
  Sentence.ofFormula (.forallE (.imp reflectSeed_m
    (rel jensenClass φ.formula .newest Fin.elim0)))
    ⟨reflectSeed_m_freeClosed,rel_sentence_closed jensenClass φ⟩

theorem gh_under_seeds_derivation (φ : Sentence)
    (holds : GhTraced fun {N} _ _ => N.SatisfiesSentence φ) :
    Derives (withWoodins traceSentence) (ghUnderSeeds φ) := by
  apply withWoodins_derive
  intro V C cnt pc tr
  let B := ZFC.models_zf_l C
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (Formula.satisfies_forall_iff _ _).mpr
  intro S
  apply (Formula.satisfies_imp_iff _ _ _).mpr
  intro hs
  obtain ⟨w,R,A,p,hr,sub,ub,hp,ht⟩ :=
    (ReflectSeed_sp_rule B ((⟨Fin.elim0,f⟩ : Env V 0).push S)).mp hs
  apply ((jensen_class B ht.1).sentence φ ((⟨Fin.elim0,f⟩ : Env V 0).push S) .newest rfl).mpr
  exact holds V C cnt pc tr hr sub ub ⟨p,hp,ht⟩

set_option maxHeartbeats 2500000 in
theorem gh_uniform_pool_derivation :
    Derives (withWoodins traceSentence) (ghUnderSeeds ghUniformPoolSentence) := by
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
  apply (ghUniformPool_sat_l Z (⟨Fin.elim0,f⟩ : Env L 0)).mpr
  intro w R' θ up th
  obtain ⟨w',h⟩ := Wadge.reflect_reals B Z j (r := U) real
  obtain rfl := up.1.eq_l Z.1 h.1
  have eq : R' = U := baire_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 up h
  subst R'
  have dc := gh_relative_dc C real sub t _ up.1
  have mn := gh_minimum_in_of_trace C cnt pc tr real sub ub t w
  refine ⟨gh_theta_regular Z up au hs all th,?_⟩
  intro P pt I X F idx tab rows
  obtain ⟨D,od,pool,each,G,gf,onto⟩ := gh_od_measure_pool Z up au hs all th idx
    (fun T => mn T up) ad dc pt tab rows
  obtain ⟨β,H,bt,oh,bij⟩ := gh_pool_numbering Z up.1 od (fun x hx => (each x hx).2) th gf onto
  refine ⟨D,β,H,od,bt,oh,bij,pool,each,fun κ kt wk => ?_⟩
  obtain ⟨p,small,alpha⟩ := gh_pool_alphabet Z up th ad dc pt wk kt gf onto
  refine ⟨p,small,fun T range law i n μ nw fn hit => ?_⟩
  obtain ⟨B',E,δ,q,xs,chart,bd⟩ := alpha T range law i n μ nw fn hit
  exact ⟨B',E,δ,q,xs,(rq_ordinal_spec_l Z).mpr chart,bd⟩

#print axioms gh_under_seeds_derivation
#print axioms gh_uniform_pool_derivation
end UltimateL.Intro.RankMarker
