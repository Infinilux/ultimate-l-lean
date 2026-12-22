import UltimateL_WoodinGHSelectTemplate
import UltimateL_WoodinGHPoolDerivation

/-! A presented witness suffices for OD homogeneous selection in
the relative models of a trace counterexample. This does not assume
the input pool is OD or has already been numbered. -/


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


variable (φ : Rt_form_m 4)
attribute [local simp] ghRTFour_m_freeClosed

set_option maxHeartbeats 1600000 in
set_predicate GhPresented / ghPresented_m (w R θ Y) in M using J, Z.1 :=
  ⟪∃ P ∈ θ, ∃ I F, fseq_space_sat_l(w,w,I) ∧ GhPresentation(w,P,I,F) ∧ GhAcceptedSet(w,R,P,F,Y)⟫

set_option maxHeartbeats 2200000 in
set_predicate GhSelectTest / ghSelectTest_m (w R θ) in M using Z, Z.1, J, φ :=
  ⟪∀ x ∈ R, ∀ f ∈ R, ∀ g ∈ R, ∀ z ∈ R, Od_d(x) → Od_d(f) → Od_d(g) → Od_d(z) →
    ∀ Y, GhPresented(w,R,θ,Y) → ghRTFour_sat_l(Y,R,z,x,f,g) →
      ∃ B, B ⊆ R ∧ GhHomBelow(w,θ,B) ∧ ghRTFour_sat_l(B,R,z,x,f,g)⟫

include real sub seed all th minimum in
theorem gh_select_of_table (ad : AD_d J) (dc : Dc_d J ω) : GhSelectTest Z φ ω R θ := by
  rintro x xr f fr g gr z zr odx odf odg odz Y ⟨P,pt,I,F,idx,pres,r⟩ yes
  obtain ⟨C,tab⟩ := pres.1
  obtain ⟨D,od,pool,each,G,gf,onto⟩ := gh_od_measure_pool Z real sub seed all th idx
    minimum ad dc pt tab pres.2.1
  obtain ⟨β,H,bt,oh,bij⟩ := gh_pool_numbering Z real.1 od (fun x hx => (each x hx).2) th gf onto
  have num : GhNumbered Z θ D := ⟨od,β,bt,H,oh,bij⟩
  have oi := gh_words_od Z real.1 (od_ordinal_l Z (real.1.isOrdinal K)) idx
  obtain ⟨X,ox,fam⟩ := gh_family Z real.1 (th.1.mem pt) oi od
  have fx := gh_in_family Z fam pres pool
  obtain ⟨B,b,h,k,_⟩ := gh_select_template Z real ad dc th pt idx ox fam num xr fr gr zr odx odf odg odz φ fx r yes
  exact ⟨B,b,h,k⟩

set_option maxHeartbeats 2000000 in
set_predicate GhSelection / ghSelection_m () bound in M using Z, Z.1, J, K, φ :=
  ⟪∀ w R θ, baire_sat_l(w,R) → Theta(R,θ) → GhSelectTest(w,R,θ)⟫

noncomputable def ghSelectionSentence : Sentence :=
  Sentence.ofFormula (ghSelection_m φ) (ghSelection_m_freeClosed φ)

set_option maxHeartbeats 2500000 in
theorem gh_selection_derivation :
    Derives (withWoodins traceSentence) (ghUnderSeeds (ghSelectionSentence φ)) := by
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
  apply (ghSelection_sat_l Z φ (⟨Fin.elim0,f⟩ : Env L 0)).mpr
  intro w R' θ up th
  obtain ⟨w',h⟩ := Wadge.reflect_reals B Z j (r := U) real
  obtain rfl := up.1.eq_l Z.1 h.1
  have eq : R' = U := baire_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 up h
  subst R'
  have dc := gh_relative_dc C real sub t _ up.1
  have mn := gh_minimum_in_of_trace C cnt pc tr real sub ub t w
  exact gh_select_of_table Z up au hs all th (fun T => mn T up) φ ad dc

#print axioms gh_select_of_table
#print axioms gh_selection_derivation
end UltimateL.Intro.RankMarker
