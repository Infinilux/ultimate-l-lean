import UltimateL_WoodinGHCodingChoices
import UltimateL_Intro_ReflectionSchema

/-! Object-theory coding lemma in ZF + AD, for each partial
real norm onto an ordinal. No choice axiom is included. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhCoding / ghCoding_m () bound in M using Z.1, J, K :=
  ⟪∀ w R θ F, baire_sat_l(w,R) → KP.ord0_sat_l(θ) →
    (∀ x i j, rd_entry0_sat_l(x,i,F) → rd_entry0_sat_l(x,j,F) → GhEqual(i,j)) →
    (∀ i ∈ θ, ∃ x ∈ R, rd_entry0_sat_l(x,i,F)) →
    ∃ V, ∀ S, S ⊆ θ → ∃ p ∈ R, ∀ i ∈ θ,
      (i ∈ S ↔ ∃ x ∈ R, rd_entry0_sat_l(p,x,V) ∧ rd_entry0_sat_l(x,i,F))⟫

noncomputable def ghCodingSentence : Sentence :=
  Sentence.ofFormula ghCoding_m ghCoding_m_freeClosed

theorem gh_coding_derivation : Derives ZFAD ghCodingSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext (.zf .extensionality))
  intro V C
  have D : V.Models ZF := ⟨C.1,fun s hs => C.2 s (.zf hs)⟩
  have ad := (ad_axiom_sat_l (ZF.modelsKP D)).mp (C.2 _ .ad)
  intro f
  apply (ghCoding_sat_l D (⟨Fin.elim0,f⟩ : Env V 0)).mpr
  intro w R θ F real ord fn surj
  exact gh_subset_chart D real ad ord fn surj

include Z in
theorem gh_subset_surjection {ω R η F P : M.Domain} (real : Baire_d J ω R) (ad : AD_d J)
    (ord : M.IsOrdinal η) (fn : ∀ x i j, Rd_entry_d (M := M) x i F → Rd_entry_d x j F → i = j)
    (surj : ∀ i, M.mem i η → ∃ x, M.mem x R ∧ Rd_entry_d x i F)
    (pow : M.IsPowerSetOf P η) :
    ∃ G, M.IsSetFunctionFromTo J G R P ∧ M.IsSetSurjectiveOnto J G R P := by
  obtain ⟨V,chart⟩ := gh_subset_chart Z real ad ord fn surj
  obtainₛ (point) G,gf,read := ⟪p ∈ R ↦ S ∈ P | ∀ i, i ∈ S ↔ i ∈ η ∧
    ∃ x ∈ R, rd_entry0_sat_l(p,x,V) ∧ rd_entry0_sat_l(x,i,F)⟫ using J
  case value =>
    intro p _
    obtainₛ S,s := ⟪i ∈ η | ∃ x ∈ R, rd_entry0_sat_l(p,x,V) ∧ rd_entry0_sat_l(x,i,F)⟫
    exact ⟨S,(pow S).mpr (fun i h => ((s i).mp h).1),s,
      fun T t => Z.1.eq_of_same_members S T fun i => (s i).trans (t i).symm⟩
  refine ⟨G,gf,fun S sp => ?_⟩
  have sub := (pow S).mp sp
  obtain ⟨p,pr,code⟩ := chart S sub
  exact ⟨p,pr,(read p S).mpr ⟨pr,fun i => ⟨fun h =>
    ⟨sub i h,(code i (sub i h)).mp h⟩,fun h => (code i h.1).mpr h.2⟩⟩⟩

#print axioms gh_coding_derivation
#print axioms gh_subset_surjection
end UltimateL.Intro.RankMarker
