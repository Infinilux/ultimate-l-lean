import UltimateL_WoodinGHBooleanDerivation

/-! OD relations on a fixed carrier and their finite approximations. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {n : Nat} (φ : BinarySchema n)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate GhRelation / ghRelation_m (e:assign[n] A F) in M using I, φ :=
  ⟪Formula.satisfies_isRelation_iff(F) ∧
    (∀ a x, Formula.satisfies_orderedPairMem_iff(a,x,F) ↔ a ∈ A ∧ x ∈ A ∧ binary_pred_sat_l(e,a,x))⟫

noncomputable def ghRelationSchema : UnarySchema (n+1) :=
  ⟨closedₛ ghRelation_m φ (fun i => .bound ⟨i.val+2, by omega⟩) (.bound 1) .newest⟩

include Z in
theorem gh_od_relation {ω A : M.Domain} (hw : M.IsOmega ω) (ρ : Env M n)
    (R : M.Domain → M.Domain → Prop) (sat : ∀ x y, φ.denote ρ x y ↔ R x y)
    (oa : Od_d A) (od : ∀ i, Od_d (ρ.bound i)) :
    ∃ F, Od_d F ∧ ∀ x y, Rd_entry_d x y F ↔ M.mem x A ∧ M.mem y A ∧ R x y := by
  obtain ⟨F,ff,read⟩ := ZF.exists_setRelationOn_of_denote Z J φ ρ A
  refine ⟨F,?_,fun x y => (read x y).trans (and_congr_right fun _ => and_congr_right fun _ => sat x y)⟩
  apply (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
  refine ob_closed_l Z ω (ghRelationSchema φ) (ρ.push A)
    (Fin.cases (ob_of_od_l Z ω oa) (fun i => ob_of_od_l Z ω (od i))) ?_
  intro G
  have law : (ghRelationSchema φ).denote (ρ.push A) G ↔ GhRelation φ J ρ A G := by
    simp only [ghRelationSchema,schema_eval,ghRelation_sat_l φ J]
    rfl
  refine law.trans ⟨fun h => h.1.eq_of_pairMember_iff Z.1 ff.1
    (fun x y => (h.2 x y).trans (read x y).symm),?_⟩
  rintro rfl
  exact ⟨ff.1,read⟩

variable {w R I : M.Domain} (real : Baire_d J w R) (idx : Fseq_space_d J w w I)

set_predicate GhCompatible / ghCompatible_m (R H s t) in M :=
  ⟪∃ x ∈ R, ∃ y ∈ R, s ⊆ x ∧ t ⊆ y ∧ rd_entry0_sat_l(x,y,H)⟫

include real idx in
theorem gh_compatible {H : M.Domain} (oh : Od_d H) :
    ∃ B, Od_d B ∧ ∀ s t, Rd_entry_d s t B ↔ M.mem s I ∧ M.mem t I ∧
      GhCompatible (M := M) R H s t := by
  let ψ : BinarySchema 2 := ⟨closedₛ ghCompatible_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [R,H].get i,fun _ => R⟩
  apply gh_od_relation Z ψ real.1 ρ _ _
    (gh_words_od Z real.1 (od_ordinal_l Z (real.1.isOrdinal K)) idx)
    (Fin.cases (gh_baire_od Z real) (Fin.cases oh (fun i => i.elim0)))
  intro s t
  simp only [ψ,schema_eval,ghCompatible_sat_l Z.1]
  rfl

#print axioms gh_od_relation
#print axioms gh_compatible
end UltimateL.Intro.RankMarker
