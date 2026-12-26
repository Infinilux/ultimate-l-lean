import UltimateL_WoodinGHNamedSections

/-! Real-quantified definitions with a single existential set-of-reals
witness. The three fixed real parameters are the target and the two
index functions. Positive definability suffices to get the OD trace. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

def GhSigma21 (R x f g : M.Domain) (test : M.Domain → Prop) : Prop :=
  ∃ φ : Rt_form_m 4, ∀ r, M.mem r R →
    (test r ↔ ∃ D, M.MemberSubset D R ∧
      Rt_truth_d D R φ (fun i => [r,x,f,g].get i))

def GhDelta21 (R x f g E : M.Domain) : Prop :=
  GhSigma21 (M := M) R x f g (fun r => M.mem r E) ∧
  GhSigma21 (M := M) R x f g (fun r => ¬ M.mem r E)

include Z in
theorem gh_baire_od {ω R : M.Domain} (real : Baire_d J ω R) : Od_d R := by
  let φ : UnarySchema 1 := { code := closedₛ baire_m (𝒞 := kpair_convention_l) (.bound 1) .newest }
  apply od_unique_parameter_l Z (hod_od_l (hod_ordinal_l Z (real.1.isOrdinal (ZF.modelsKP Z)))) φ
  intro y
  simp only [φ,schema_eval,baire_sat_l J Z.1]
  exact ⟨fun h => baire_unique_l J Z.1 h real,fun eq => eq.symm ▸ real⟩

private def ghSlots (i : Fin 4) : Term 7 :=
  [.bound 1,.bound 4,.bound 5,.bound 6].get i

private noncomputable def ghSigmaMatrix (φ : Rt_form_m 4) : Formula 1 5 :=
  .forallE (.iff (.mem .newest (.bound 1)) (.conj (.mem .newest (.bound 2))
    (.existsE (.conj (Formula.subset .newest (.bound 3))
      (rt_lower_m φ .newest (.bound 3) ghSlots)))))
private theorem ghSigmaClosed (φ : Rt_form_m 4) : (ghSigmaMatrix φ).FreeClosed := by
  have rt := rt_lower_closed_l φ (.newest : Term 7) (.bound 3) ghSlots rfl rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
  have sub := (Formula.subset_freeClosed_iff (.newest : Term 7) (.bound 3)).mpr ⟨rfl,rfl⟩
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,sub,rt⟩

private noncomputable def ghSigmaDef (φ : Rt_form_m 4) : UnarySchema 4 :=
  ⟨closedₛ[ghSigmaClosed φ] ghSigmaMatrix φ⟩

include Z in
theorem gh_od_of_sigma21 {ω R x f g E : M.Domain} (real : Baire_d J ω R)
    (ox : Od_d x) (of' : Od_d f) (og : Od_d g) (sub : M.MemberSubset E R)
    (low : GhSigma21 (M := M) R x f g (fun r => M.mem r E)) : Od_d E := by
  obtain ⟨φ,h⟩ := low
  let ρ : Env M 4 := ⟨fun i => [R,x,f,g].get i,fun _ => R⟩
  have sat (Y) : (ghSigmaDef φ).denote ρ Y ↔ ∀ r, M.mem r Y ↔ M.mem r R ∧
      ∃ D, M.MemberSubset D R ∧ Rt_truth_d D R φ (fun i => [r,x,f,g].get i) := by
    simp only [ghSigmaDef,schema_eval,ghSigmaMatrix,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_conj_iff,Formula.satisfies_exists_iff,
      Formula.satisfies_subset_iff,rt_lower_sat_l Z.1]
    refine forall_congr' fun r => iff_congr Iff.rfl (and_congr_right fun _ =>
      exists_congr fun D => and_congr_right fun _ => ?_)
    have eq : (fun i => (ghSlots i).eval (((ρ.push Y).push r).push D)) =
        fun i => [r,x,f,g].get i :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
    exact Iff.of_eq (congrArg (Rt_truth_d D R φ) eq)
  have read r : M.mem r E ↔ M.mem r R ∧
      ∃ D, M.MemberSubset D R ∧ Rt_truth_d D R φ (fun i => [r,x,f,g].get i) :=
    ⟨fun a => ⟨sub r a,(h r (sub r a)).mp a⟩,fun a => (h r a.1).mpr a.2⟩
  have params : ∀ i, Od_d (ρ.bound i) :=
    Fin.cases (gh_baire_od Z real) (Fin.cases ox (Fin.cases of' (Fin.cases og (fun i => i.elim0))))
  apply (ob_ordinal_parameter_l Z (real.1.isOrdinal (ZF.modelsKP Z))).mp
  exact ob_closed_l Z ω (ghSigmaDef φ) ρ (fun i => ob_of_od_l Z ω (params i))
    fun Y => (sat Y).trans ⟨fun a => Z.1.eq_of_same_members Y E
      (fun r => (a r).trans (read r).symm),fun eq => eq.symm ▸ read⟩

#print axioms gh_baire_od
#print axioms gh_od_of_sigma21
end UltimateL.Intro.RankMarker
