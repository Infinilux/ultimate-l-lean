import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import YesMetaZFC.SetTheory.InnerModel.HOD.BracketChoice

/-! Evaluating a closed sentence on the actual relative Jensen hierarchy.
This is syntactic relativization to a class, not a bounded proxy or a
standardness assumption on the model's natural numbers. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

noncomputable def ghKWRel (σ : Sentence) : UnarySchema 0 :=
  ⟨Definitional.ClosedFormula.of_open (la_rel_m σ.formula .newest Fin.elim0)
    (la_rel_closed_l σ.formula σ.freeClosed .newest Fin.elim0 rfl (fun j => j.elim0))⟩

theorem gh_kw_rel_iff (σ : Sentence) {T : M.Domain} (tr : M.TransitiveSet T) :
    (ghKWRel σ).denote (⟨Fin.elim0,fun _ => T⟩ : Env M 0) T ↔
      (la_model_l T (ZF.models_kpi_l Z)).SatisfiesSentence σ := by
  let X := la_model_l T (ZF.models_kpi_l Z)
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => T⟩
  rw [Structure.satisfiesSentence_iff]
  have entry (a : FreeVarId → X.Domain) :
      (ghKWRel σ).denote ρ T ↔
        Formula.satisfies (⟨Fin.elim0,a⟩ : Env X 0) σ.formula := by
    simpa only [ghKWRel,schema_eval] using
      (la_rel_sat_l (ZF.models_kpi_l Z) T tr σ.formula σ.freeClosed
        (⟨Fin.elim0,a⟩ : Env X 0) (ρ.push T) .newest Fin.elim0 rfl (fun j => j.elim0))
  obtain ⟨z⟩ := X.nonempty
  exact ⟨fun h a => (entry a).mp h,fun h => (entry (fun _ => z)).mpr (h _)⟩

theorem gh_kw_sentence_iso {N : Structure.{0}} (j : M.Domain → N.Domain)
    (surj : Function.Surjective j) (mem : ∀ x y, M.mem x y ↔ N.mem (j x) (j y))
    (σ : Sentence) :
    M.SatisfiesSentence σ ↔ N.SatisfiesSentence σ := by
  rw [Structure.satisfiesSentence_iff,Structure.satisfiesSentence_iff]
  have agree (a : FreeVarId → M.Domain) (b : FreeVarId → N.Domain) :
      Formula.satisfies (⟨Fin.elim0,a⟩ : Env M 0) σ.formula ↔
        Formula.satisfies (⟨Fin.elim0,b⟩ : Env N 0) σ.formula :=
    (formula_image_l j surj mem σ.formula _).trans
      (Formula.closed_env_l σ.formula σ.freeClosed (funext fun t => t.elim0))
  obtain ⟨x⟩ := M.nonempty
  exact ⟨fun h b => (agree (fun _ => x) b).mp (h _),
    fun h a => (agree a (fun _ => j x)).mpr (h _)⟩

#print axioms gh_kw_rel_iff
#print axioms gh_kw_sentence_iso
end UltimateL.Intro.RankMarker
