import UltimateL_Intro_WeakExtender
import YesMetaZFC.Model.SetTheory.ProjectCompleteness

/-!
# The theory named in the Ultimate-L conjecture

The extra axiom uses elementary maps from V_α to V_β coded *inside*
the ambient model. The auxiliary predicate of `Spred_emb_d` is empty on
both sides. The consistency hypothesis below is not a Lean axiom.
-/

open YesMetaZFC SetTheory SetTheory.InnerModel SetTheory.LargeCardinal
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal

namespace UltimateL.Intro

universe u
variable {M : Structure.{u}}

section Syntax
variable (I : kpair_convention_l.Interpretation M)

set_predicate ExtendibleAt / extendible_m (κ) in M using I :=
  ⟪∃ ω O, Formula.satisfies_isOmega_iff(ω) ∧ Formula.satisfies_isEmpty_iff(O) ∧
    Formula.satisfies_isCardinal_iff(κ) ∧ ω ∈ κ ∧
    ∀ α, Formula.satisfies_isOrdinal_iff(α) → κ ∈ α →
      ∃ β X Y j k, Formula.satisfies_isOrdinal_iff(β) ∧ α ∈ β ∧
        v_sat_l(α, X) ∧ v_sat_l(β, Y) ∧ spred_emb_sat_l(ω, X, O, Y, O, j) ∧
        wd_crit_sat_l(X, j, κ, k) ∧ α ∈ k⟫

set_predicate HasExtendible / hasExtendible_m () bound in M using I :=
  ⟪∃ κ, ExtendibleAt(κ)⟫

end Syntax

noncomputable def extendibleSentence : Sentence :=
  Sentence.ofFormula hasExtendible_m hasExtendible_m_freeClosed

noncomputable def conjectureTheory : SetTheory.Theory :=
  SetTheory.Theory.insert extendibleSentence ZFC

theorem satisfies_extendible (z : M.Models ZFC) :
    M.SatisfiesSentence extendibleSentence ↔ ∃ κ, ExtendibleAt (pairs z) κ := by
  have E := (ZFC.models_zf_l z).1
  rw [Structure.satisfiesSentence_iff]
  constructor
  · intro h
    obtain ⟨x⟩ := M.nonempty
    exact (HasExtendible_sp_rule (pairs z) E ⟨Fin.elim0, fun _ => x⟩).mp (h (fun _ => x))
  · exact fun h f => (HasExtendible_sp_rule (pairs z) E ⟨Fin.elim0, f⟩).mpr h

theorem conjectureTheory_models :
    M.Models conjectureTheory ↔ ∃ z : M.Models ZFC, ∃ κ, ExtendibleAt (pairs z) κ := by
  constructor
  · intro h
    have z : M.Models ZFC := ⟨h.1, fun s hs => h.2 s (.inr hs)⟩
    exact ⟨z, (satisfies_extendible z).mp (h.2 _ (.inl rfl))⟩
  · rintro ⟨z, h⟩
    refine ⟨z.1, ?_⟩
    rintro s (rfl | hs)
    · exact (satisfies_extendible z).mpr h
    · exact z.2 _ hs

theorem conjectureTheory_ext :
    Derives conjectureTheory Axioms.extensionality := by
  have h := Logic.FirstOrder.Derives.theory_axiom
    (free := []) (Γ := []) (T := fo_theory conjectureTheory)
    (show fo_theory conjectureTheory (fo_sentence Axioms.extensionality) from
      ⟨_, .inr (.zf .extensionality), rfl⟩)
  simpa [Logic.FirstOrder.Formula.fromSentence, Logic.FirstOrder.Renaming.emptyFree] using! h

/-- No assumed existence of a well-founded transitive model is needed.
The model obtained by completeness can be externally ill-founded. -/
theorem conjectureTheory_model_iff :
    Consistent conjectureTheory ↔ ∃ V : Structure.{0}, V.Models conjectureTheory := by
  constructor
  · intro h
    let bot : Sentence := Sentence.ofFormula .falsum (by trivial)
    have hbot : ¬ Derives conjectureTheory bot := h
    obtain ⟨V, hv, _⟩ :=
      (FirstOrderSemantics.not_derives_iff_countermodel_l conjectureTheory_ext).mp hbot
    exact ⟨V, hv⟩
  · rintro ⟨V, hv⟩
    exact FirstOrderSemantics.consistent_l hv

end UltimateL.Intro
