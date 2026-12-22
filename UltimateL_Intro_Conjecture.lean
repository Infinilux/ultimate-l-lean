import UltimateL_Intro_Extendible
import UltimateL_Intro_Ultimate
import UltimateL_Intro_BaireMatrix
import UltimateL_Sealing

/-!
# The last inference of Poveda §3, and its metatheoretic scope

These are conditional results. The remaining set-theoretic hypotheses are
explicit in `Obligations`. The theory using an extendible cardinal is
used only in the derivability statements, not in the semantic contradiction.

The positive conjecture asks also for the δ-genericity property. Ruling
out even a witness *without* that property suffices. There is no claim
that a specific sentence of the pure set language codes arbitrary classes.
-/

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive LargeCardinal
open UltimateL.Sealing
universe u v

section Semantic
variable {M : Structure.{u}} {N : Structure.{v}}

/-- Unproved hypotheses: the Feng–Magidor–Woodin characterization,
Woodin's separation consequence, and the comparison diagram (including
the countable tower application, Steel's inclusion, and weak sealing).
Each must hold *inside* the model where Corollary 3.8 is invoked. -/
structure Obligations (C : M.Models ZFC) : Prop where
  fmw : FMW (ZFC.models_zf_l C)
  separation : Ultimate (ZFC.models_zf_l C) → ∀ w R Γ,
    Baire_d (pairs C) w R → TopGamma (M := M) w R Γ → ¬ Trace (M := M) R Γ
  comparison : ∀ κ, SupercompactAt (pairs C) κ → Wd_proper_d (pairs C) →
    ∀ w R Γ, Baire_d (pairs C) w R → TopGamma (M := M) w R Γ →
      Nonempty (Comparison M w R Γ)

/-- Definition 3.6(1) and Theorem 3.2 identify the actual inputs to §3.8. -/
theorem Obligations.inputs {C : M.Models ZFC} (h : Obligations C) :
    Inputs C (Ultimate (ZFC.models_zf_l C)) (SupercompactAt (pairs C)) :=
  ⟨fun u => u.woodins,
    fun u w R Γ hr hg => h.separation u w R Γ hr
      ((topGamma_iff_gamma _ hr h.fmw).mpr hg),
    fun κ hc hw w R Γ hr hg => h.comparison κ hc hw w R Γ hr
      ((topGamma_iff_gamma _ hr h.fmw).mpr hg)⟩

theorem Obligations.cor38 {C : M.Models ZFC} (h : Obligations C)
    (u : Ultimate (ZFC.models_zf_l C)) : ¬M.SatisfiesSentence supercompactSentence :=
  fun hs => no_supercompact C _ _ h.inputs u ((satisfies_supercompact C).mp hs)

/-- The local reduction of 3.9 to 3.8. Crucially, apply 3.8 in N and
derive supercompactness in N using the internal ultrafilter trace. -/
theorem excludes_weak_extender {e : Inclusion N M} {κ : N.Domain}
    (h : Obligations e.inside) (weak : e.WeakExtender κ) :
    ¬ Ultimate (ZFC.models_zf_l e.inside) :=
  fun u => h.cor38 u weak.satisfies

/-- Necessary part of a proposed witness; no δ-genericity requirement.
The inner structure is in the same Lean universe as the ambient one. -/
def Candidate (M : Structure.{u}) : Prop :=
  ∃ (N : Structure.{u}) (e : Inclusion N M) (κ : N.Domain),
    e.WeakExtender κ ∧ Ultimate (ZFC.models_zf_l e.inside)

theorem no_candidate (M : Structure.{u})
    (all : ∀ (N : Structure.{u}) (C : N.Models ZFC), Obligations C) : ¬Candidate M := by
  rintro ⟨N, e, κ, hw, hu⟩
  exact excludes_weak_extender (all N e.inside) hw hu

end Semantic

section Derivability
variable {s : Sentence}

/-- Only this direction of adequacy is needed. It is not an axiom:
a concrete encoding has to discharge this separately. -/
def Adequate (s : Sentence) : Prop :=
  ∀ M : Structure.{0}, M.Models conjectureTheory → M.SatisfiesSentence s → Candidate M

def negative (s : Sentence) : Sentence := Sentence.ofFormula (.neg s.formula) s.freeClosed

theorem satisfies_negative {M : Structure.{u}} :
    M.SatisfiesSentence (negative s) ↔ ¬M.SatisfiesSentence s := by
  rw [Structure.satisfiesSentence_iff, Structure.satisfiesSentence_iff]
  constructor
  · intro h hs
    obtain ⟨x⟩ := M.nonempty
    exact (Formula.satisfies_neg_iff _ _).mp (h (fun _ => x)) (hs (fun _ => x))
  · intro h f
    apply (Formula.satisfies_neg_iff _ _).mpr
    intro hs
    exact h fun g =>
      (Formula.closed_env_l s.formula s.freeClosed (ρ := ⟨Fin.elim0, f⟩)
        (η := ⟨Fin.elim0, g⟩) rfl).mp hs

variable (all : ∀ (N : Structure.{0}) (C : N.Models ZFC), Obligations C)
include all

/-- Refutability is stronger than simply exhibiting a countermodel.
No consistency hypothesis is required for this direction. -/
theorem derives_negative (code : Adequate s) : Derives conjectureTheory (negative s) :=
  FirstOrderSemantics.complete_l conjectureTheory_ext fun M hm =>
    satisfies_negative.mpr fun hs => no_candidate M all (code M hm hs)

/-- The logical cost of concluding *nonprovability* rather than refutability
is exactly consistency of the theory with the additional extendible axiom. -/
theorem not_derives_iff_consistent (code : Adequate s) :
    (¬Derives conjectureTheory s) ↔ Consistent conjectureTheory := by
  constructor
  · intro h
    obtain ⟨M, hm, _⟩ :=
      (FirstOrderSemantics.not_derives_iff_countermodel_l conjectureTheory_ext).mp h
    exact FirstOrderSemantics.consistent_l hm
  · intro con proof
    obtain ⟨M, hm⟩ := conjectureTheory_model_iff.mp con
    exact no_candidate M all (code M hm (FirstOrderSemantics.sound_l hm proof))

/-- This also works for a scheme. The same model must witness all
instances; no infinite conjunction is added to the object language. -/
theorem not_derives_scheme (con : Consistent conjectureTheory)
    (T : YesMetaZFC.SetTheory.Theory)
    (code : ∀ M : Structure.{0}, M.Models conjectureTheory → M.Models T → Candidate M) :
    ¬∀ φ, T φ → Derives conjectureTheory φ := by
  intro proof
  obtain ⟨M, hm⟩ := conjectureTheory_model_iff.mp con
  exact no_candidate M all (code M hm
    ⟨hm.1, fun φ h => FirstOrderSemantics.sound_l hm (proof φ h)⟩)

end Derivability
end UltimateL.Intro
